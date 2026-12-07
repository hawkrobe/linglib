"""The chrome every page of linglib.io outside the API docs shares.

A page's template carries four placeholders, which `render` fills: `<!--SITE_HEAD-->` (favicon,
the stylesheet `site.css`), `<!--SITE_HEADER-->` (the logo and the menu with the current page
marked), `<!--SITE_FOOTER-->` (build date and commit, back-to-top link) and `<!--SITE_SCRIPT-->`
(back-to-top, and the offer to open an issue about a selected passage or edit its file). A page
added to the site is added to `MENU`. Light or dark follows the reader's system setting.
`scripts/SITE.md` says what a page may add to this chrome.
"""

import datetime
import html
import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CSS = ROOT / "scripts" / "site.css"
REPO = "https://github.com/linglib-community/linglib"
# Label and address of each menu item, relative to the site's root unless absolute.
MENU = [("Docs", "docs/"), ("Bibliography", "bibliography/"), ("GitHub", REPO)]

# The mark of the logo (`assets/logo.svg`), set after the name in the header.
MARK = ('<svg class="mark" viewBox="0 0 180 210" aria-hidden="true">'
        '<rect x="0" y="168" width="180" height="42" rx="12" fill="#2F6B8E"/>'
        '<rect x="0" y="0" width="42" height="162" rx="12" fill="#BE6346"/>'
        '<rect x="48" y="120" width="132" height="42" rx="12" fill="#669469"/>'
        '<rect x="48" y="0" width="42" height="114" rx="12" fill="#D9903A"/></svg>')

SCRIPT = r"""<script>
const topLink = document.getElementById("top-link");
addEventListener("scroll", () => topLink.classList.toggle("on", scrollY > 800), { passive: true });

// Selecting a passage of the page offers to open an issue about it: the new-issue form of the
// repository, with the passage quoted and the place and the build it was read at under it. On a
// page that is one Lean file, the one with a Source link, it also offers to edit that file, at
// the lines of the declaration the passage is in where the page gives them.
(function () {
  const main = document.querySelector("main");
  if (!main) return;
  const report = document.createElement("span");
  report.className = "report";
  report.hidden = true;
  const offered = (label) => {
    const a = document.createElement("a");
    a.target = "_blank";
    a.rel = "noopener";
    a.textContent = label;
    report.append(a);
    return a;
  };
  const issue = offered("Open an issue"), edit = offered("Edit this file");
  document.body.append(report);
  const blob = /*REPO*/"" + "/blob/";
  const source = [...main.querySelectorAll(".links a")].find((a) =>
    a.textContent.trim() === "Source" && a.href.startsWith(blob) && a.href.endsWith(".lean"));
  // The file's path, without the branch or commit the page links it at: an edit is made on main.
  const file = source && source.href.slice(blob.length).replace(/^[^/]+\//, "");
  // Pressing the link must not clear the selection it was placed for.
  report.addEventListener("pointerdown", (e) => e.preventDefault());
  report.addEventListener("click", () => { report.hidden = true; });
  const elem = (node) => node && (node.nodeType === 1 ? node : node.parentElement);
  const LIMIT = 1200;   // of the quoted passage, so the address stays within what browsers send
  function offer() {
    const sel = getSelection();
    const text = sel && !sel.isCollapsed ? sel.toString().trim() : "";
    const start = sel && elem(sel.anchorNode);
    if (!text || !start || !main.contains(start) || !main.contains(sel.focusNode)
        || start.closest("input, textarea, select, [contenteditable]")) {
      report.hidden = true;
      return;
    }
    const range = sel.getRangeAt(0);
    const first = elem(range.startContainer);
    const at = first
      .closest("article[id], section[id], li[id], h1[id], h2[id], h3[id], h4[id]");
    const place = location.origin + location.pathname
      + (at ? "#" + encodeURIComponent(at.id) : location.hash);
    const passage = text.length > LIMIT ? text.slice(0, LIMIT).trimEnd() + " […]" : text;
    const quote = passage.split(/\n/).map((line) => ("> " + line).trimEnd()).join("\n");
    const title = document.title.replace(/ \| Linglib$/, "") + ": ";
    const body = quote + "\n\n" + place + /*BUILD*/"" + "\n\n";
    issue.href = /*REPO*/"" + "/issues/new?title=" + encodeURIComponent(title)
      + "&body=" + encodeURIComponent(body);
    edit.hidden = !file;
    if (file) {
      const decl = first.closest("article");
      const lines = decl && [...decl.querySelectorAll("a")].find((a) =>
        a.href.startsWith(blob) && /^#L\d+/.test(a.hash));
      edit.href = /*REPO*/"" + "/edit/main/" + file + (lines ? lines.hash : "");
    }
    report.hidden = false;
    const box = range.getBoundingClientRect();
    const room = document.documentElement.clientWidth - report.offsetWidth - 8;
    const left = Math.min(Math.max(8, box.left), room);
    report.style.left = left + scrollX + "px";
    report.style.top = box.bottom + scrollY + 6 + "px";
  }
  let timer;
  document.addEventListener("selectionchange", () => {
    clearTimeout(timer);
    timer = setTimeout(offer, 200);
  });
})();
</script>"""


def script(sha):
    """The script of every page, with the repository and the build filled in."""
    build = f" (built from {sha[:9]})" if sha else ""
    return (SCRIPT.replace('/*BUILD*/""', json.dumps(build))
            .replace('/*REPO*/""', json.dumps(REPO)))


def git_commit():
    """The commit the site is built from: GitHub's, else the checkout's `HEAD`, else none."""
    sha = os.environ.get("GITHUB_SHA")
    if not sha:
        try:
            sha = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True,
                                 text=True, check=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            sha = ""
    return sha


def head(root):
    return (f'<link rel="icon" href="{root}docs/favicon.svg">\n'
            f'<style>\n{CSS.read_text(encoding="utf-8")}</style>')


def header(root, current):
    items = []
    for label, href in MENU:
        href = href if href.startswith("https:") else root + href
        mark = ' aria-current="page"' if label == current else ""
        items.append(f'      <li><a href="{href}"{mark}>{html.escape(label)}</a></li>')
    items = "\n".join(items)
    return f"""<header>
  <nav class="nav" aria-label="Site">
    <div class="logo">
      <a href="{root}">Linglib{MARK}</a>
    </div>
    <ul class="menu">
{items}
    </ul>
  </nav>
</header>"""


def footer(sha):
    built = datetime.date.today().isoformat()
    commit = f' from <a href="{REPO}/tree/{sha}">{sha[:9]}</a>' if sha else ""
    return (f'<footer class="footer">Built {built}{commit}</footer>\n'
            '<a href="#top" class="top-link" id="top-link" aria-label="Back to top" '
            'title="Back to top"><svg viewBox="0 0 12 6" fill="currentColor" aria-hidden="true">'
            '<path d="M12 6H0l6-6z"/></svg></a>')


def render(template, root, current, sha):
    """Fill the chrome of a page `template`. `root` is the site's root relative to the page
    (`./`, `../`), `current` the label of the page's menu item, if it has one."""
    for mark in ("<!--SITE_HEAD-->", "<!--SITE_HEADER-->", "<!--SITE_FOOTER-->",
                 "<!--SITE_SCRIPT-->"):
        assert template.count(mark) == 1, f"the template needs exactly one {mark}"
    assert current is None or current in dict(MENU), f"{current} is not in the menu"
    return (template.replace("<!--SITE_HEAD-->", head(root))
            .replace("<!--SITE_HEADER-->", header(root, current))
            .replace("<!--SITE_FOOTER-->", footer(sha))
            .replace("<!--SITE_SCRIPT-->", script(sha)))
