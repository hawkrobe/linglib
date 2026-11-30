#!/usr/bin/env python3
"""Write the pages of `/docs/` that read as a text, each at its file's address in the API docs
and in place of the page there: a source's items at the address of the study that formalizes it,
`/docs/Studies/<Study>.html`, and each file with a text at `/docs/<path>.html`. The topics are
under `/docs/topics/`. The addresses these pages had under `/wiki/` forward to them.

`checks/<bib-key>.toml` lists the items of a source (`checks/README.md`). A source's page shows
the claims under the source's sections, each headed by its kind and the source's name for it,
after the header of the study file that formalizes the source, which has no page of its own. A
file's page shows its module docstring, its section headings and its documented declarations in
the order of the source, each headed by its kind and a number. On either, choosing an item shows
beside it the Lean: the statements of the declarations, what they use, opening in place, and for
a source's item how the Lean departs from it and the sign-off. Until an item is chosen the side
holds a chart of what the page rests on: files linked where a statement of one mentions a
declaration of the other, mathlib and `Core/` at the top, the page at the bottom, and under a
file what rests on it. The index lists the sources that have a record.

Everything comes from `checks.py status --json`, the bibliography, the check files, which give
each item's line for the link to its record, and the first heading of a file that has no text.
Nothing is read from doc-gen4's output: a declaration's link to the API docs is its module's
page and its name.

Usage, from the repository root:

    python3 scripts/checks.py status --json > checks.json
    python3 scripts/gen_checks_pages.py --checks checks.json --out SITE
"""

import argparse
import datetime
import functools
import html
import json
import posixpath
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import gen_bibliography_page as gb  # noqa: E402
import site_shell  # noqa: E402
from gen_docs_pages import MATH, TEX, bib_label, match_study  # noqa: E402

PAGE = ROOT / "scripts" / "checks_page"
# How the Lean departs from an item, said before the notes; an exact statement needs no word.
RELATION = {"generalizes": "More general than the source.", "specializes": "A special case.",
            "variant": "A variant.", "counterexample": "A counterexample.",
            "missing": "Not formalized yet."}
KW = {"def": "def", "theorem": "theorem", "inductive": "inductive", "constructor": "constructor",
      "recursor": "recursor", "opaque": "opaque", "axiom": "axiom", "quot": "quot"}
# The heading of a declaration in a file's text, by the keyword it is written with.
HEAD = {"def": "Definition", "abbrev": "Definition", "structure": "Definition",
        "class": "Definition", "inductive": "Definition", "opaque": "Definition",
        "theorem": "Theorem"}
# Sections of a module docstring that close a file's text, and those the text itself replaces.
CLOSING = {"Implementation notes": "Notes on the formalization", "References": "References",
           "TODO": "To do", "Notation": "Notation"}
# The mark a paper puts before an example, by the judgment the example data records
# (`Linglib/Data/Examples/Judgment.lean`).
MARK = {"acceptable": "", "marginal": "?", "questionable": "??", "unacceptable": "#",
        "nearlyUngrammatical": "?*", "ungrammatical": "*", "variable": "%"}
LISTS = re.compile(r"Main (definitions|results|statements|theorems|declarations)\b")
CITE = r"[a-z0-9][a-z0-9-]*-\d{4}[a-z]?(?:-[a-z][a-z0-9-]*)?"
# A term a text defines, and what is not prose: code and mathematics.
BOLD = re.compile(r"\*\*([^*]+?)\*\*")
PLAIN = re.compile(r"`[^`]*`|\$\$.+?\$\$|\$[^$]*\$", re.S)
INLINE = re.compile(r"`([^`]+)`|\[([^\]]+)\]\((##)?([^)\s]+)\)|\[(" + CITE + r")\]"
                    r"|\*\*(.+?)\*\*|\*([^*\s][^*]*?)\*")

esc = html.escape

REDIRECT = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Moved</title>
<link rel="canonical" href="{href}">
<meta http-equiv="refresh" content="0; url={href}">
<script>location.replace({js} + location.hash);</script>
</head>
<body><p><a href="{href}">Moved</a>.</p></body>
</html>
"""


def generated(name):
    """Whether Lean made the declaration: a constructor, an instance it named, an auxiliary."""
    last = name.split(".")[-1]
    return ("._" in name or last.startswith("inst")
            or last in ("mk", "casesOn", "recOn", "rec", "noConfusion"))


def plumbing(module):
    """Whether a module is example data or its schema, which the site shows as a source's
    examples and not as a page or a mark in a chart."""
    return module.startswith("Linglib.Data.")


def ground(module):
    """Whether a module is of `Core/`, the mathematics under the theories. Like mathlib it is
    what a chart stands on and not a mark in it, and it is read in the API docs, where a link to
    it lands."""
    return module.startswith("Linglib.Core.")


def display(node, name):
    """A definition as its file writes it; a theorem's statement, and what Lean generated, as Lean
    prints it, without the universe list after a name and with the last component of its own
    name, since the full one stands above it."""
    if node["source"]:
        return node["source"]
    text = re.sub(r"(?m)^(\s*(?:\| )?[^\s({\[:]+)\.\{[^}]*\}", r"\1", node["display"])
    return name.split(".")[-1] + text[len(name):] if text.startswith(name) else text


def given(text):
    """A theorem as `(statement, assumptions)`: what it states, after the colon that ends its
    binders, and the binders, which a page sets apart under the statement."""
    depth, colon = 0, None
    for i, ch in enumerate(text):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth -= 1
        elif ch == ":" and depth == 0 and text[i + 1:i + 2] != "=":
            colon = i
            break
    if colon is None:
        return text, ""
    head = re.sub(r"\A\s*(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma|instance)\s+\S+\s*",
                  "", text[:colon])
    lines = text[colon + 1:].strip("\n").split("\n")
    pad = min((len(line) - len(line.lstrip()) for line in lines[1:] if line.strip()), default=0)
    body = "\n".join([lines[0].strip()] + [line[pad:] for line in lines[1:]])
    return body, " ".join(head.split())


def keyword(node):
    """The keyword a declaration is written with, which for a structure or a class is not the
    kind Lean files it under."""
    m = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|"
                 r"nonrec|scoped|local)\s+)*"
                 r"(def|abbrev|structure|class|inductive|instance|opaque)\b",
                 node["source"] or "")
    return m.group(1) if m else KW.get(node["kind"], node["kind"])


class Site:
    """What a page needs of the rest: the bibliography, the declarations, and where each
    module and each documented declaration is shown."""

    def __init__(self, data, studies):
        self.items, self.nodes, self.texts = data["items"], data["nodes"], data.get("texts", {})
        self.records = data.get("records", {})
        self.routes = {}   # for each source, the pages to read before it, in order
        self.bib = {key: (kind, f)
                    for kind, key, f in gb.parse_bib(gb.BIB.read_text(encoding="utf-8"))}
        self.studies = studies
        self.sources = {}
        for item in self.items:
            self.sources.setdefault(item["source"], []).append(item)
        # A source and the study file that formalizes it are one page, the source's.
        self.study = {key: "Studies." + match_study(key, studies) for key in self.sources
                      if match_study(key, studies)}
        self.source = {module: key for key, module in self.study.items()}
        # The examples of a source, by the source's own label, from its example data.
        self.examples = {}
        for key, module in self.study.items():
            path = ROOT / "Linglib" / "Data" / "Examples" / (module.split(".")[-1] + ".json")
            rows = json.loads(path.read_text(encoding="utf-8")) if path.exists() else []
            self.examples[key] = {row["source"]["paperLabel"]: row for row in rows
                                  if isinstance(row, dict) and row.get("source")}
        # The example a declaration of the example data stands for, as the generator names it.
        self.example_of = {}
        for key, module in self.study.items():
            for row in self.examples[key].values():
                name = f'{module.split(".")[-1]}.Examples.ex_{row["id"].split("_", 1)[-1]}'
                if name in self.nodes:
                    self.example_of[name] = row
        # A file's text has its documented declarations that a statement closure describes.
        self.shown = {m: [d for d in t["decls"] if d["doc"] and d["name"] in self.nodes]
                      for m, t in self.texts.items()
                      if m not in self.source and not plumbing(m) and not ground(m)}
        self.home = {d["name"]: m for m, ds in self.shown.items() for d in ds}
        # Its declarations without a docstring are not in the text; they are listed under it.
        self.bare = {m: [d["name"] for d in self.texts[m]["decls"]
                         if not d["doc"] and d["name"] in self.nodes and not generated(d["name"])]
                     for m in self.shown}
        self.titles = {m: self.title(m) for m in {n["module"] for n in self.nodes.values()}}
        # The items of the sources that a declaration states.
        self.stated = {}
        for item in self.items:
            for d in item["decls"]:
                self.stated.setdefault(d, []).append(item)
        # Statement-level use between modules, and the names one uses of another.
        self.uses = {m: set() for m in self.titles}
        self.named = {}
        for node in self.nodes.values():
            for u in node["uses"]:
                other = self.nodes.get(u)
                if other and other["module"] != node["module"]:
                    self.uses[node["module"]].add(other["module"])
                    if not generated(u):
                        self.named.setdefault((node["module"], other["module"]),
                                              set()).add(u.split(".")[-1])
        self.define_terms()

    def data_path(self, key):
        """The example data of a work, which it has whether or not a study formalizes it."""
        folder = ROOT / "Linglib" / "Data" / "Examples"
        name = match_study(key, {p.stem for p in folder.glob("*.json")})
        return folder / f"{name}.json" if name else None

    @functools.lru_cache(None)
    def rows(self, key):
        """The examples recorded for a work, by the label its source prints."""
        path = self.data_path(key)
        if path is None:
            sys.exit(f"topics: no example data for [{key}]")
        data = json.loads(path.read_text(encoding="utf-8"))
        rows = data["examples"] if isinstance(data, dict) else data
        return {row["source"]["paperLabel"]: row for row in rows
                if row["source"]["bibkey"] == key}

    @functools.lru_cache(None)
    def inferences(self, key):
        """The inference judgments recorded for a work, under the label its source prints; an
        equivalence the source prints is two of them under one label."""
        path = self.data_path(key)
        data = json.loads(path.read_text(encoding="utf-8")) if path else {}
        out = {}
        for row in data.get("inferences", []) if isinstance(data, dict) else []:
            out.setdefault(row["source"]["paperLabel"], []).append(row)
        return out

    def title(self, module):
        """A module's first heading, from its text or else its file."""
        docs = [d["doc"] for d in self.texts.get(module, {}).get("docs", ())]
        path = ROOT / (module.replace(".", "/") + ".lean")
        if not docs and path.exists():
            docs = re.findall(r"/-!(.*?)-/", path.read_text(encoding="utf-8"), re.S)[:1]
        for doc in docs:
            m = re.search(r"(?m)^# (.+)$", doc)
            if m:
                return m.group(1).strip()
        return module.split(".")[-1]

    def label(self, key):
        f = self.bib[key][1]
        return bib_label(f, f.get("year", "")) or key

    def define_terms(self):
        """The terms the texts define, each written `**so**`: where, by term in lower case. A
        term a declaration's docstring defines is at that declaration, one a file's own text
        defines at the file. And the declarations by each of their trailing names, since a text
        writes `flat` for `Team.flat`."""
        self.terms, self.short = {}, {}
        for module in self.shown:
            docs = [(None, d["doc"]) for d in self.texts[module]["docs"]]
            for at, doc in docs + [(d["name"], d["doc"]) for d in self.shown[module]]:
                for term in BOLD.findall(PLAIN.sub("", doc)):
                    term = " ".join(term.lower().split())
                    self.terms.setdefault(term, {}).setdefault(module, at)
        for name, node in self.nodes.items():
            if generated(name) or plumbing(node["module"]):
                continue
            parts = name.split(".")
            for k in range(len(parts)):
                self.short.setdefault(".".join(parts[k:]), set()).add(name)

    @staticmethod
    def text_path(module):
        return f'docs/{module.replace(".", "/")}.html'

    @staticmethod
    def old_path(module):
        """Where a module's text was under `/wiki/`, which now forwards to it."""
        parts = module.split(".")
        return "wiki/" + "/".join(parts[1:] if parts[0] == "Linglib" else parts) + "/"

    @staticmethod
    def docs_path(module, name=None):
        return f'docs/{module.replace(".", "/")}.html' + (f"#{name}" if name else "")

    def unit(self, module):
        """What a chart draws for a module: the source it formalizes, or itself."""
        return self.source.get(module, module)

    def unit_title(self, unit):
        return self.label(unit) if unit in self.sources else self.titles[unit]

    def unit_path(self, unit):
        """The page of a source or of a module: its text if it has one, else the API docs."""
        if unit in self.sources:   # at its study's path, or by its key where it has no study
            return (self.text_path(self.study[unit]) if unit in self.study
                    else f"docs/papers/{unit}/")
        if plumbing(unit):
            return None
        return self.text_path(unit) if unit in self.shown else self.docs_path(unit)

    def decl_path(self, name):
        """Where a declaration is shown: its place in a text, an item of the source its study
        states it for, or else the page of its file, so that no link leaves these pages."""
        if name in self.home:
            return self.text_path(self.home[name]) + "#" + name
        node = self.nodes.get(name)
        if not node:
            return None
        if node["module"] in self.shown and name in self.bare.get(node["module"], ()):
            return self.text_path(node["module"]) + "#" + name
        for item in self.stated.get(name, ()):
            if item["source"] == self.source.get(node["module"]):
                return f'{self.unit_path(item["source"])}#{item["id"]}'
        return self.unit_path(self.unit(node["module"]))

    @functools.lru_cache(None)
    def reach(self, module):
        out = set()
        for m in self.uses[module]:
            out |= {m} | self.reach(m)
        return frozenset(out)


class Page:
    """A page at `path` under the site's root, which makes its links relative."""

    def __init__(self, site, path):
        self.site, self.path = site, path
        self.root = "../" * path.count("/")
        self.here = set()   # the items of this page, which a link chooses in place of leaving
        self.cover = {}     # for a source's page, the items that cover a declaration
        self.own = set()    # the files whose text the page sets
        self.rests = frozenset()   # the files those rest on, whose names it may link
        self.direct = set()        # the files and the declarations its statements name
        self.linked = set()        # the terms already linked on the page
        self.words = None

    def of(self, *modules):
        """Sets the files whose text the page sets, and with them what its prose may link."""
        self.own = set(modules)
        self.rests = frozenset().union(*(self.site.reach(m) for m in modules)) - self.own
        self.direct = set().union(*(self.site.uses[m] for m in modules)) - self.own
        self.direct |= {u for node in self.site.nodes.values() if node["module"] in self.own
                        for u in node["uses"]}
        return self

    def name(self, code):
        """The declaration a text names in code: the one of that name, or the only one among the
        files the page sets and rests on that ends in it."""
        if code in self.site.nodes:
            return code
        near = {n for n in self.site.short.get(code, ())
                if self.site.nodes[n]["module"] in self.own | self.rests}
        return near.pop() if len(near) == 1 else None

    def terms(self, text):
        """Prose with the first mention of each term linked to where it is defined, when the
        page's own statements name the declaration that defines it, or a declaration of the file
        whose text does. The word then has that sense here. A term two such places define is left
        alone, and so is mathematics."""
        site = self.site
        if self.words is None:
            self.at = {}
            for term, where in site.terms.items():
                near = [m for m, at in where.items() if (at or m) in self.direct]
                if len(near) == 1 and not any(m in self.own for m in where):
                    at = where[near[0]]
                    self.at[term] = site.text_path(near[0]) + (f"#{at}" if at else "")
            alts = "|".join(re.escape(t).replace(r"\ ", r"\s+")
                            for t in sorted(self.at, key=len, reverse=True))
            self.words = (re.compile(rf"(?<![\w-])({alts})(?:e?s)?(?![\w-])", re.I) if alts
                          else False)
        if not self.words:
            return esc(text)
        out = []
        for span in re.finditer(r"\$\$.+?\$\$|\$[^$]*\$|[^$]+", text, re.S):
            piece = span.group(0)
            if piece.startswith("$"):
                out.append(esc(piece))
                continue
            at = 0
            for m in self.words.finditer(piece):
                term = " ".join(m.group(1).lower().split())
                if term in self.linked:
                    continue
                self.linked.add(term)
                out.append(esc(piece[at:m.start()]) + f'<a class="ref" href="'
                           f'{self.href(self.at[term])}">{esc(m.group(0))}</a>')
                at = m.end()
            out.append(esc(piece[at:]))
        return "".join(out)

    def href(self, target):
        return esc(self.root + target, quote=True)

    def inline(self, text, titles=False, links=True, auto=True):
        """Inline Markdown: code, emphasis, a bold term, and links to a declaration, to the
        bibliography, with the work's title in a list of references, or elsewhere. Where links
        are drawn, a declaration named in code links to where it is shown, and the first mention
        of a term to where it is defined."""
        plain = self.terms if links and auto else esc
        out, at = [], 0
        for m in INLINE.finditer(text):
            out.append(plain(text[at:m.start()]))
            at = m.end()
            code, label, decl, target, key, bold, em = m.groups()
            if code:
                name = self.name(code) if links else None
                to = self.site.decl_path(name) if name else None
                if name and (name in self.here or name in self.cover):
                    item = name if name in self.here else self.cover[name][0][0]
                    out.append(f'<a class="pick" href="#{esc(item, quote=True)}">'
                               f'<code>{esc(code)}</code></a>')
                elif to:
                    out.append(f'<a class="ref" href="{self.href(to)}">'
                               f'<code>{esc(code)}</code></a>')
                else:
                    out.append(f"<code>{esc(code)}</code>")
            elif label and decl:
                inner, to = self.inline(label, auto=False), self.site.decl_path(target)
                if not links:
                    out.append(inner)
                elif target in self.here or target in self.cover:
                    item = target if target in self.here else self.cover[target][0][0]
                    out.append(f'<a class="pick" href="#{esc(item, quote=True)}">{inner}</a>')
                else:
                    out.append(f'<a class="ref" href="{self.href(to)}">{inner}</a>' if to
                               else inner)
            elif label:
                out.append(f'<a class="ref" href="{esc(target, quote=True)}">'
                           f'{self.inline(label, auto=False)}</a>')
            elif key in self.site.bib:
                title = gb.tex_text(self.site.bib[key][1].get("title", ""))
                out.append(f'<a class="ref" href="{self.href("bibliography/#" + key)}">'
                           f'{esc(self.site.label(key))}</a>'
                           + (f", {esc(title)}" if title and titles else ""))
            elif key:
                out.append(esc(m.group(0)))
            elif bold:
                out.append(f'<b class="term">{self.inline(bold, auto=False)}</b>')
            else:
                out.append(f"<em>{self.inline(em, auto=False)}</em>")
        return "".join(out + [plain(text[at:])])

    def blocks(self, text, links=True):
        """Markdown as `(kind, content)`: a heading with its title, or a paragraph, a list or a
        code block as HTML."""
        out, para, items, code, refs = [], [], [], None, False

        def flush():
            if para:
                out.append(("p", "<p>" + self.inline(" ".join(para), links=links) + "</p>"))
                para.clear()
            if items:
                out.append(("ul", "<ul>" + "".join(f"<li>{self.inline(i, refs)}</li>"
                                                   for i in items) + "</ul>"))
                items.clear()

        for line in text.strip().split("\n"):
            fence = line.strip().startswith("```")
            heading = re.match(r"(#+)\s+(.*)", line)
            if code is not None:
                if fence:
                    out.append(("pre", "<pre>" + esc("\n".join(code)) + "</pre>"))
                    code = None
                else:
                    code.append(line)
            elif fence:
                flush()
                code = []
            elif heading:
                flush()
                refs = heading.group(2).strip() == "References"
                out.append((f"h{len(heading.group(1))}", heading.group(2).strip()))
            elif re.match(r"\s*[*-]\s+", line):
                if para:
                    flush()
                items.append(re.sub(r"^\s*[*-]\s+", "", line))
            elif not line.strip():
                flush()
            elif items:   # a list item runs on until a blank line, indented or not
                items[-1] += " " + line.strip()
            else:
                if items:
                    flush()
                para.append(line.strip())
        flush()
        return out

    def prose(self, text):
        return "".join(content for kind, content in self.blocks(text) if kind[0] != "h")

    def closure(self, names):
        """The declarations the page's script shows: those named and what they use."""
        nodes, used, todo = self.site.nodes, {}, list(names)
        while todo:
            n = todo.pop()
            if n in used or n not in nodes:
                continue
            text, assumes = display(nodes[n], n), ""
            if nodes[n]["kind"] == "theorem" and nodes[n]["source"]:
                text, assumes = given(text)
            used[n] = {"k": keyword(nodes[n]), "t": text, "g": assumes,
                       "u": [u for u in nodes[n]["uses"]
                             if u in nodes and u != n and not generated(u)],
                       "h": self.root + path if (path := self.site.decl_path(n)) else "",
                       "c": self.cover.get(n, []),
                       "x": "".join(example(self.site.example_of[u]) for u in nodes[n]["uses"]
                                    if u in self.site.example_of),
                       "a": people(nodes[n].get("credit"))}
            todo += used[n]["u"]
        return used

    def chart(self, focus, focus_label, roots, below=()):
        """What the page rests on. The declarations `roots` and all their statements reach are
        sorted into their files, with a link where a statement in the lower file mentions a
        declaration of the upper and no longer path says so; mathlib is at the top and the page
        at the bottom. A source and its study file are one mark. `below` the page is what
        rests on it, as `(source or module, why)`. Under a source's chart the same pages are
        listed in an order to read them in, the route to the source."""
        nodes = self.site.nodes
        reached, todo = set(), [r for r in roots if r in nodes]
        while todo:
            d = todo.pop()
            if d not in reached:
                reached.add(d)
                todo += [u for u in nodes[d]["uses"] if u in nodes]
        site = self.site
        reached = {d for d in reached
                   if not plumbing(nodes[d]["module"]) and not ground(nodes[d]["module"])}
        unit = {d: site.unit(nodes[d]["module"]) for d in reached}
        uses, named = {u: set() for u in unit.values()}, {}
        for d in reached:
            for u in nodes[d]["uses"]:
                if u in reached and unit[u] != unit[d]:
                    uses[unit[d]].add(unit[u])
                    if not generated(u):
                        named.setdefault(unit[u], set()).add(u.split(".")[-1])
        uses.setdefault(focus, set())
        uses[focus] |= {unit[r] for r in roots if r in unit} - {focus}

        @functools.lru_cache(None)
        def reach(m):
            return frozenset(uses[m]).union(*(reach(b) for b in uses[m]))

        @functools.lru_cache(None)
        def depth(m):
            return 1 + max((depth(b) for b in uses[m]), default=-1)

        level = {m: depth(m) for m in {focus} | reach(focus)}
        links = [(a, b) for a in level for b in uses[a]
                 if not any(b in reach(c) for c in uses[a] if c != b)]
        rows = {}
        for m in level:
            rows.setdefault(level[m], []).append(m)
        widest = max(max(len(r) for r in rows.values()), len(below))
        width, row, top = max(560, 112 * widest), 86, 30
        x, y = {}, {}
        for lv in sorted(rows):
            def over(m):
                up = [x[b] for b in uses[m] if b in x]
                return sum(up) / len(up) if up else 0
            rows[lv].sort(key=lambda m: (over(m), site.unit_title(m)))
            for k, m in enumerate(rows[lv]):
                x[m], y[m] = width * (k + 1) / (len(rows[lv]) + 1), top + 28 + lv * row

        def label(text, cx, cy, cls=""):
            lines, cur = [], ""
            for word in text.split():
                if cur and len(cur) + len(word) > 17:
                    lines.append(cur)
                    cur = word
                else:
                    cur = (cur + " " + word).strip()
            lines = (lines + [cur])[:3]
            return len(lines), "".join(
                f'<text class="gl {cls}" x="{cx:.0f}" y="{cy + 19 + 14 * k:.0f}" '
                f'text-anchor="middle">{esc(line)}</text>' for k, line in enumerate(lines))

        def curve(x1, y1, x2, y2):
            mid = (y1 + y2) / 2
            return (f'<path class="ge" d="M{x1:.0f},{y1:.0f} C{x1:.0f},{mid:.0f} {x2:.0f},'
                    f'{mid:.0f} {x2:.0f},{y2 - 7:.0f}"/>')

        def shape(m, cx, cy, cls=""):
            """A source is a circle, a file a square."""
            if m in site.sources:
                return f'<circle class="gn {cls or "study"}" cx="{cx:.0f}" cy="{cy:.0f}" r="5.5"/>'
            return (f'<rect class="gn {cls or "theory"}" x="{cx - 5:.0f}" y="{cy - 5:.0f}" '
                    'width="10" height="10" rx="1.5"/>')

        marks, foot = [], {}
        for m in level:
            mine = m == focus
            n, text = label(focus_label if mine else site.unit_title(m), x[m], y[m],
                            "here" if mine else "")
            foot[m] = y[m] + 12 + 14 * n
            mark = shape(m, x[m], y[m], "here" if mine else "") + text
            if mine:
                marks.append(mark)
            else:
                why = ", ".join(sorted(named.get(m, ())))
                marks.append(f'<a href="{self.href(site.unit_path(m))}">'
                             f'<title>{esc(why)}</title>{mark}</a>')
        lines = [f'<line class="gbase" x1="16" y1="{top}" x2="{width - 16}" y2="{top}"/>'
                 f'<text class="gl base" x="{width / 2:.0f}" y="{top - 9}" text-anchor="middle">'
                 'mathlib and Core</text>']
        lines += [f'<path class="ge" d="M{x[m]:.0f},{top} L{x[m]:.0f},{y[m] - 7:.0f}"/>'
                  for m in rows.get(0, ())]
        lines += [curve(x[b], foot[b], x[a], y[a]) for a, b in links]
        height = max(foot.values()) + 14
        for k, (m, why) in enumerate(below):
            bx, by = width * (k + 1) / (len(below) + 1), y[focus] + row
            lines.append(curve(x[focus], foot[focus], bx, by))
            n, text = label(site.unit_title(m), bx, by)
            marks.append(f'<a href="{self.href(site.unit_path(m))}"><title>{esc(why)}</title>'
                         f'{shape(m, bx, by)}{text}</a>')
            height = max(height, by + 26 + 14 * n)
        # The pages above in an order to read them, each after the ones it rests on. A source's
        # page lists them as the route to it, and a page reached along a route offers the next.
        self.route = sorted((m for m in level if m != focus), key=lambda m: (level[m], x[m]))
        plan = ""
        if focus in site.sources and self.route:
            to = "?to=" + esc(focus, quote=True)
            plan = "".join(f'<li><a href="{self.href(site.unit_path(m))}{to}">'
                           f'{esc(site.unit_title(m))}</a></li>' for m in self.route)
            plan = f'<p class="planh">Dependencies</p><ol class="plan">{plan}</ol>'
        return (f'<svg class="chart" viewBox="0 0 {width} {height:.0f}" '
                f'style="max-width:{width}px" role="img" aria-label="What this page rests on">'
                + "".join(lines + marks) + "</svg>" + plan)

    def render(self, title, crumbs, h1, by, body, links, aside, panel, sha, routes=None):
        template = (PAGE / "template.html").read_text(encoding="utf-8")
        page = site_shell.render(template, self.root, "Docs", sha)
        nodes = self.closure([d for item in panel.values() for d in item["decls"]])
        data = json.dumps({"items": panel, "nodes": nodes, "routes": routes or {}},
                          ensure_ascii=False, separators=(",", ":"))
        fill = {"<!--TITLE-->": esc(title), "<!--CRUMBS-->": crumbs, "<!--H1-->": h1,
                "<!--BY-->": by, "<!--ITEMS-->": "\n".join(body), "<!--LINKS-->": " ".join(links),
                "<!--ASIDE-->": aside, "/*DATA*/{}": data.replace("</", "<\\/")}
        for mark, value in fill.items():
            assert page.count(mark) == 1, f"the template needs exactly one {mark}"
            page = page.replace(mark, value)
        return with_math(page, h1 + "\n".join(body) + aside)


def with_math(page, prose):
    """The page loading MathJax if its text has mathematics, as the docs pages do."""
    if TEX.search(re.sub(r"<code>.*?</code>", "", prose, flags=re.S)):
        assert page.count("</head>") == 1, "the page needs exactly one </head>"
        page = page.replace("</head>", MATH + "\n</head>")
    return page


def people(credit):
    """`A`, `A and B` or `A, B and C`: the people who answer for something, or nothing."""
    by = [esc(a) for a in (credit or {}).get("by", ())]
    return ", ".join(by[:-1]) + (" and " if by[:-1] else "") + by[-1] if by else ""


def who(ck):
    by = esc(ck["by"])
    return by if ck["via"] else f'<a href="https://github.com/{by}">{by}</a>'


def when(ck):
    day = datetime.date.fromisoformat(ck["date"])
    return f"{day.day} {day:%B} {day.year}"


def refs(ids, items, source):
    """Links that choose items of the same page by their labels, and plain names for those of
    another."""
    out = []
    for ref in ids:
        it = items.get(ref)
        if it and it["source"] == source:
            out.append(f'<a class="pick" href="#{esc(it["id"], quote=True)}">'
                       f'{esc(it["label"])}</a>')
        else:
            out.append(esc(ref))
    return ", ".join(out)


def state(it, items):
    """The line that says whether a person has checked the item."""
    ck, st = it["check"], it["status"]
    signed = f"Checked by {who(ck)} on {when(ck)}" if ck else ""
    if st == "missing":
        return ""
    if st == "broken":
        names = ", ".join(f"<code>{esc(n)}</code>" for n in it["unresolved"])
        return f"No longer resolves: {names}."
    if st == "unproved":
        names = ", ".join(f"<code>{esc(n)}</code>" for n in it["axioms"])
        return f"Not proved: rests on {names}." + (f" {signed}." if signed else "")
    if st == "unchecked":
        return "Not yet checked."
    if st == "stale":
        return f"{signed}; the statement has changed since."
    if st == "relies":
        rest = it["blocking"]
        verb = "is" if len(rest) == 1 else "are"
        return f"{signed}, relying on {refs(rest, items, it['source'])}, which {verb} not."
    return f"{signed}."


def head(i):
    """The run-in heading of an item: its kind and the source's own name for it, with a mark when a
    person has checked it."""
    kind, label = esc(i["kind"].capitalize()), esc(i["label"])
    name = (f'{kind} <span class="no">{label}.</span>' if label.startswith("(")
            else f'{kind}<span class="no">, {label}.</span>')
    mark, ck = "", i["check"]
    if ck and i["status"] in ("checked", "relies"):
        mark = (f'<span class="mark" title="Checked by {esc(ck["by"], quote=True)} on '
                f'{when(ck)}">✓</span>')
    elif ck and i["status"] == "stale":
        mark = ('<span class="mark stale" title="Its statement has changed since it was '
                'checked">✓</span>')
    return f'<span class="head">{name}</span>{mark}'


# A paragraph of a docstring that names a work and the labels of examples or of inference
# judgments of it, as in `Examples [gajewski-2011]: (14a); (15b)` and
# `Inferences [gajewski-2011]: (5); (6)`: the text sets each as the source prints it, from the
# data.
DRAWN = re.compile(r"(?m)^[ \t]*(Examples|Inferences) \[(" + CITE + r")\]:[ \t]+(\S.*)$")
# How an inference judgment is set between its premises and its hypothesis.
ARROW = {"entailment": "\u21d2", "neutral": "\u21cf", "nonEntailment": "\u21cf",
         "contradiction": "\u21d2 not:"}


def inferred(page, key, labels, count):
    """Inference judgments of a work drawn from its data, each numbered as an example of the
    text: the premises, then the hypothesis after the arrow of its label. Two rows under one
    label that are each other's converse and both entailments are set as one equivalence."""
    out = []
    for label in (x.strip() for x in labels.split(";")):
        rows = page.site.inferences(key).get(label)
        if not rows:
            sys.exit(f"topics: [{key}] has no inference {label}")
        both = (len(rows) == 2 and all(r["label"] == "entailment" for r in rows)
                and rows[0]["premises"] == [rows[1]["hypothesis"]]
                and rows[1]["premises"] == [rows[0]["hypothesis"]])
        for row in rows[:1] if both else rows:
            count[0] += 1
            lines = "".join(f'<p class="ext">{esc(p)}</p>' for p in row["premises"])
            arrow = "\u21d4" if both else ARROW[row["label"]]
            out.append(
                f'<div class="ex own"><span class="exno head">Example '
                f'<span class="no">{count[0]}.</span></span><div>{lines}'
                f'<p class="ext">{arrow} {esc(row["hypothesis"])}</p>'
                f'<p class="exr">{esc(page.site.label(key))}, {esc(label)}</p></div></div>')
    return out



def drawn(page, key, labels, count):
    """Examples of a work drawn from its data, each numbered as an example of the text."""
    out = []
    for label in (x.strip() for x in labels.split(";")):
        row = page.site.rows(key).get(label)
        if row is None:
            sys.exit(f"topics: [{key}] has no example {label}")
        count[0] += 1
        under = (f'<p class="exr">\u2018{esc(row["translation"])}\u2019</p>'
                 if row.get("translation") else "")
        out.append(
            f'<div class="ex own"><span class="exno head">Example '
            f'<span class="no">{count[0]}.</span></span><div><p class="ext">'
            f'<span class="exj">{esc(MARK.get(row.get("judgment"), ""))}</span>'
            f'{esc(row["primaryText"])}</p>{under}'
            f'<p class="exr">{esc(page.site.label(key))}, {esc(label)}</p></div></div>')
    return out


def module_doc(page, doc, opening=False, examples=None, count=None):
    """A module docstring as the parts of a text: what belongs to its body, and the sections that
    close it. The title is left out, and so are the lists of main declarations, which the text
    itself replaces. A paragraph
    that is only the number of one of `examples`, a source's own, is set as that example."""
    body, tail, section = [], [], None
    count = [0] if count is None else count
    doc = DRAWN.sub(lambda m: f"{m.group(1).upper()}OF {m.group(2)} FROM {m.group(3)}", doc)
    for kind, content in page.blocks(doc):
        pull = (re.fullmatch(r"<p>(EXAMPLES|INFERENCES)OF (\S+) FROM (.*)</p>", content)
                if kind == "p" else None)
        if pull:
            draw = drawn if pull.group(1) == "EXAMPLES" else inferred
            body += draw(page, pull.group(2), html.unescape(pull.group(3)), count)
            continue
        if kind == "h1":
            continue
        if kind[0] == "h":
            section = content
            if content in CLOSING:
                tail.append(f'<h2 class="sec">{esc(CLOSING[content])}</h2>')
            elif not LISTS.match(content):
                body.append(f'<h2 class="sec">{page.inline(content)}</h2>')
        elif section in CLOSING:
            cls = "refs" if section == "References" else "prose"
            tail.append(f'<div class="{cls}">{content}</div>')
        elif not (section and LISTS.match(section)):
            label = re.fullmatch(r"<p>(\([0-9a-z]+\))</p>", content)
            row = (examples or {}).get(label.group(1)) if label else None
            body.append(example(row) if row else f'<div class="prose">{content}</div>')
    return body, tail


def example(row, item=None):
    """An example as a paper sets it: its number, the mark of its judgment, the sentence, and
    under it a translation and the readings the paper reports. The number leads to `item`, the
    item about the example, where there is one."""
    mark = MARK.get(row.get("judgment"), "")
    under = ([f'<p class="exr">\u2018{esc(row["translation"])}\u2019</p>']
             if row.get("translation") else [])
    for reading in row.get("readings", ()):
        under.append(f'<p class="exr">{esc(MARK.get(reading.get("judgment"), ""))}'
                     f'{esc(reading["name"])}</p>')
    number = esc(row["source"]["paperLabel"])
    if item:
        number = f'<a class="pick" href="#{esc(item, quote=True)}">{number}</a>'
    return (f'<div class="ex"><span class="exno">{number}</span><div>'
            f'<p class="ext"><span class="exj">{esc(mark)}</span>{esc(row["primaryText"])}</p>'
            + "".join(under) + "</div></div>")


def source_page(site, key, sha, lines):
    page = Page(site, site.unit_path(key))
    its = site.sources[key]
    kind, f = site.bib[key]
    items = {f'{i["source"]}/{i["id"]}': i for i in its}
    year = f.get("year", "")
    cite = ". ".join(p for p in (f"{esc(gb.authors(f))} ({esc(year)})", gb.venue(kind, f)) if p)
    record = f"{site_shell.REPO}/blob/main/checks/{key}.toml"
    links = [f'<a href="{page.href("bibliography/#" + key)}">Bibliography</a>']
    study = site.study.get(key)
    if study:
        page.of(study)
        links += [f'<a href="{site_shell.REPO}/blob/main/{study.replace(".", "/")}.lean">'
                  'Lean file</a>']
    links.append(f'<a href="{record}">Record</a>')
    for i in its:
        for d in i["decls"]:
            page.cover.setdefault(d, []).append((i["id"], i["label"]))

    # The study file's header opens the page and its notes and references close it. A line then
    # says that what follows is the source's own items, restated in the record, and who has
    # checked them.
    header = site.texts.get(study, {}).get("docs", [])[:1]
    body, tail = (module_doc(page, header[0]["doc"], opening=True,
                             examples=site.examples.get(key)) if header else ([], []))
    checked = [i for i in its if i["status"] in ("checked", "relies")]
    signers = list(dict.fromkeys(who(i["check"]) for i in checked))
    count = f'{len(its)} item{"" if len(its) == 1 else "s"}'
    if not checked:
        tally = f"None of the {count} has been checked against the paper yet."
    elif len(checked) == len(its):
        tally = f'All {count} have been checked against the paper, by {" and ".join(signers)}.'
    else:
        tally = (f'{len(checked)} of the {count} have been checked against the paper, by '
                 f'{" and ".join(signers)}; they carry a mark.')
    formal = people(site.texts.get(study, {}).get("credit"))
    wrote = people(site.records.get(key))
    body.append('<p class="prov">' + (f"Formalized by {formal}. " if formal else "")
                + f'What follows restates the paper item by item, from its <a href="{record}">'
                f'check record</a>{" by " + wrote if wrote else ""}. {tally}</p>')
    panel, examples, shown = {}, site.examples.get(key, {}), set()
    for i in its:
        iid = esc(i["id"], quote=True)
        if i["section"]:
            n, _, title = i["section"].partition(" ")
            body.append(f'<h2 class="sec"><span class="n">{esc(n)}</span>{esc(title)}</h2>'
                        if n.startswith("§") else f'<h2 class="sec">{esc(i["section"])}</h2>')
        claim = page.prose(i["claim"]).replace("<p>", f"<p>{head(i)} ", 1)
        # A datum is set as the paper's example, from the example data, above what is claimed.
        row = examples.get(i["label"]) if i["kind"] == "datum" else None
        shown.add(i["label"] if row else None)
        body.append(f'<article class="item" id="{iid}" tabindex="0">'
                    f'{example(row) if row else ""}{claim}</article>')
        line = state(i, items)
        if i["relies"] and i["status"] != "relies":
            verb = "defines" if len(i["relies"]) == 1 else "define"
            uses = f"Its statement uses what {refs(i['relies'], items, key)} {verb}."
            line = f"{line} {uses}" if line else uses
        if people(i.get("credit")):
            line = f'Claim by {people(i["credit"])}. {line}'.strip()
        if i["id"] in lines:
            line += (" " if line else "") + f'<a href="{record}#L{lines[i["id"]]}">Record</a>.'
        how = f'<p class="rel">{RELATION[i["relation"]]}</p>' if i["relation"] in RELATION else ""
        panel[i["id"]] = {"how": how + page.prose(i["notes"]), "decls": i["decls"],
                          "state": line}

    # Every example of the paper, to browse; one an item is about leads to the item.
    if examples:
        about = {i["label"]: i["id"] for i in its if i["kind"] == "datum"}
        body.append('<h2 class="sec" id="examples">Examples</h2>'
                    + "".join(example(row, about.get(label)) for label, row in examples.items()))
    label = site.label(key)
    chart = page.chart(key, label, [d for i in its for d in i["decls"]])
    site.routes[key] = page.route
    return page.path, page.render(
        gb.tex_text(f.get("title", key)), f'<a href="{page.href("docs/")}">Docs</a> / {esc(label)}',
        gb.tex_html(f.get("title", key)), cite, body + tail, links, chart, panel, sha)


def declaration(site, page, x, count, panel):
    """A documented declaration as an item of a text: its kind and number, then its docstring.
    What is shown beside it when it is chosen goes into `panel`."""
    name = x["name"]
    kw = keyword(site.nodes[name])
    if kw == "instance":   # an instance of a property is a fact, of a structure a definition
        kw = site.nodes[name]["kind"]
    heading = (f'<span class="head">{HEAD.get(kw, kw.capitalize())} '
               f'<span class="no">{count}.</span></span>')
    doc = page.prose(x["doc"])
    doc = (doc.replace("<p>", f"<p>{heading} ", 1) if doc.startswith("<p>")
           else f"<p>{heading}</p>{doc}")
    states = [f'States <a href="{page.href(site.unit_path(i["source"]) + "#" + i["id"])}">'
              f'{esc(i["label"])} of {esc(site.label(i["source"]))}</a>.'
              for i in site.stated.get(name, ())]
    panel[name] = {"how": "", "decls": [name], "state": " ".join(states)}
    return f'<article class="item" id="{esc(name, quote=True)}" tabindex="0">{doc}</article>'


def load_topics():
    """The topics of `topics/`: each a title and its articles in order, an article a title
    and the files or sections of files it draws on, a section written
    `Module#Heading`."""
    topics = []
    for path in sorted((ROOT / "topics").glob("*.toml")):
        with open(path, "rb") as f:
            topics.append(dict(tomllib.load(f), slug=path.stem))
    return topics


def section(site, ref):
    """The module of an article's section and the lines it spans: the whole file, or from the
    heading it names to the next heading of that level or above."""
    module, _, heading = ref.partition("#")
    if module not in site.shown:
        sys.exit(f"topics: {module} has no text")
    if not heading:
        return module, 0, float("inf")
    start = level = None
    for d in sorted(site.texts[module]["docs"], key=lambda d: d["line"]):
        m = re.match(r"(#+)\s+(.*)", d["doc"].strip().split("\n")[0])
        if not m:
            continue
        if start is None and m.group(2).strip() == heading:
            start, level = d["line"], len(m.group(1))
        elif start is not None and len(m.group(1)) <= level:
            return module, start, d["line"]
    if start is None:
        sys.exit(f"topics: {module} has no section headed {heading!r}")
    return module, start, float("inf")


def check_topics(site, topics):
    """An article states nothing in terms of a later one: no statement of a declaration it
    draws on mentions a declaration of an article after it."""
    for topic in topics:
        at = {}
        for n, article in enumerate(topic["article"]):
            for ref in article["sections"]:
                module, lo, hi = section(site, ref)
                for d in site.texts[module]["decls"]:
                    if lo <= d["line"] < hi:
                        at.setdefault(d["name"], n)
        titles = [a["title"] for a in topic["article"]]
        ahead = sorted({f"{titles[n]!r} uses {u}, of the later {titles[at[u]]!r}, in {d}"
                        for d, n in at.items() if d in site.nodes
                        for u in site.nodes[d]["uses"] if at.get(u, -1) > n})
        if ahead:
            sys.exit(f"topics/{topic['slug']}.toml is out of order:\n" + "\n".join(ahead))


def slug(title):
    """A title as a path segment."""
    return re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")


def article_path(topic, n):
    return f"docs/topics/{topic['slug']}/{slug(topic['article'][n]['title'])}/"


def entries(site, category):
    """The declarations a category lists: those of its files that are of its type."""
    of = " : " + category["of"].split(".")[-1]
    return [d["name"] for module in category["files"]
            for d in sorted(site.texts[module]["decls"], key=lambda d: d["line"])
            if d["name"] in site.nodes and site.nodes[d["name"]]["display"].endswith(of)]


def entry_path(topic, k, name):
    return (f"docs/topics/{topic['slug']}/{slug(topic['category'][k]['title'])}/"
            f"{name.split('.')[-1]}/")


def entry_page(site, topic, k, category, name, sha):
    """Everything stated about a declaration: its definition, then each declaration whose
    statement mentions it, under the file that states it. One with no docstring is set by its
    name, since here the statements are the text."""
    page = Page(site, entry_path(topic, k, name))
    short = name.split(".")[-1]
    about = {}
    for other, node in site.nodes.items():
        if name in node["uses"] and not generated(other) and not plumbing(node["module"]):
            about.setdefault(node["module"], []).append(other)
    docs = {d["name"]: d for t in site.texts.values() for d in t["decls"]}
    page.here = {name} | {d for ds in about.values() for d in ds}
    body, panel, count = [], {}, 1
    body.append(declaration(site, page, docs[name], 1, panel))
    order = sorted(about, key=lambda m: (len(site.reach(m)), m))
    for module in order:
        link = (f'<a href="{page.href(site.unit_path(site.unit(module)))}">'
                f'{page.inline(site.unit_title(site.unit(module)))}</a>')
        body.append(f'<h2 class="sec">{link}</h2>')
        for other in sorted(about[module], key=lambda d: docs[d]["line"] if d in docs else 0):
            count += 1
            if other in docs and docs[other]["doc"]:
                body.append(declaration(site, page, docs[other], count, panel))
            else:
                kw = HEAD.get(keyword(site.nodes[other]), "Statement")
                panel[other] = {"how": "", "decls": [other], "state": ""}
                body.append(
                    f'<article class="item" id="{esc(other, quote=True)}" tabindex="0"><p>'
                    f'<span class="head">{kw} <span class="no">{count}.</span></span> '
                    f'<code>{esc(other.split(".")[-1])}</code></p></article>')
    names = entries(site, category)
    at = names.index(name)
    links = [f'<a href="{page.href(entry_path(topic, k, names[j]))}">{word}: '
             f'<code>{esc(names[j].split(".")[-1])}</code></a>'
             for j, word in ((at - 1, "Previous"), (at + 1, "Next")) if 0 <= j < len(names)]
    site.titles[page.path] = short
    crumbs = (f'<a href="{page.href("docs/")}">Docs</a> / '
              f'<a href="{page.href("docs/topics/" + topic["slug"] + "/")}">{esc(topic["title"])}</a> / '
              f'{esc(category["title"])}')
    return page.path, page.render(
        short, crumbs, f"<code>{esc(short)}</code>", esc(category["title"]), body, links,
        page.chart(page.path, short, sorted(page.here)), panel, sha)


def prune(body):
    """The parts of a text without the headings that nothing follows: a section whose
    declarations all lack a docstring has no text, and its heading would stand alone."""
    head = '<h2 class="sec">'
    return [part for k, part in enumerate(body)
            if not (part.startswith(head)
                    and (k + 1 == len(body) or body[k + 1].startswith(head)))]


def article_page(site, topic, n, sha):
    article, articles = topic["article"][n], topic["article"]
    page = Page(site, article_path(topic, n))
    spans = [section(site, ref) for ref in article["sections"]]
    shown = [(module, [d for d in site.shown[module] if lo <= d["line"] < hi],
              [d for d in site.texts[module]["docs"] if lo <= d["line"] < hi], lo)
             for module, lo, hi in spans]
    page.here = {d["name"] for _, decls, _, _ in shown for d in decls}
    page.of(*{module for module, _, _, _ in shown})
    body, panel, count = [], {}, [0]
    for module, decls, docs, lo in shown:
        if lo == 0 and len(shown) > 1:   # a whole file among others, under its own title
            body.append(f'<h2 class="sec">{page.inline(site.titles[module])}</h2>')
        stream = sorted([(d["line"], "doc", d) for d in docs]
                        + [(d["line"], "decl", d) for d in decls], key=lambda t: t[0])
        for _, what, x in stream:
            if what == "doc":
                body += module_doc(page, x["doc"], count=count)[0]
            else:
                count[0] += 1
                body.append(declaration(site, page, x, count[0], panel))
    title = article["title"]
    site.titles[page.path] = title   # the chart names the page it is drawn for
    crumbs = (f'<a href="{page.href("docs/")}">Docs</a> / '
              f'<a href="{page.href("docs/topics/" + topic["slug"] + "/")}">{esc(topic["title"])}</a>')
    links = [f'<a href="{page.href(article_path(topic, k))}">{word}: '
             f'{page.inline(articles[k]["title"])}</a>'
             for k, word in ((n - 1, "Previous"), (n + 1, "Next")) if 0 <= k < len(articles)]
    files = ", ".join(f'<a href="{page.href(site.text_path(m))}">{page.inline(site.titles[m])}</a>'
                      for m in dict.fromkeys(m for m, _, _, _ in shown))
    return page.path, page.render(
        title, crumbs, page.inline(title),
        f"Article {n + 1} of {len(articles)} on {esc(topic['title'].lower())} · from {files}",
        prune(body), links,
        page.chart(page.path, title, sorted(page.here)), panel, sha)


def module_page(site, module, sha):
    page = Page(site, site.text_path(module)).of(module)
    text, shown = site.texts[module], site.shown[module]
    page.here = {d["name"] for d in shown}
    stream = sorted([(d["line"], "doc", d) for d in text["docs"]]
                    + [(d["line"], "decl", d) for d in shown], key=lambda t: t[0])
    body, tail, panel, count, title = [], [], {}, [0], site.titles[module]
    first = min(text["docs"], key=lambda d: d["line"], default=None)
    for _, what, x in stream:
        if what == "doc":
            more, closing = module_doc(page, x["doc"], opening=x is first, count=count)
            body += more
            tail += closing
            continue
        count[0] += 1
        body.append(declaration(site, page, x, count[0], panel))
    body = prune(body)
    bare = site.bare[module]
    if bare:
        rows = []
        for name in bare:
            panel[name] = {"how": "", "decls": [name], "state": ""}
            rows.append(f'<article class="item" id="{esc(name, quote=True)}" tabindex="0"><p>'
                        f'<code>{esc(name.split(".")[-1])}</code></p></article>')
        page.here |= set(bare)
        what = "declaration" if len(bare) == 1 else "declarations"
        body.append(f'<details class="bare"><summary>{len(bare)} {what} without a docstring'
                    f'</summary>{"".join(rows)}</details>')

    # Under the file: the sources whose items it states, and the files that use it where no
    # longer path says so.
    below = {}
    for d in text["decls"]:
        for i in site.stated.get(d["name"], ()):
            below.setdefault(i["source"], []).append(i["label"])
    below = {key: ", ".join(dict.fromkeys(labels)) for key, labels in below.items()}
    for m in sorted(site.shown | site.source.keys(), key=lambda m: site.titles[m]):
        if module in site.uses[m] and not any(module in site.reach(c)
                                              for c in site.uses[m] if c != module):
            below.setdefault(site.unit(m), ", ".join(sorted(site.named.get((m, module), ()))))

    parts = module.split(".")
    crumbs = f'<a href="{page.href("docs/")}">Docs</a> / ' + esc(
        " / ".join(parts[1:-1] if parts[0] == "Linglib" else parts[:-1]))
    links = [f'<a href="{site_shell.REPO}/blob/main/{module.replace(".", "/")}.lean">Source</a>']
    # The routes through this page: for each source it leads to, the pages in order, then the
    # source, and where this page stands among them.
    routes = {}
    for key, route in site.routes.items():
        if module in route:
            stops = [[site.unit_title(m), page.root + site.unit_path(m)] for m in route + [key]]
            routes[key] = {"to": site.label(key), "pages": stops, "at": route.index(module)}
    return page.path, page.render(
        title, crumbs, page.inline(title),
        (f"{people(text.get('credit'))} · " if people(text.get("credit")) else "")
        + f"<code>{esc(module)}</code>", body + tail, links,
        page.chart(module, title, [d["name"] for d in text["decls"]], list(below.items())),
        panel, sha, routes)


def simple_page(site, path, title, crumbs, lede, body, sha):
    """A page of lists: the front page of the topics, a topic's contents, the list of files."""
    page = site_shell.render((PAGE / "index.html").read_text(encoding="utf-8"),
                             "../" * path.count("/"), "Docs", sha)
    fill = {"<!--TITLE-->": esc(title), "<!--H1-->": esc(title), "<!--CRUMBS-->": crumbs,
            "<!--LEDE-->": f'<p class="lede">{lede}</p>' if lede else "",
            "<!--BODY-->": "\n".join(body)}
    for mark, value in fill.items():
        assert page.count(mark) == 1, f"the index needs exactly one {mark}"
        page = page.replace(mark, value)
    return path, with_math(page, (lede or "") + "\n".join(body))


def first_sentence(doc):
    """The first sentence of a docstring, without a citation in parentheses."""
    text = " ".join((doc or "").split())
    text = re.sub(r"\s*\(\[" + CITE + r"\][^)]*\)", "", text)
    return re.split(r"(?<=[.!?])\s", text, maxsplit=1)[0]


def lead(site, topic):
    """The sentence that opens a topic: the first of the file its `lead` names, so that what a
    topic is said to be about is what the library says."""
    module = topic["lead"]
    if module not in site.texts:
        sys.exit(f"topics: {module}, the lead of {topic['slug']}, has no text")
    doc = min(site.texts[module]["docs"], key=lambda d: d["line"])["doc"]
    paragraphs = [p for p in re.split(r"\n\s*\n", doc.strip()) if not p.lstrip().startswith("#")]
    return first_sentence(paragraphs[0]) if paragraphs else ""


def area_of(module):
    """The directory of a file, as the list of files heads it."""
    parts = module.split(".")
    return " / ".join((parts[1:] if parts[0] == "Linglib" else parts)[:-1])


def area_map(site, page, topics=()):
    """A map of the files with a text: a mark for each directory, sized by its files, below the
    directories whose statements its own use, and a mark for each source below the directories
    its study rests on. A directory's mark opens its files and a source's its page. Only the
    landmarks are labelled: the sources, the directories that open a topic, and the directories
    with several files or that several others rest on. The rest show their name when pointed
    at. The colour of a mark is its top directory, named in the key."""
    areas = {}
    for module in site.shown:
        areas.setdefault(area_of(module), []).append(module)
    uses = {a: set() for a in areas}
    for a, modules in areas.items():
        for m in modules:
            uses[a] |= {area_of(u) for u in site.uses[m] if u in site.shown} - {a}
    for key, module in site.study.items():
        uses[key] = {area_of(u) for u in site.uses.get(module, ()) if u in site.shown}

    # Directories may use each other, so the levels are those of the groups of directories that
    # reach one another: a group is below the groups it uses, and its members share a level.
    def closure(a):
        seen, todo = set(), list(uses[a])
        while todo:
            b = todo.pop()
            if b not in seen:
                seen.add(b)
                todo += uses[b]
        return frozenset(seen)

    reach = {a: closure(a) for a in uses}
    group = {a: frozenset({a} | {b for b in reach[a] if a in reach[b]}) for a in uses}

    @functools.lru_cache(None)
    def level(g):
        return 1 + max((level(group[b]) for a in g for b in uses[a] if b not in g), default=-1)

    def depth(a):
        return level(group[a])

    # A link is drawn unless a longer way round says the same; within a group every use is.
    links = [(a, b) for a in uses for b in uses[a]
             if b in group[a] or not any(b in reach[c] for c in uses[a]
                                         if c != b and c not in group[a] and c not in group[b])]
    rested = {a: sum(1 for b in uses if a in uses[b]) for a in uses}
    leads = {area_of(t["lead"]) for t in topics}
    landmark = {a for a in uses if a in site.sources or a in leads
                or len(areas[a]) >= 3 or rested[a] >= 3}
    tops = sorted({a.split(" / ")[0] for a in areas})
    rows = {}
    for a in uses:
        rows.setdefault(depth(a), []).append(a)
    width, row, top = 720, 84, 46
    x, y, marks = {}, {}, []
    for lv in sorted(rows):
        def over(a):
            up = [x[b] for g in [group[a]] for c in g for b in uses[c] if b in x]
            return sum(up) / len(up) if up else 0
        rows[lv].sort(key=lambda a: (over(a), min(group[a]), a))
        for k, a in enumerate(rows[lv]):
            x[a], y[a] = width * (k + 1) / (len(rows[lv]) + 1), top + 30 + lv * row
    half = {a: 5.5 if a in site.sources else 3 + min(len(areas[a]), 6) for a in uses}
    name = {a: site.label(a) if a in site.sources else " / ".join(a.split(" / ")[1:]) or a
            for a in uses}
    # A landmark's label drops a line where it would run into the one before it in its row.
    drop = {}
    for lv in rows:
        edge = None
        for a in sorted((a for a in rows[lv] if a in landmark), key=lambda a: x[a]):
            wide = 4.2 * len(name[a]) + 6
            drop[a] = 16 if edge is not None and x[a] - wide < edge and not drop.get(edge_of) else 0
            edge, edge_of = x[a] + wide, a
    for a in uses:
        source = a in site.sources
        cls = "gl mark" if a in landmark else "gl quiet"
        ty = y[a] + half[a] + 17 + drop.get(a, 0)
        text = (f'<text class="{cls}" x="{x[a]:.0f}" y="{ty:.0f}" text-anchor="middle">'
                f'{esc(name[a])}</text>')
        if source:
            mark = f'<circle class="gn study" cx="{x[a]:.0f}" cy="{y[a]:.0f}" r="5.5"/>'
            href, why = page.href(site.unit_path(a)), gb.tex_text(site.bib[a][1].get("title", ""))
        else:
            h = half[a]
            mark = (f'<rect class="gn t{tops.index(a.split(" / ")[0])}" x="{x[a] - h:.1f}" '
                    f'y="{y[a] - h:.1f}" width="{2 * h:.0f}" height="{2 * h:.0f}" rx="2"/>')
            href = "files/#" + slug(a)
            why = a + ": " + ", ".join(sorted(site.titles[m] for m in areas[a]))
        marks.append(f'<a href="{esc(href, quote=True)}"><title>{esc(why)}</title>{mark}{text}</a>')
    key = "".join(
        f'<rect class="gn t{k}" x="{16 + 110 * k}" y="6" width="10" height="10" rx="2"/>'
        f'<text class="gl" x="{32 + 110 * k}" y="15">{esc(t)}</text>' for k, t in enumerate(tops))
    lines = [f'<line class="gbase" x1="16" y1="{top}" x2="{width - 16}" y2="{top}"/>'
             f'<text class="gl base" x="{width - 16}" y="{top - 9}" text-anchor="end">'
             'mathlib and Core</text>']
    lines += [f'<path class="ge" d="M{x[a]:.0f},{top} L{x[a]:.0f},{y[a] - half[a] - 2:.0f}"/>'
              for a in rows.get(0, ())]
    for a, b in links:
        if y[a] == y[b]:    # two directories of a group, side by side
            lift = y[a] - 16 - abs(x[a] - x[b]) / 12
            ya, yb = y[a] - half[a] - 2, y[b] - half[b] - 2
            lines.append(f'<path class="ge" d="M{x[b]:.0f},{yb:.0f} '
                         f'Q{(x[a] + x[b]) / 2:.0f},{lift:.0f} {x[a]:.0f},{ya:.0f}"/>')
            continue
        y1, y2 = y[b] + half[b] + 2, y[a] - half[a] - 2
        mid = (y1 + y2) / 2
        lines.append(f'<path class="ge" d="M{x[b]:.0f},{y1:.0f} C{x[b]:.0f},{mid:.0f} '
                     f'{x[a]:.0f},{mid:.0f} {x[a]:.0f},{y2:.0f}"/>')
    height = max(y.values()) + 40
    return (f'<svg class="chart" viewBox="0 0 {width} {height:.0f}" role="img" '
            'aria-label="The files with a text, each directory below the directories it rests on">'
            + key + "".join(lines + marks) + "</svg>")


def index_page(site, sha, topics=()):
    """The front page: a map of the files with a text, then the topics and the papers."""
    page = Page(site, "docs/")
    body = [area_map(site, page, topics),
            f'<p class="more"><a href="files/">All {len(site.shown)} files</a>, by directory.</p>']
    if topics:
        rows = "\n".join(
            f'<li><a href="topics/{esc(topic["slug"], quote=True)}/"><strong>{esc(topic["title"])}'
            f'</strong></a><span class="about">{page.inline(lead(site, topic), links=False)}</span>'
            f'<span class="tally">{len(topic["article"])} articles</span></li>' for topic in topics)
        body.append(f'<h2>Topics</h2>\n<ul class="topics">\n{rows}\n</ul>')
    rows = []
    for key, its in sorted(site.sources.items(), key=lambda kv: gb.surname(
            site.bib[kv[0]][1].get("author") or site.bib[kv[0]][1].get("editor") or kv[0])):
        f = site.bib[key][1]
        done = sum(1 for i in its if i["status"] == "checked")
        count = f'{len(its)} item{"" if len(its) == 1 else "s"}'
        tally = f"{count}, {done} checked" if done else count
        cls = "all" if done == len(its) else "some" if done else "none"
        rows.append(f'<li class="source {cls}">'
                    f'<a href="{esc(site.unit_path(key).removeprefix("docs/"), quote=True)}">'
                    f'<strong>{esc(site.label(key))}</strong> '
                    f'{gb.tex_html(f.get("title", ""))}</a>'
                    f'<span class="tally">{tally}</span></li>')
    if rows:
        body.append('<h2>Papers</h2>\n<ul class="sources">\n' + "\n".join(rows) + "\n</ul>")
    return simple_page(site, "docs/", "Docs", "", "", body, sha)[1]


def topic_page(site, topic, sha):
    """A topic's contents: its articles in order, then its categories,
    an entry under the sentence that defines it."""
    path = f"docs/topics/{topic['slug']}/"
    page = Page(site, path)
    articles = "\n".join(
        f'<li><a href="{slug(c["title"])}/">{page.inline(c["title"])}</a></li>'
        for n, c in enumerate(topic["article"]))
    body = [f'<ol class="articles">\n{articles}\n</ol>']
    docs = {d["name"]: d["doc"] for t in site.texts.values() for d in t["decls"]}
    for k, category in enumerate(topic.get("category", [])):
        rows = "\n".join(
            f'<li><a href="{esc(entry_path(topic, k, name).removeprefix(path), quote=True)}">'
            f'{page.inline(first_sentence(docs.get(name)) or name.split(".")[-1], links=False)}'
            f'</a></li>' for name in entries(site, category))
        body.append(f'<h2>{esc(category["title"])}</h2>\n<ul class="entries">\n{rows}\n</ul>')
    return simple_page(site, path, topic["title"], f'<a href="{page.href("docs/")}">Docs</a>',
                       page.inline(lead(site, topic), links=False), body, sha)


def files_page(site, sha):
    """Every file with a page, under the directory it is in, in an order to read them in: a
    file after the files of its directory that its statements use."""
    page = Page(site, "docs/files/")
    areas = {}
    for module in site.shown:
        areas.setdefault(area_of(module), []).append(module)
    body = []
    for area, modules in sorted(areas.items()):
        inside = set(modules)
        modules.sort(key=lambda m: (len(site.reach(m) & inside), m))
        links = "\n".join(f'<li><a href="{page.href(site.text_path(m))}">'
                          f'{page.inline(site.titles[m])}</a></li>' for m in modules)
        body.append(f'<h2 id="{slug(area)}">{esc(area)}</h2>\n<ul class="contents">\n{links}\n'
                    '</ul>')
    return simple_page(site, "docs/files/", "Files", f'<a href="{page.href("docs/")}">Docs</a>',
                       "Each file as a text: its docstrings in order.", body, sha)


def item_lines(key):
    """The line of each item of a check file, by its id."""
    out = {}
    path = ROOT / "checks" / f"{key}.toml"
    if path.exists():
        for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = re.match(r'\s*id\s*=\s*"([^"]+)"', line)
            if m:
                out.setdefault(m.group(1), n)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--checks", type=Path, required=True, help="`checks.py status --json`")
    ap.add_argument("--out", type=Path, required=True, help="the site's root directory")
    args = ap.parse_args()

    studies = {p.stem for p in (ROOT / "Studies").glob("*.lean")}
    site = Site(json.loads(args.checks.read_text(encoding="utf-8")), studies)
    sha = site_shell.git_commit()
    missing = sorted(set(site.sources) - set(site.bib))
    if missing:
        sys.exit("not in references.bib: " + ", ".join(missing))

    topics = load_topics()
    check_topics(site, topics)
    pages = {"docs/": index_page(site, sha, topics)}
    pages.update([files_page(site, sha)] + [topic_page(site, topic, sha) for topic in topics])
    pages.update(article_page(site, topic, n, sha)
                 for topic in topics for n in range(len(topic["article"])))
    pages.update(entry_page(site, topic, k, category, name, sha)
                 for topic in topics for k, category in enumerate(topic.get("category", []))
                 for name in entries(site, category))
    pages.update(source_page(site, key, sha, item_lines(key)) for key in site.sources)
    pages.update(module_page(site, module, sha) for module in site.shown)
    # doc-gen4's pages, where a link to a file without a text lands, are there in a composed
    # site and not when the pages are written alone.
    composed = (args.out / "docs" / "declarations").exists()

    def file_of(path):
        return args.out / path / "index.html" if path.endswith("/") else args.out / path

    for path, page in pages.items():
        file_of(path).parent.mkdir(parents=True, exist_ok=True)
        file_of(path).write_text(page, encoding="utf-8")
    # The addresses these pages had under /wiki/ forward to them.
    moved = {"wiki/": "docs/", "wiki/files/": "docs/files/"}
    moved.update((f"wiki/{t['slug']}/", f"docs/topics/{t['slug']}/") for t in topics)
    moved.update((path.replace("docs/topics/", "wiki/", 1), path) for path in pages
                 if path.startswith("docs/topics/"))
    moved.update((site.old_path(m), site.text_path(m)) for m in site.shown)
    moved.update((site.old_path(site.study[key]) if key in site.study else f"wiki/papers/{key}/",
                  site.unit_path(key)) for key in site.sources)
    for old, new in moved.items():
        href = posixpath.relpath(new, old) + ("/" if new.endswith("/") else "")
        (args.out / old).mkdir(parents=True, exist_ok=True)
        (args.out / old / "index.html").write_text(
            REDIRECT.format(href=esc(href, quote=True), js=json.dumps(href)), encoding="utf-8")
    # A link from one of these pages to another page of the docs must land: on a page written
    # here or, in a composed site, on one of doc-gen4's.
    dead = []
    for p, page in pages.items():
        base = p if p.endswith("/") else posixpath.dirname(p) + "/"
        for t in set(re.findall(r'href="([^"#?]+)', page)):
            if ":" in t:   # another site
                continue
            target = posixpath.normpath(posixpath.join(base, t)) + ("/" if t.endswith("/") else "")
            if not target.startswith("docs/") or target in pages:
                continue
            if composed and not file_of(target).exists():
                dead.append((p, t))
    for p, t in dead:
        print(f"{p}: no page at {t}", file=sys.stderr)
    print(f"wrote {args.out}: {len(site.sources)} source{'' if len(site.sources) == 1 else 's'}, "
          f"{len(site.items)} items, {len(site.shown)} files as texts")
    sys.exit(1 if dead else 0)


if __name__ == "__main__":
    main()
