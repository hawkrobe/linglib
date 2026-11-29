#!/usr/bin/env python3
"""Check that every definition of a file shown as a text has a docstring.

A file is shown as a text when the docs workflow names it or a statement of a named file reaches
it (`checks.py status --json --texts ...`). Its page is its docstrings in order, so a definition
without one is missing from the page. Lemmas may stay bare.

Without `--checks` the export is made here, with the `--texts` the docs workflow passes.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

import gen_checks_pages as pages

ROOT = Path(__file__).resolve().parent.parent
DEFINING = ("def", "abbrev", "structure", "class", "inductive")


def workflow_texts():
    """The `--texts` arguments of the export in the docs workflow."""
    text = (ROOT / ".github" / "workflows" / "docs.yml").read_text(encoding="utf-8")
    m = re.search(r"checks\.py status --json --texts ([^>\n]+)>", text)
    if not m:
        sys.exit("check_texts: no `checks.py status --json --texts` in docs.yml")
    return m.group(1).split()


def undocumented(site):
    """For each file shown as a text, its definitions without a docstring."""
    out = {}
    for module in sorted(site.shown):
        names = [d["name"] for d in site.texts[module]["decls"]
                 if not d["doc"] and d["name"] in site.nodes and not pages.generated(d["name"])
                 and pages.keyword(site.nodes[d["name"]]) in DEFINING]
        if names:
            out[module] = names
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--checks", type=Path, help="an export to read in place of making one")
    args = ap.parse_args()
    if args.checks:
        data = json.loads(args.checks.read_text(encoding="utf-8"))
    else:
        out = subprocess.run([sys.executable, str(ROOT / "scripts" / "checks.py"), "status",
                              "--json", "--texts", *workflow_texts()],
                             cwd=ROOT, capture_output=True, text=True)
        if out.returncode:
            sys.exit(out.stderr)
        data = json.loads(out.stdout)
    studies = {p.stem for p in (ROOT / "Studies").glob("*.lean")}
    site = pages.Site(data, studies)
    missing = undocumented(site)
    for module, names in missing.items():
        for name in names:
            print(f"{module}: {name} is a definition without a docstring")
    count = sum(map(len, missing.values()))
    print(f"{len(site.shown)} files shown as texts, {count} definitions without a docstring")
    sys.exit(1 if count else 0)


if __name__ == "__main__":
    main()
