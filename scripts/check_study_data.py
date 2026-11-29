#!/usr/bin/env python3
"""Check that a study reads its data through the index of its data file.

A data file generates the finite type of its rows and each declared column as a function on that
type (`Linglib/Data/Examples/README.md`, § Index). A study that uses data quantifies over that
type and reads columns through those functions. Two rules:

- No quantification over a list of rows (`∀ e ∈ Examples.all`, `∀ f ∈ Wordlist.all`): the kernel
  then compares rows, which compares every string of both.
- No column read by its string key (`e.feature? "key"`, `e.parse? "key" [...]`, `nat?`, `int?`,
  `bool?`, `decimal?`): the key and the table are checked by nothing, and the strings are parsed
  each time a theorem evaluates the row.

Studies listed in `scripts/study_data_baseline.txt` predate the rule and are exempt until they
are migrated or removed; a listed study that passes is reported so it can leave the list.

Usage, from the repository root:

    python3 scripts/check_study_data.py                    # check every study
    python3 scripts/check_study_data.py --write-baseline   # list the studies exempt
"""

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "scripts" / "study_data_baseline.txt"
USES_DATA = re.compile(r"^(?:public )?import Linglib\.Data\.(?:Examples|Wordlist)\.", re.M)
RULES = {
    "a list of rows": re.compile(r"∈\s+(?:\w+\.)*(?:Examples|Wordlist)\.(?:all|relations|analyses)\b"
                                 r"|∈\s+all\b"),
    "a string key": re.compile(r"\b(?:feature|parse|parseAll|nat|int|bool|decimal)\?\s+\""),
}
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def breaches(text):
    """The rules a study's code breaks, each with the number of places."""
    code = COMMENT.sub("", text)
    if not USES_DATA.search(text):
        return {}
    return {name: n for name, rule in RULES.items() if (n := len(rule.findall(code)))}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--write-baseline", action="store_true",
                    help="list the studies the rules exempt")
    args = ap.parse_args()
    found = {p.stem: breaches(p.read_text(encoding="utf-8"))
             for p in sorted((ROOT / "Studies").glob("*.lean"))}
    failing = sorted(s for s, b in found.items() if b)
    if args.write_baseline:
        BASELINE.write_text("".join(s + "\n" for s in failing), encoding="utf-8")
        print(f"{len(failing)} studies written to {BASELINE.relative_to(ROOT)}")
        return 0
    exempt = set(BASELINE.read_text(encoding="utf-8").split()) if BASELINE.exists() else set()
    bad = [s for s in failing if s not in exempt]
    for s in bad:
        what = ", ".join(f"{n} by {name}" for name, n in found[s].items())
        print(f"Studies/{s}.lean: reads rows {what}; read them through the index")
    for s in sorted(exempt):
        if s not in found:
            print(f"note: {s} is gone; remove it from {BASELINE.relative_to(ROOT)}")
        elif not found[s]:
            print(f"note: {s} now passes; remove it from {BASELINE.relative_to(ROOT)}")
    print(f"{len(found)} studies, {len(exempt & set(failing))} exempt, {len(bad)} breaches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
