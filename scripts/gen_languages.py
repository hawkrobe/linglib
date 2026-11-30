#!/usr/bin/env python3
"""The language table of `Linglib/Data/`, and the Lean module of its Glottocodes.

Usage:
    python3 scripts/gen_languages.py                    # regenerate Languages.lean
    python3 scripts/gen_languages.py --check            # verify sync, no writes
    python3 scripts/gen_languages.py --sync [<glottolog languages.csv>]

`Linglib/Data/languages.csv` holds one Glottolog row (name, level, macroarea, coordinates) for
each language the data names. Every dataset that names a language names it by a Glottocode of this
table, and each generator rejects a code that is not listed: the examples (`gen_examples.py`), the
language samples (`gen_structure_dataset.py`) and the wordlists (`gen_wordlist.py`). The other
generators import `known_languages` and `glottocode_names` from here.

`Linglib/Data/Languages.lean` is generated from the table: one `Glottocode` per row, in
`namespace Glottocode`, named by its Glottolog name in lowerCamelCase
(`Glottocode.mandarinChinese`), so that Lean code names a language and does not type its code.

`--sync` rewrites the table with the Glottolog row of every Glottocode the data uses or the table
already lists, from a Glottolog CLDF `languages.csv` (by default the pinned release below,
downloaded), and fails on a code Glottolog does not have. A row added by hand for a language that
only a study names is kept. A new language is added by writing its Glottocode in the JSON,
checking the name Glottolog gives it, and running `--sync`.
"""

import csv
import json
import re
import sys
import urllib.request
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_module_frontier import as_module_if_possible  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "Linglib" / "Data"
LANGUAGES = DATA / "languages.csv"
MODULE = DATA / "Languages.lean"
META_LANGUAGE = "stan1293"
GLOTTOLOG = ("https://raw.githubusercontent.com/glottolog/glottolog-cldf/v5.3/cldf/"
             "languages.csv")
LANGUAGE_COLUMNS = ["ID", "Name", "Glottocode", "ISO639P3code", "Level", "Macroarea",
                    "Latitude", "Longitude"]
LEAN_KEYWORDS = {
    "at", "by", "do", "else", "end", "fun", "have", "if", "in", "let", "match", "then", "with",
    "from", "open", "show", "where", "for", "unless", "return", "mut", "calc", "def", "theorem",
    "example", "instance", "class", "structure", "inductive", "namespace", "section", "variable",
    "universe", "import", "axiom", "deriving", "local", "scoped", "private", "protected", "public",
    "partial", "unsafe", "macro", "syntax", "attribute", "abbrev", "opaque", "omit", "include",
}


def language_rows() -> list[dict]:
    """The rows of the language table."""
    with open(LANGUAGES, encoding="utf-8") as f:
        return list(csv.DictReader(f))


def known_languages() -> set[str]:
    """The Glottocodes of the language table."""
    return {row["ID"] for row in language_rows()}


def language_identifier(name: str, where: str) -> str:
    """The lowerCamelCase Lean name of a Glottolog name: its words, the first lowercased, the
    others capitalized, letters kept as Glottolog writes them (`Hixkaryána` → `hixkaryána`) and
    apostrophes dropped within a word (`K'iche'` → `kiche`)."""
    words = re.findall(r"[^\W_]+", re.sub(r"['’ʼ]", "", name))
    if not words:
        sys.stderr.write(f"FATAL: {where}: no Lean name for {name!r}\n")
        sys.exit(1)
    ident = words[0][0].lower() + words[0][1:] + "".join(w[0].upper() + w[1:] for w in words[1:])
    return f"«{ident}»" if ident in LEAN_KEYWORDS or ident[0].isdigit() else ident


def glottocode_names() -> dict[str, str]:
    """The Lean name, in `namespace Glottocode`, of each Glottocode of the table."""
    return {r["ID"]: language_identifier(r["Name"], r["ID"]) for r in language_rows()}


def emit_languages() -> str:
    names: dict[str, str] = {}
    defs = []
    for row in language_rows():
        where = f"{LANGUAGES.relative_to(ROOT)}: {row['ID']}"
        ident = language_identifier(row["Name"], where)
        if ident in names:
            sys.stderr.write(
                f"FATAL: {where}: {ident} also names {names[ident]}; the generator needs "
                f"distinct Glottolog names\n")
            sys.exit(1)
        names[ident] = row["ID"]
        iso = f" (ISO 639-3 `{row['ISO639P3code']}`)" if row["ISO639P3code"] else ""
        level = "" if row["Level"] == "language" else f", a {row['Level']}"
        defs.append(f"/-- {row['Name']}, `{row['ID']}`{iso}{level}. -/\n"
                    f"def {ident} : Glottocode := \"{row['ID']}\"")
    body = "\n\n".join(defs)
    return f"""import Linglib.Data.Glottocode

/-!
# The languages of the data

Auto-generated from `Linglib/Data/languages.csv` by `scripts/gen_languages.py`. Do not edit by
hand; edit the table and re-run the generator. Each Glottolog languoid of the table, a language,
a dialect or a family, is a `Glottocode` named after its Glottolog name, so that a study names
the languages of its sample, `Glottocode.english`, rather than their codes.
-/

namespace Glottocode

{body}

end Glottocode
"""


def process(check: bool) -> bool:
    """Generate (or, with `check`, verify) the module of the language table."""
    text = as_module_if_possible(emit_languages())
    rel = MODULE.relative_to(ROOT)
    in_sync = MODULE.exists() and MODULE.read_text(encoding="utf-8") == text
    if check:
        if in_sync:
            sys.stdout.write(f"[check] {rel} in sync\n")
        else:
            sys.stderr.write(f"[check] DRIFT: {rel} does not match "
                             f"{LANGUAGES.relative_to(ROOT)}; run scripts/gen_languages.py\n")
        return in_sync
    if not in_sync:
        MODULE.write_text(text, encoding="utf-8")
    sys.stdout.write(f"[gen] {rel} {'unchanged' if in_sync else 'written'}\n")
    return True


def used_codes() -> set[str]:
    """The Glottocodes the data files name: the examples' `language`, the samples'
    `Glottocode` and the wordlists' `Language_ID`."""
    codes = {META_LANGUAGE}
    for path in sorted((DATA / "Examples").glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        rows = data["examples"] if isinstance(data, dict) else data
        codes |= {r["language"] for r in rows if r.get("language")}
    for path in sorted((DATA / "StructureDataset").glob("*.json")):
        table = json.loads(path.read_text(encoding="utf-8")).get("LanguageTable") or []
        codes |= {r["Glottocode"] for r in table if r.get("Glottocode")}
    for path in sorted((DATA / "Wordlist").glob("*.json")):
        table = json.loads(path.read_text(encoding="utf-8")).get("LexemeTable") or []
        codes |= {r["Language_ID"] for r in table if r.get("Language_ID")}
    return codes


def sync(glottolog_csv):
    if glottolog_csv is None:
        with urllib.request.urlopen(GLOTTOLOG) as resp:
            text = resp.read().decode("utf-8")
    else:
        text = Path(glottolog_csv).read_text(encoding="utf-8")
    glottolog = {r["ID"]: r for r in csv.DictReader(text.splitlines())}
    codes = sorted(used_codes() | known_languages())
    unknown = [c for c in codes if c not in glottolog]
    if unknown:
        sys.stderr.write(f"not Glottocodes: {', '.join(unknown)}\n")
        sys.exit(1)
    with open(LANGUAGES, "w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=LANGUAGE_COLUMNS, lineterminator="\n")
        w.writeheader()
        for c in codes:
            w.writerow({k: glottolog[c].get(k, "") for k in LANGUAGE_COLUMNS})
    sys.stdout.write(f"{LANGUAGES.relative_to(ROOT)}: {len(codes)} languages\n")


def main():
    args = sys.argv[1:]
    if args and args[0] == "--sync" and len(args) <= 2:
        sync(args[1] if len(args) > 1 else None)
        args = []
    if args not in ([], ["--check"]):
        sys.stderr.write(__doc__)
        sys.exit(1)
    if not process(bool(args)):
        sys.exit(1)


if __name__ == "__main__":
    main()
