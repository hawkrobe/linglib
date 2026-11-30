"""Writing a generated data module, for the per-paper generators of `Linglib/Data/`.

A paper's data is its JSON file. The Lean module beside it is compiled from the JSON and is kept
only while some module of `Linglib/` or `Studies/` imports it: a module nothing imports would be
built on every run and read by nothing. `settle` is the last step of each generator.

- A paper named on the command line gets its module, imported or not, so that its study can be
  written against it.
- `--all` writes the module of every imported paper and removes the module of every other.
- `--check` requires the module of an imported paper to match its JSON and the module of any
  other paper to be absent. The JSON of every paper is validated either way, since the generator
  renders the module before calling `settle`.
"""

import sys
from functools import cache
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_orphan_imports import IMPORT_RE  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


@cache
def imported_modules() -> frozenset[str]:
    """The modules some file of `Linglib/` or `Studies/` imports. `Linglib.lean`, which imports
    the whole library, is not read."""
    mods = set()
    for path in (p for d in ("Linglib", "Studies") for p in (ROOT / d).rglob("*.lean")):
        for line in path.read_text(encoding="utf-8").splitlines():
            m = IMPORT_RE.match(line)
            if m:
                mods.add(m.group(1))
    return frozenset(mods)


def module_name(target: Path) -> str:
    return ".".join(target.relative_to(ROOT).with_suffix("").parts)


def settle(target: Path, text: str, check: bool, named: bool, regen: str) -> bool:
    """Bring the module at `target` into line with its rendered `text`, or with `check` report
    whether it is. `named` says the paper was named on the command line, and `regen` is the
    command that regenerates it. Returns False on drift in check mode."""
    rel = target.relative_to(ROOT)
    wanted = module_name(target) in imported_modules()
    if not wanted and not (named and not check):
        if not target.exists():
            return True
        if check:
            sys.stderr.write(f"[check] UNREAD: {rel} is imported by nothing; run {regen} --all "
                             f"to remove it (its JSON stays)\n")
            return False
        target.unlink()
        sys.stdout.write(f"[gen] {rel} removed: nothing imports it\n")
        return True
    in_sync = target.exists() and target.read_text(encoding="utf-8") == text
    if check:
        if in_sync:
            sys.stdout.write(f"[check] {rel} in sync\n")
        else:
            sys.stderr.write(f"[check] DRIFT: {rel}; run {regen} {target.stem}\n")
        return in_sync
    if not in_sync:
        target.write_text(text, encoding="utf-8")
    sys.stdout.write(f"[gen] {rel} {'unchanged' if in_sync else 'written'}\n")
    return True
