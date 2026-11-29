#!/usr/bin/env python3
"""Check the register of docstrings against that of a mathlib docstring and a textbook.

Each rule is a pattern that marks prose as something other than a plain statement about the
object: talk about the file or the source, a declaration name or a path in running prose, the
vocabulary and constructions of generated text, narration, a heading that reports or asserts, a
definition's docstring that is not a sentence. `--rates` prints how often each rule fires per
thousand sentences, to compare a set of files with mathlib; a rule that fires as often there is
not a departure from its register.

usage: check_text_style.py [--rates] [--rule NAME] FILE.lean ...
"""
import argparse
import re
import sys
from pathlib import Path

DOC = re.compile(r"/-([-!])\s?((?:(?!-/)[\s\S])*?)-/[ \t]*\n((?:@\[[^\n]*\n|[ \t]*\n)*)([^\n]*)")
DEFINING = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|scoped|"
                      r"local|partial|unsafe)\s+)*(def|abbrev|structure|class|inductive)\b")
CODE = re.compile(r"```[\s\S]*?```|`[^`\n]*`|\$[^$\n]*\$")
WORD = (r"delv\w+|underscor\w+|intricate|tapestry|testament|landscape|pivotal|showcas\w+|foster\w*|"
        r"leverag\w+|realm|seamless\w*|crucial\w*|notabl[ey]|importantly|interestingly|strikingly|"
        r"remarkabl[ey]|elegant\w*|powerful|key insight|"
        r"deep(?:er|ly)? (?:claim|insight|result|fact)|"
        r"comprehensive|a wide range of|in order to|serves? as|plays? a (?:key |central )?role|"
        r"it is worth noting|it should be (?:noted|emphasized)|sheds? light|paves? the way|"
        r"at its core|boils? down|the heart of|in essence")

RULES = {
    "file-speak": re.compile(r"\b[Tt]his (?:file|module|section)\b|\b[Ii]n this file\b"),
    "source-speak": re.compile(r"\b[Tt]he (?:paper|authors?|appendix)\b(?! of)"),
    "path": re.compile(r"\b[A-Z][A-Za-z]+(?:/[A-Za-z]+)+(?:\.lean|/)"),
    "vocabulary": re.compile(r"\b(?:" + WORD + r")\b", re.I),
    "em-dash": re.compile(r"—"),
    "not-only-but": re.compile(r"\bnot (?:just|only|merely|simply)\b[^.]{0,80}\bbut\b", re.I),
    "connective": re.compile(r"(?:^|(?<=[.!?] ))(?:Moreover|Furthermore|Additionally|Crucially|"
                             r"Essentially|Ultimately|Overall),? "),
    "narration": re.compile(r"(?:^|(?<=[.!?] ))(?:Now|Suppose|Consider|Imagine|Recall|Take|"
                            r"Let us|Let's|Note that|Notice)\b"),
    "question": re.compile(r"\?(?=\s|$)"),
    "label": re.compile(r"\*\*[A-Z][A-Za-z ]{2,24}:\*\*|\*\*[A-Z][A-Za-z ]{2,24}\*\*:|"
                        r"(?:^|\n)(?:Mechanism|Intuition|Idea|Note|Key point|Summary):"),
}
# Rules on a module docstring's prose paragraphs, a heading, and a definition's docstring.
NAME_IN_PARENS = re.compile(r"\((?:see )?`[A-Za-z_][\w.']*`(?:(?:,| and| or) `[A-Za-z_][\w.']*`)*"
                            r"(?: (?:for|and its|in|of)\b[^()]{0,80})?\)")
HEADING = re.compile(r"^(?:When|How|Why|What|Where)\b|\b(?:derived|revisited|explained|unpacked|"
                     r"demystified|in a nutshell)$|\b(?:is|are|was|means)\b")
LONG = 50
# Paragraphs that are not prose: a heading, a list, examples drawn from the data.
SKIP = ("#", "*", "-", "Examples [", "Inferences [")


def sentences(text):
    return [s for s in re.split(r"(?<=[.!?])\s+(?=[A-Z*`\[(])", " ".join(text.split())) if s]


def findings(path):
    """Each `(line, rule, excerpt)` of a file, and its number of sentences."""
    text = Path(path).read_text(encoding="utf-8")
    out, count = [], 0
    for m in DOC.finditer(text):
        module, body, head = m.group(1) == "!", m.group(2), m.group(4)
        line = text.count("\n", 0, m.start()) + 1
        for raw in body.split("\n"):
            if module and raw.startswith("#"):
                title = CODE.sub("X", raw.lstrip("# ").rstrip(" -/"))
                if HEADING.search(title) and title not in ("References", "TODO"):
                    out.append((line, "heading", raw.strip()))
        closing = re.search(r"^## (?:References|TODO|Main (?:definitions|results|statements)|"
                            r"Implementation notes|Notation|Tags)\b", body, re.M)
        prose = "\n".join(p for p in re.split(r"\n\s*\n", body[:closing.start()] if closing
                                              else body)
                          if not p.lstrip().startswith(SKIP))
        if module and NAME_IN_PARENS.search(prose):
            out += [(line, "name-in-parens", x.group(0)) for x in NAME_IN_PARENS.finditer(prose)]
        plain = CODE.sub("X", body)
        for rule, pattern in RULES.items():
            # A path is written as code, so it is sought in the text as written.
            source = (body if rule == "path" else " ".join(plain.split())
                      if rule in ("connective", "narration") else plain)
            out += [(line, rule, " ".join(source[max(0, x.start() - 30):x.end() + 30].split()))
                    for x in pattern.finditer(source)]
        for s in sentences(CODE.sub("X", prose if module else body)):
            count += 1
            if len(s.split()) > LONG:
                out.append((line, "long-sentence", f"{len(s.split())} words: {s[:70]}..."))
        if not module and DEFINING.match(head.strip()):
            first = " ".join(body.split())
            if first and (not first.rstrip(" )`*").endswith((".", ":")) or first[0].islower()):
                out.append((line, "definition-not-a-sentence", first[:80]))
    return out, count


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--rates", action="store_true", help="per rule, findings per 1000 sentences")
    ap.add_argument("--rule", help="only this rule")
    ap.add_argument("files", nargs="+")
    args = ap.parse_args()
    total, n, by_rule = 0, 0, {}
    for path in args.files:
        found, count = findings(path)
        n += count
        for line, rule, excerpt in found:
            if args.rule and rule != args.rule:
                continue
            by_rule[rule] = by_rule.get(rule, 0) + 1
            total += 1
            if not args.rates:
                print(f"{path}:{line}: {rule}: {excerpt}")
    if args.rates:
        for rule, k in sorted(by_rule.items(), key=lambda kv: -kv[1]):
            print(f"{rule:28s} {k:5d}  {1000 * k / max(n, 1):7.1f} per 1000 sentences")
    print(f"{len(args.files)} files, {n} sentences, {total} findings", file=sys.stderr)


if __name__ == "__main__":
    main()
