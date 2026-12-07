/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Schema

/-!
# The gloss line as structured data

The Leipzig Glossing Rules segment a word and its gloss at the same affix and clitic boundaries
(Rule 2), separate the several metalanguage elements that render one object-language element
(Rule 4), and write grammatical category labels in capitals (Rule 3). The generator pairs each
word's morphemes with their glosses in a `GlossedWord` of `Data/Examples/Schema.lean`, and this
file reads that structure: the elements of a morpheme's gloss, each a category label or a
lexical gloss by its capitalization, and the word's form as a lexicon keys it.

## Main definitions

* `Gloss.toLower`: `Char.toLower` extended over the Latin, Greek and Cyrillic capitals of the
  data.
* `Gloss.split`: a list of characters split at separators.
* `Gloss.tokens`: the words of a text, decapitalized.
* `Gloss.occurrencesIdx`, `Gloss.occurrences`: what the forms of a lexicon that occur in a
  stream of words are forms of, with and without the positions.
* `Gloss.elements`, `Gloss.IsLabel`: the elements of a morpheme's gloss, an element being a
  category label when written without lower-case letters.
* `GlossedWord.IsValid`, `GlossedWord.morphs`, `GlossedWord.glosses`, `GlossedWord.form`,
  `GlossedWord.wordform`: the word has its morphemes, their forms and glosses, and the word
  without separators, as printed and decapitalized.
* `GlossedWord.labels`, `GlossedWord.lexicalGloss?`, `GlossedWord.lexicalMorph?`: the word's
  category labels, and its first lexical gloss with the morpheme it glosses.
* `Datum.glossedWord?`, `Datum.glossStream`, `Datum.morphStream`: the glossed word of a row
  printed as a given form, and the row's words and its morphemes as streams.

## Implementation notes

* Everything is defined on `List Char`: the kernel reduces list operations where the positional
  `String` primitives get stuck, and the readers built here are consumed by `decide`.
* A word that is not valid, its surface and gloss segmented differently, has no morphemes but
  keeps its category labels and its lexical gloss, read off its gloss;
  `GlossedWord.lexicalMorph?` needs the morphemes.
* Capitalization is the only test of a label. The lower-case person and number abbreviations
  that Rule 5A allows, as `3ns`, are therefore read as lexical glosses, and a lexical gloss
  written in capitals, as the pronoun `I`, as a label.
* `Gloss.toLower` does not cover Latin Extended-B, whose capitals, as Ɔ and Ɛ, stay as
  printed.
* The underscore of Rule 4A joins the words of one lexical gloss, as `come_out`, and is not an
  element boundary.

## References

* [comrie-haspelmath-bickel-2008]
-/

@[expose] public section

namespace Gloss

/-- `Char.toLower` extended by the Unicode case pairings of the Latin-1 Supplement, Latin
Extended-A, Latin Extended Additional, Greek and the basic Cyrillic block, with dotted İ lowered
to `i`; `Char.toLower` itself only lowers ASCII. A capital of Latin Extended-A precedes its
lower-case letter, at an even code point except from Ĺ to Ň and from Ź to Ž. -/
def toLower (c : Char) : Char :=
  let n := c.toNat
  if n = 0x130 then 'i'
  else if n = 0x178 then 'ÿ'
  else if n = 0x1E9E then 'ß'
  else if 0xC0 ≤ n ∧ n ≤ 0xDE ∧ n ≠ 0xD7 then Char.ofNat (n + 0x20)
  else if (0x100 ≤ n ∧ n ≤ 0x137 ∨ 0x14A ≤ n ∧ n ≤ 0x177) ∧ n % 2 = 0 then Char.ofNat (n + 1)
  else if (0x139 ≤ n ∧ n ≤ 0x148 ∨ 0x179 ≤ n ∧ n ≤ 0x17E) ∧ n % 2 = 1 then Char.ofNat (n + 1)
  else if n = 0x386 then 'ά'
  else if 0x388 ≤ n ∧ n ≤ 0x38A then Char.ofNat (n + 0x25)
  else if n = 0x38C then 'ό'
  else if n = 0x38E ∨ n = 0x38F then Char.ofNat (n + 0x3F)
  else if 0x391 ≤ n ∧ n ≤ 0x3AB ∧ n ≠ 0x3A2 then Char.ofNat (n + 0x20)
  else if 0x400 ≤ n ∧ n ≤ 0x40F then Char.ofNat (n + 0x50)
  else if 0x410 ≤ n ∧ n ≤ 0x42F then Char.ofNat (n + 0x20)
  else if (0x1E00 ≤ n ∧ n ≤ 0x1E95 ∨ 0x1EA0 ≤ n ∧ n ≤ 0x1EFF) ∧ n % 2 = 0 then
    Char.ofNat (n + 1)
  else c.toLower

example : toLower 'Á' = 'á' := by decide
example : toLower 'Ő' = 'ő' := by decide
example : toLower 'L' = 'l' := by decide
example : toLower 'é' = 'é' := by decide
example : toLower 'Ł' = 'ł' := by decide
example : toLower 'ł' = 'ł' := by decide
example : toLower 'Ž' = 'ž' := by decide
example : toLower 'Δ' = 'δ' := by decide
example : toLower 'Д' = 'д' := by decide
example : toLower 'Ẽ' = 'ẽ' := by decide

/-- Splits a list of characters at the given separators. Core has `List.splitOnP`, but its body
is not exposed to modules and so does not reduce under `decide`; the recursion is restated here
structurally. -/
def split (seps : List Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := split seps cs
    if c ∈ seps then [] :: rest
    else
      match rest with
      | r :: rs => (c :: r) :: rs
      | [] => [[c]]

example : split ['-', '='] "lát-t=a".toList = ["lát".toList, "t".toList, "a".toList] := by
  decide

/-- The punctuation written around words and morphs: the brackets of optional material, sentence
marks and dashes. -/
def punct : List Char :=
  ['(', ')', '[', ']', ',', '.', '!', '?', '¿', '¡', ';', ':', '"', '…', '–', '—']

/-- A surface morph with its annotation punctuation dropped: the brackets of optional material
may sit inside a token, as in *(þangað) til*. -/
def trim (m : List Char) : List Char := m.filter (· ∉ punct)

example : trim "(az".toList = "az".toList := by decide
example : trim "miatt,".toList = "miatt".toList := by decide
example : trim "(þangað) til".toList = "þangað til".toList := by decide

/-- The words of a text, decapitalized: its maximal runs of characters other than white space
and punctuation, so an apostrophe or a hyphen stays inside a word. A sentence a source prints
without a gloss line and a form a language file declares, possibly of several words, are both
read this way, so that one occurs in the other as a list of words. -/
def tokens (s : String) : List (List Char) :=
  ((split (' ' :: '\t' :: '\n' :: punct) s.toList).filter (!·.isEmpty)).map (·.map toLower)

example : tokens "He will tell." = ["he".toList, "will".toList, "tell".toList] := by decide
example : tokens "¿Dónde? (aquí)" = ["dónde".toList, "aquí".toList] := by decide
example : tokens "don't re-do" = ["don't".toList, "re-do".toList] := by decide

/-- The occurrences of a lexicon in a stream of words. The lexicon lists forms, each with what it
is a form of: an entry of a language file, or an entry with the cell of its paradigm that the
form fills. Each is returned with the position, once for every position at which the words of
its form begin, in
the order of the stream and, at one position, of the lexicon, so a form that fills two cells
occurs twice where it is printed once. A form with no word occurs nowhere. -/
def occurrencesIdx {α : Type*} (lex : List (String × α)) :
    List (List Char) → (i : ℕ := 0) → List (α × ℕ)
  | [], _ => []
  | ts@(_ :: rest), i =>
    ((lex.filter fun p ↦ tokens p.1 ≠ [] ∧ (tokens p.1).isPrefixOf ts).map (·.2, i)) ++
      occurrencesIdx lex rest (i + 1)

/-- The occurrences of a lexicon in a stream of words, without their positions. -/
def occurrences {α : Type*} (lex : List (String × α)) (ts : List (List Char)) : List α :=
  (occurrencesIdx lex ts).map (·.1)

example : occurrencesIdx [("too", 1), ("late", 2)] (tokens "Too late, too.") =
    [(1, 0), (2, 1), (1, 2)] := by decide

example : occurrences [("fyrr en", 1), ("til", 2)] (tokens "svaf fyrr en fimm, til") = [1, 2] := by
  decide
example : occurrences [("til", 2)] (tokens "svaf fyrr en fimm") = [] := by decide
example : occurrences [("too", ())] (tokens "Too late, too.") = [(), ()] := by decide
example : occurrences [("sheep", 1), ("sheep", 2)] (tokens "a sheep") = [1, 2] := by decide

/-- A gloss is a category label, as the Leipzig rules write `PST` or `3SG`, when it has no
lower-case letter; otherwise it is a lexical gloss. -/
def IsLabel (g : List Char) : Prop := ∀ c ∈ g, ¬ c.isLower

instance (g : List Char) : Decidable (IsLabel g) := List.decidableBAll _ g

example : IsLabel "3SG".toList := by decide
example : ¬ IsLabel "see".toList := by decide

/-- The characters that separate or enclose the elements of a morpheme's gloss: the period of
Rule 4, the semicolon, colon, backslash and `>` of Rules 4B to 4E, the square brackets of a
non-overt element (Rule 6) and the round brackets of an inherent category (Rule 7). -/
def delimiters : List Char := ['.', ';', ':', '\\', '>', '[', ']', '(', ')']

/-- The elements of a morpheme's gloss: an object-language element rendered by several
metalanguage elements, words or category labels, has them separated by periods (Rule 4), as
`come.out` or `left.SG.MASC`, or by the marks of the optional rules, as `father\PL`, `2DU>3SG`,
`boy[NOM.SG]` and `tree(G4)`. -/
def elements (g : List Char) : List (List Char) :=
  (split delimiters g).filter (!·.isEmpty)

example : elements "left.SG.MASC".toList = ["left".toList, "SG".toList, "MASC".toList] := by
  decide
example : elements "boy[NOM.SG]".toList = ["boy".toList, "NOM".toList, "SG".toList] := by decide
example : elements "3PL(ERG)".toList = ["3PL".toList, "ERG".toList] := by decide
example : elements "come_out".toList = ["come_out".toList] := by decide

end Gloss

namespace GlossedWord

variable (w : GlossedWord)

/-- The word and its gloss are segmented alike (Rule 2), so the word has its morphemes: `pyigt`'s
`GlossedWord.is_valid`. A word the source segments without glossing it has its morphemes too,
with empty glosses. -/
def IsValid : Prop := w.glossedMorphemes ≠ []

instance : Decidable w.IsValid := inferInstanceAs (Decidable (_ ≠ _))

/-- The forms of the word's morphemes. -/
def morphs : List (List Char) := w.glossedMorphemes.map (·.morpheme)

/-- The glosses of the word's morphemes; of a word that is not valid, its gloss split at the
morpheme separators. -/
def glosses : List (List Char) :=
  if w.IsValid then w.glossedMorphemes.map (·.gloss)
  else Gloss.split ['-', '=', '~'] w.gloss

/-- The word without morpheme separators and the punctuation around it, `pyigt`'s
`GlossedWord.form`. -/
def form : List Char :=
  if w.IsValid then w.morphs.flatten else Gloss.trim (w.word.filter (· ∉ ['-', '=', '~']))

/-- The word's form, decapitalized: the form that a lexicon keys. -/
def wordform : List Char := w.form.map Gloss.toLower

/-- The category labels among the elements of the word's glosses. -/
def labels : List (List Char) :=
  (w.glosses.flatMap Gloss.elements).filter fun l ↦ decide (Gloss.IsLabel l)

/-- The word's first lexical gloss, where it has one. -/
def lexicalGloss? : Option (List Char) :=
  w.glosses.find? fun g ↦ !decide (Gloss.IsLabel g)

/-- The morpheme of the word's first lexical gloss, decapitalized: the form that a lexicon of
roots keys. -/
def lexicalMorph? : Option (List Char) :=
  (w.glossedMorphemes.find? fun m ↦ !decide (Gloss.IsLabel m.gloss)).map
    (·.morpheme.map Gloss.toLower)

end GlossedWord

/-- The glossed word of the row printed as `w`, the first if there are several. -/
def Datum.glossedWord? (e : Datum) (w : String) : Option GlossedWord :=
  ((e.glossedTokens.map (·.1)).zip e.glossedWords).lookup w

/-- The row's morphemes as a stream, decapitalized, a word that is not valid counting as one
morpheme: the stream in which an affix or a clitic of a language file occurs. -/
def Datum.morphStream (e : Datum) : List (List Char) :=
  e.glossedWords.flatMap fun w ↦
    if w.IsValid then w.morphs.map (·.map Gloss.toLower) else [w.wordform]

/-- The row's gloss-line stream: each glossed word's form, split at its internal spaces, the
stream that declared forms are matched against. -/
def Datum.glossStream (e : Datum) : List (List Char) :=
  e.glossedWords.flatMap fun w ↦ (Gloss.split [' '] w.wordform).filter (!·.isEmpty)
