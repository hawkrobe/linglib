module

public import Linglib.Data.PHOIBLE.Inventories.Indonesian
public import Linglib.Phonology.Segmental.PHOIBLE
public import Linglib.Phonology.NasalSubstitution

/-!
# Indonesian phonology

This file defines the segments of Standard Indonesian, named by their spelling, with `e` the
schwa and `é` the vowel /e/, and the alternation of the nasal that ends the prefixes *meN-* and
*peN-*.

The nasal is a velar /ŋ/. It [takes the place of a following obstruent](##assimilate), as in
*membeli* from *beli*, and it is lost before a nasal, a liquid or a glide, as in *melihat* from
*lihat*. A root-initial *p*, *t*, *k* or *s* [fuses with it into one nasal](##fuse), as in
*memakai* from *pakai*, which is called nasal substitution. A base that keeps such an initial, as
borrowings may, has [the nasal before it](##junctureRetained), as in *mentraktir* from *traktir*.
Following Pater, assimilation applies throughout the word and fusion only at the left edge of
the root.

The prefixes *ber-*, *per-* and *ter-* [lose their *r*](##prefixR) before a base in *r*, as in
*berenang* from *renang*, and before one such as *serta* or *kerja*, as in *beserta*.

## Implementation notes

That *c* does not fuse and that *s* fuses into the palatal *ny* are the two exceptions that
McDonnell and colleagues list for the standard language. The *menge-* of one-syllable bases is
not defined, nor is the *l* of *belajar* from *ajar*. [Every phoneme but the palatal
glide](##subset_ind) is a segment of PHOIBLE's Standard Indonesian inventory.

## References

* [sneddon-1996]
* [mcdonnell-wu-mckinnon-adelaar-2024]
* [donohue-2024]
* [pater-2001]
* [moran-mccloy-2019]
-/

@[expose] public section

open Phonology Data.PHOIBLE

namespace Indonesian.Phonology

/-! ### Segments -/

/-- The voiceless bilabial stop `p`. -/
def p : Segment := .ofChart .«p»

/-- The voiced bilabial stop `b`. -/
def b : Segment := .ofChart .«b»

/-- The voiceless alveolar stop `t`. -/
def t : Segment := .ofChart .«t»

/-- The voiced alveolar stop `d`. -/
def d : Segment := .ofChart .«d»

/-- The voiceless postalveolar affricate `c`, /tʃ/. -/
def c : Segment := .ofChart .«t̠ʃ»

/-- The voiced postalveolar affricate `j`, /dʒ/. -/
def j : Segment := .ofChart .«d̠ʒ»

/-- The voiceless velar stop `k`. -/
def k : Segment := .ofChart .«k»

/-- The voiced velar stop `g`. -/
def g : Segment := .ofChart .«ɡ»

/-- The voiceless labiodental fricative `f`, in loans. -/
def f : Segment := .ofChart .«f»

/-- The voiceless alveolar fricative `s`. -/
def s : Segment := .ofChart .«s»

/-- The voiced alveolar fricative `z`, in loans. -/
def z : Segment := .ofChart .«z»

/-- The voiceless postalveolar fricative `sy`, /ʃ/, in loans. -/
def sy : Segment := .ofChart .«ʃ»

/-- The voiceless velar fricative `kh`, /x/, in loans. -/
def kh : Segment := .ofChart .«x»

/-- The glottal fricative `h`. -/
def h : Segment := .ofChart .«h»

/-- The bilabial nasal `m`. -/
def m : Segment := .ofChart .«m»

/-- The alveolar nasal `n`. -/
def n : Segment := .ofChart .«n»

/-- The palatal nasal `ny`, /ɲ/. -/
def ny : Segment := .ofChart .«ɲ»

/-- The velar nasal `ng`, /ŋ/. -/
def ng : Segment := .ofChart .«ŋ»

/-- The lateral `l`. -/
def l : Segment := .ofChart .«l»

/-- The trill `r`. -/
def r : Segment := .ofChart .«r»

/-- The labial-velar glide `w`. -/
def w : Segment := .ofChart .«w»

/-- The palatal glide `y`, /j/. -/
def y : Segment := .ofChart .«j»

/-- The high front vowel `i`. -/
def i : Segment := .ofChart .«i»

/-- The high back vowel `u`. -/
def u : Segment := .ofChart .«u»

/-- The mid front vowel `é`, /e/, spelled *e*. -/
def é : Segment := .ofChart .«e»

/-- The schwa `e`, /ə/. -/
def e : Segment := .ofChart .«ə»

/-- The mid back vowel `o`. -/
def o : Segment := .ofChart .«o»

/-- The low vowel `a`. -/
def a : Segment := .ofChart .«a»

/-- The consonants, pairwise distinct. -/
def consonants : Finset Segment :=
  ⟨↑[p, b, t, d, c, j, k, g, f, s, z, sy, kh, h, m, n, ny, ng, l, r, w, y], by decide⟩

/-- The vowels, pairwise distinct. -/
def vowels : Finset Segment := ⟨↑[i, u, é, e, o, a], by decide⟩

/-- Every phoneme but the palatal glide is a segment of PHOIBLE's Standard Indonesian
inventory. -/
theorem subset_ind : (consonants ∪ vowels).erase y ⊆ Inventories.Indonesian.ind.segments :=
  Inventory.subset_segments_iff.2 (by decide)

/-! ### Spelling -/

/-- `ofGlyph? g` is the phoneme that the symbol `g` writes: the segment of a glyph of PHOIBLE's
Standard Indonesian inventory, or the palatal glide for `j`, which the inventory lacks. -/
def ofGlyph? (g : String) : Option Segment :=
  if g = "j" then some y else Inventories.Indonesian.ind.segment? g

/-! ### Natural classes -/

/-- The segments that a preceding nasal assimilates to, which are the obstruents. The glottal
`h` is not consonantal. -/
def trigger : Segment := [+consonantal, −sonorant]

/-- The sonorant consonants, [+sonorant, −syllabic], which are the nasals, liquids and
glides. -/
def sonorantConsonant : Segment := [+sonorant, −syllabic]

/-! ### Nasal assimilation -/

/-- `assimilate w` is the word `w` with each nasal assimilated to a following obstruent. -/
def assimilate : List Segment → List Segment := NasalSubstitution.assimilate consonants trigger ng

/-- Each obstruent has exactly one nasal at its place, so the prefix nasal assimilates to every
obstruent. -/
theorem card_homorganicNasals : ∀ x ∈ consonants, trigger ≤ x →
    (NasalSubstitution.homorganicNasals consonants x).card = 1 := by
  decide

/-! ### Nasal substitution -/

/-- The root-initial consonants that fuse with the prefix nasal. -/
def substituting : Finset Segment := {p, t, k, s}

/-- What the prefix nasal and a root-initial `x` fuse into, which is the assimilated nasal,
except that with `s` it is the palatal `ny`. -/
def fuse (x : Segment) : Segment :=
  if x = s then ny else NasalSubstitution.substitute consonants trigger ng x

/-- What the prefix nasal and a base-initial `x` that is kept surface as: the nasal is lost
before a sonorant consonant and otherwise assimilates. -/
def junctureRetained (x : Segment) : List Segment :=
  if sonorantConsonant ≤ x then [x] else assimilate [ng, x]

/-- What the prefix nasal and the base-initial segment `x` surface as. A substituting consonant
fuses with the nasal, and any other is kept. -/
def juncture (x : Segment) : List Segment :=
  if x ∈ substituting then [fuse x] else junctureRetained x

/-- `prefixN J pre base` attaches to `base` the prefix that consists of `pre` and the nasal,
which surfaces with the base-initial segment as `J` gives. -/
def prefixN (J : Segment → List Segment) (pre : List Segment) : List Segment → List Segment
  | [] => pre ++ [ng]
  | x :: rest => pre ++ J x ++ rest

@[simp] theorem prefixN_nil (J : Segment → List Segment) (pre : List Segment) :
    prefixN J pre [] = pre ++ [ng] :=
  rfl

@[simp] theorem prefixN_cons (J : Segment → List Segment) (pre : List Segment) (x : Segment)
    (rest : List Segment) : prefixN J pre (x :: rest) = pre ++ J x ++ rest :=
  rfl

/-- The verbal prefix *meN-*. -/
def meN : List Segment → List Segment := prefixN juncture [m, e]

/-- The nominal prefix *peN-*. -/
def peN : List Segment → List Segment := prefixN juncture [p, e]

/-! ### The prefixes in *r* -/

/-- A base begins with a consonant, the schwa, *r* and a consonant, as *serta* and *kerja* do. -/
def BeginsCerC (base : List Segment) : Prop :=
  (∃ x ∈ base[0]?, x ∈ consonants) ∧ base[1]? = some e ∧ base[2]? = some r ∧
    ∃ x ∈ base[3]?, x ∈ consonants

instance : DecidablePred BeginsCerC := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `prefixR pre base` attaches to `base` the prefix that consists of `pre` and *r*, whose *r*
is lost before a base in *r* and before one that begins with a consonant, the schwa, *r* and a
consonant. -/
def prefixR (pre base : List Segment) : List Segment :=
  if base.head? = some r ∨ BeginsCerC base then pre ++ base else pre ++ r :: base

/-- The prefix *ber-*. -/
def ber : List Segment → List Segment := prefixR [b, e]

/-- The prefix *per-*. -/
def per : List Segment → List Segment := prefixR [p, e]

/-- The prefix *ter-*. -/
def ter : List Segment → List Segment := prefixR [t, e]

end Indonesian.Phonology
