module

public import Linglib.Phonology.Hiatus
public import Linglib.Morphology.Morph.Basic

/-!
# Prominent positions at a juncture of two morphs

Where two vowels meet at the boundary of two morphs, eliding either removes the hiatus, and which
one goes depends on the positions the two vowels occupy. Casali identifies the positions whose
segments resist deletion as the beginning of a word, a lexical word or root, the beginning of a
morph, and a morph of one segment. A `Phonology.Hiatus.Context`, a juncture whose two sides are
adjacent morphs of known kinds, fixes all four: a morph is lexical when it is a root, and begins a
word unless it is joined as an affix or clitic to the morph before it. So the
[first](##protects_v1Idx) and [second vowel](##protects_v2Idx) lie in positions read off the kinds
of the morphs and the length of each.

## References

* [casali-1997]
* [haspelmath-2020]
-/

@[expose] public section

namespace Phonology.Hiatus

open Morphology

/-- A prominent position, whose segments a faithfulness constraint can protect from deletion. -/
inductive Prominence where
  /-- The beginning of a word. -/
  | wordInitial
  /-- A lexical word or a root. -/
  | lexical
  /-- The beginning of a morph. -/
  | morphemeInitial
  /-- A morph of one segment. -/
  | soleSegment
  deriving DecidableEq, Fintype, Repr

theorem Prominence.forall {P : Prominence → Prop} :
    (∀ p, P p) ↔ P .wordInitial ∧ P .lexical ∧ P .morphemeInitial ∧ P .soleSegment :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, by rintro ⟨h₁, h₂, h₃, h₄⟩ (_ | _ | _ | _) <;> assumption⟩

/-- A context is a juncture whose two forms are those of two adjacent morphs, together with the
kinds of the two morphs and of the morph before them, if there is one. -/
structure Context extends Juncture where
  /-- The kind of the morph before the first, if there is one. -/
  beforeKind : Option Morph.Kind
  /-- The kind of the first morph. -/
  leftKind : Morph.Kind
  /-- The kind of the second morph. -/
  rightKind : Morph.Kind

namespace Context

variable (c : Context)

/-- `c.Protects p k` holds when position `k` of the unrepaired concatenation lies in the prominent
position `p`. The first position and the position of the second vowel each begin a morph, and
begin a word unless that morph is joined as an affix or clitic to the morph before it. A position
is lexical when its morph is a root, and is a sole segment when its morph has no other. -/
def Protects : Prominence → ℕ → Prop
  | .wordInitial, k => k = 0 ∧ (∀ b ∈ c.beforeKind, ¬ b.JoinsAt .clitic c.leftKind) ∨
      k = c.v2Idx ∧ ¬ c.leftKind.JoinsAt .clitic c.rightKind
  | .lexical, k => k ≤ c.v1Idx ∧ c.leftKind = .root ∨ c.v2Idx ≤ k ∧ c.rightKind = .root
  | .morphemeInitial, k => k = 0 ∨ k = c.v2Idx
  | .soleSegment, k => k = 0 ∧ c.leftBody = [] ∨ k = c.v2Idx ∧ c.rightBody = []

instance (p : Prominence) : DecidablePred (c.Protects p) := fun _ ↦ by
  cases p <;> unfold Protects <;> infer_instance

variable {c}

local macro "protects_simp" : tactic =>
  `(tactic| simp [Protects, Juncture.v1Idx, Juncture.v2Idx])

/-- The first vowel begins a word when it is the whole of its morph and that morph begins a word,
is lexical when its morph is a root, and begins a morph or makes it up when it is the whole of
it. -/
@[simp] theorem protects_v1Idx {p : Prominence} :
    c.Protects p c.v1Idx ↔ match p with
      | .wordInitial => c.leftBody = [] ∧ ∀ b ∈ c.beforeKind, ¬ b.JoinsAt .clitic c.leftKind
      | .lexical => c.leftKind = .root
      | .morphemeInitial | .soleSegment => c.leftBody = [] := by
  cases p <;> protects_simp

/-- The second vowel always begins a morph, begins a word when its morph is not joined to the
first, is lexical when its morph is a root, and makes up its morph when that has no other
segment. -/
@[simp] theorem protects_v2Idx {p : Prominence} :
    c.Protects p c.v2Idx ↔ match p with
      | .wordInitial => ¬ c.leftKind.JoinsAt .clitic c.rightKind
      | .lexical => c.rightKind = .root
      | .morphemeInitial => True
      | .soleSegment => c.rightBody = [] := by
  cases p <;> protects_simp

end Context

end Phonology.Hiatus
