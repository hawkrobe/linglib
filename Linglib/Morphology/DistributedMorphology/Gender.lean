module

public import Linglib.Morphology.DistributedMorphology.Locality
public import Linglib.Syntax.Minimalist.Feature.Interpretability

/-!
# Gender on the nominal categorizer

In Distributed Morphology the gender of a noun is a feature of its nominal categorizer n. A
gender feature is a binary dimension with a sign, such as [+FEM]. It is interpretable on the n of
a noun with natural gender and uninterpretable on the n of a noun with arbitrary gender. An n
bears at most one gender feature, and a plain n bears none.

Agreement in gender is Agree by a probe relativized to the heads that bear a gender, copying the
gender of the goal it finds. Over goals listed from the nearest, the agreeing gender is the gender
of the first goal that bears one. It is `none` when no goal does, Agree having failed.

A probe above a word reaches the last cycle of the word alone, each cyclic head having sent the
cycles below it to spell-out. Such a probe agrees in the gender of the highest cyclic head,
whatever lies below, which is Kramer's Highest Gender Hypothesis. Confining the probe to the last
cycle is the same as letting every cyclic head satisfy it: a cyclic head with no gender halts the
search without interacting. A probe that searches every head therefore finds what the confined
probe finds, and the two differ exactly when the confined probe fails above a head that bears a
gender.

## Main definitions

* `DistributedMorphology.GenderValue`, `DistributedMorphology.GenderFeature`: a gender dimension
  with a sign, and a gender value with its interpretability.
* `DistributedMorphology.Categorizer`: a categorizing head with its gender feature, if any.
* `DistributedMorphology.genderProbe`, `DistributedMorphology.agreeingGender`: the probe for
  gender and the gender Agree leaves on it.

## Main results

* `DistributedMorphology.agreeingGender_lastCycle_concat_of_cyclic`: the Highest Gender
  Hypothesis.
* `DistributedMorphology.agreeingGender_lastCycle`: confinement to the last cycle as satisfaction
  by the cyclic heads.
* `DistributedMorphology.agreeingGender_lastCycle_ne_iff`: where a probe confined to the last
  cycle and a probe searching every head differ.

## Implementation notes

* The agreement theorems take the heads and the map giving each its gender as parameters, so that
  a study whose words contain heads other than categorizers, such as an adjoined diminutive,
  supplies both.
* A failed probe is realized by the Vocabulary Item that mentions no gender. Which gender that is
  belongs to the vocabulary of a language and is left to studies.

## References

* [kramer-2015]
* [preminger-2014]
* [deal-2025a]
-/

@[expose] public section

namespace DistributedMorphology

open Minimalist

/-! ### Gender features -/

/-- A binary gender dimension. -/
inductive GenderDimension where
  /-- [±FEM], as in Amharic, Spanish and Maa. -/
  | fem
  /-- [±ANIM], as in Lealao Chinantec and Algonquian. -/
  | anim
  deriving DecidableEq, Repr, Fintype

/-- The sign of a binary feature. -/
inductive GenderValue.Pole where
  | pos
  | neg
  deriving DecidableEq, Repr, Fintype

/-- A valued gender feature is a dimension with a sign, as in [+FEM], [−FEM] and [+ANIM]. -/
structure GenderValue where
  /-- The dimension. -/
  dim : GenderDimension
  /-- The sign. -/
  pole : GenderValue.Pole
  deriving DecidableEq, Repr, Fintype

/-- A gender value together with its interpretability. -/
structure GenderFeature where
  /-- Whether the feature is legible at LF. -/
  interp : Interpretability
  /-- The value. -/
  val : GenderValue
  deriving DecidableEq, Repr

/-! ### Categorizing heads -/

/-- A categorizing head with its gender feature, a head of a `ComplexHead`. -/
structure Categorizer where
  /-- The category, n, v or a. -/
  cat : Minimalist.Cat
  /-- The gender feature, if any. -/
  gender : Option GenderFeature := none
  /-- The category is n, v or a. -/
  isCategorizer : cat.IsCategorizer := by decide
  deriving DecidableEq, Repr

namespace Categorizer

/-- The n bearing the gender feature of interpretability `interp` and value `v`. -/
def gendered (interp : Interpretability) (v : GenderValue) : Categorizer where
  cat := .n
  gender := some ⟨interp, v⟩

/-- The n with no gender feature. -/
def n_plain : Categorizer where
  cat := .n

/-- The n bearing interpretable [+FEM], the natural feminine. -/
def n_iFem : Categorizer := gendered .interpretable ⟨.fem, .pos⟩

/-- The n bearing interpretable [−FEM], the natural masculine. -/
def n_iMasc : Categorizer := gendered .interpretable ⟨.fem, .neg⟩

/-- The n bearing uninterpretable [+FEM], the arbitrary feminine. -/
def n_uFem : Categorizer := gendered .uninterpretable ⟨.fem, .pos⟩

/-- The n bearing uninterpretable [−FEM], the arbitrary masculine. -/
def n_uMasc : Categorizer := gendered .uninterpretable ⟨.fem, .neg⟩

end Categorizer

/-! ### Agreement in gender -/

section HighestGender

open Minimalist ComplexHead

variable {R H G : Type*} (gender : H → Option G)

/-- The probe for gender, relativized to the heads that bear one. -/
def genderProbe : Probe H := Probe.relativized fun h ↦ (gender h).isSome

/-- The gender Agree leaves on a gender probe that searches `goals`, nearest first, copying the
gender of the goal it finds. It is `none` when Agree fails. -/
def agreeingGender (goals : List H) : Option G :=
  ((genderProbe gender).agree (fun h _ ↦ gender h) none goals).state

/-- The agreeing gender is the gender of the first goal that bears one. -/
@[simp]
theorem agreeingGender_eq_findSome? (goals : List H) :
    agreeingGender gender goals = goals.findSome? gender := by
  rw [agreeingGender, Probe.agree_state_eq_elim fun _ ↦ .rfl]
  induction goals with
  | nil => rfl
  | cons a l ih => cases hg : gender a <;> simp_all [genderProbe, Probe.search]

variable {gender} {h : H} {hs : List H} {g : G} {cyclic : H → Prop} [DecidablePred cyclic] {r : R}
  {s : ComplexHead R H}

/-- The Highest Gender Hypothesis. A probe above a word whose highest head is cyclic agrees in the
gender of that head, whatever lies below it. -/
theorem agreeingGender_lastCycle_concat_of_cyclic (hc : cyclic h) :
    agreeingGender gender ((⟨r, hs ++ [h]⟩ : ComplexHead R H).lastCycle cyclic) = gender h := by
  simp [hc]

/-- A noncyclic head bearing no gender leaves the agreeing gender of the word it merges with. -/
theorem agreeingGender_lastCycle_concat_of_not_cyclic (hc : ¬ cyclic h) (hh : gender h = none) :
    agreeingGender gender ((⟨r, hs ++ [h]⟩ : ComplexHead R H).lastCycle cyclic) =
      agreeingGender gender ((⟨r, hs⟩ : ComplexHead R H).lastCycle cyclic) := by
  simp [hc, hh]

/-- A gender probe confined to the last cycle agrees as a probe searching every head that the
cyclic heads satisfy as well: a cyclic head bearing no gender halts the search without interacting
with the probe. -/
theorem agreeingGender_lastCycle :
    agreeingGender gender (s.lastCycle cyclic) =
      ((⟨fun h ↦ (gender h).isSome, fun h ↦ (gender h).isSome ∨ cyclic h⟩ : Probe H).agree
        (fun h _ ↦ gender h) none s.heads.reverse).state := by
  rw [agreeingGender, lastCycle_eq_inspected, Probe.agree_inspected_state]
  rfl

/-- A probe confined to the last cycle that finds a gender finds the one a probe searching every
head finds. -/
theorem agreeingGender_reverse_of_lastCycle
    (hg : agreeingGender gender (s.lastCycle cyclic) = some g) :
    agreeingGender gender s.heads.reverse = some g := by
  rw [agreeingGender_eq_findSome?] at hg ⊢
  exact (lastCycle_prefix s cyclic).findSome?_eq_some hg

/-- The probe confined to the last cycle and the probe searching every head differ exactly when
the first fails over a head that bears a gender. -/
theorem agreeingGender_lastCycle_ne_iff :
    agreeingGender gender (s.lastCycle cyclic) ≠ agreeingGender gender s.heads.reverse ↔
      agreeingGender gender (s.lastCycle cyclic) = none ∧
        ∃ a ∈ s.heads, (gender a).isSome := by
  cases hc : agreeingGender gender (s.lastCycle cyclic) with
  | none => simp [eq_comm (a := none), ← Option.isSome_iff_ne_none]
  | some g => simp [(agreeingGender_reverse_of_lastCycle hc).symm]

end HighestGender

end DistributedMorphology
