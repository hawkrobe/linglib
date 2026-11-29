module

public import Mathlib.MeasureTheory.Measure.Count

/-!
# Denotations

The grammar gives each utterance `u` a denotation `⟦u⟧`, the set of states it is true at. Two
forms of the same thing are used below. The generator of a denotation is the set of pairs of an
utterance and a state where it is true, a relation between utterances and states. The truthful
channel is the kernel of a speaker who is only required to say something true: at a state it puts
mass one on each utterance true there, so that its mass at an utterance is the entry of the truth
table.

## Main definitions

* `RSA.generator`: the pairs of an utterance and a state where it is true.
* `RSA.truthful`: the channel of a speaker who is only truthful.

## Implementation notes

The denotation is an argument `sem : U → Set W`, written `⟦u⟧` for `sem u` in this file, and not
an instance of `Denotes`: a denotation that depends on a lexicon, a threshold or a derivation's
structure is a different function on the same utterances, and the results quantify over them.

## References

* [frank-goodman-2012]
* [goodman-stuhlmuller-2013]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RSA

variable {W U : Type*} (sem : U → Set W)

/-- `⟦u⟧` is the denotation of the utterance `u`, the set of states it is true at. -/
local notation:max (priority := high) "⟦" u "⟧" => sem u

/-- The generator of a denotation: the pairs of an utterance and a state where it is true. -/
def generator : Set (U × W) := {p | p.2 ∈ ⟦p.1⟧}

variable {sem} in
@[simp] theorem mem_generator {u : U} {w : W} : (u, w) ∈ generator sem ↔ w ∈ ⟦u⟧ := .rfl

section Truthful

variable [MeasurableSpace U]

/-- The channel of a speaker who is only required to be truthful: at a state it puts mass one on
each utterance true there. For utterances that denote sets of states, `sem` is `fun u ↦ ⟦u⟧`, and
its value at a lexicon, a threshold or a context when the denotation depends on one. -/
noncomputable def truthful (w : W) : Measure U := Measure.count.restrict {u | w ∈ ⟦u⟧}

instance [Finite U] (w : W) : IsFiniteMeasure (truthful sem w) :=
  inferInstanceAs (IsFiniteMeasure (Measure.count.restrict _))

/-- The mass of the truthful channel at an utterance is the entry of the truth table. -/
theorem truthful_apply_singleton [MeasurableSingletonClass U] (w : W) (u : U) :
    truthful sem w {u} = ⟦u⟧.indicator 1 w := by
  rw [truthful, Measure.restrict_apply (.singleton u)]
  by_cases h : w ∈ ⟦u⟧
  · rw [Set.indicator_of_mem h, Set.inter_eq_left.2 (by simpa using h), Measure.count_singleton,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Set.singleton_inter_eq_empty.2 (by simpa using h),
      measure_empty]

variable {sem} in
/-- Relabelling the states by `e` and the utterances by `π` relabels the truthful channel. -/
theorem truthful_relabel {W' U' : Type*} [MeasurableSpace U'] [Countable U']
    [MeasurableSingletonClass U'] [Countable U] [MeasurableSingletonClass U] (e : W ≃ W')
    (π : U ≃ U') (w : W) :
    (truthful sem w).map π = truthful (fun u' ↦ e '' ⟦π.symm u'⟧) (e w) := by
  refine Measure.ext_of_singleton fun u' ↦ ?_
  rw [Measure.map_apply .of_discrete (.singleton u'),
    show π ⁻¹' {u'} = {π.symm u'} by ext; simp [Equiv.eq_symm_apply], truthful_apply_singleton,
    truthful_apply_singleton, Set.indicator_image e.injective]
  rfl

end Truthful

end RSA
