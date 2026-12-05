/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.Bimachine.ElgotMezei

/-!
# Weak determinism

A function on words over one alphabet is *weakly deterministic*, in the sense of Heinz and Lai, if
it is a right-subsequential function after a left-subsequential one which never lengthens its input.
Every function of a generalized bimachine is a right-subsequential function after a
left-subsequential one, but through an intermediate alphabet of marked letters; the length bound
keeps the first pass from coding such marks as longer words over the same alphabet.

Subsequential functions that do not lengthen their input are weakly deterministic, and a weakly
deterministic function is computed by a generalized bimachine. The length bound does not keep the
first pass from moving symbols: a right-subsequential function after the pass that moves the first
symbol of a word to its end is weakly deterministic.

## Main definitions

* `IsWeaklyDeterministic f`: `f` is a right-subsequential function after a left-subsequential one
  which never lengthens its input

## Main theorems

* `IsWeaklyDeterministic.isGeneralizedBimachineComputable`: a weakly deterministic function is
  computed by a generalized bimachine

## Implementation notes

Heinz and Lai's Corollary 1 places every subsequential function in the class. With the length bound
on the first pass, the left-subsequential half is proved here only for functions that do not
lengthen their input.

## References

* [heinz-lai-2013]
* [elgot-mezei-1965]
-/

@[expose] public section

variable {α : Type*} {f : List α → List α}

/-- A function `f` on words over one alphabet is weakly deterministic if it is a right-subsequential
function after a left-subsequential one, both over that alphabet, where the first never lengthens
its input. -/
def IsWeaklyDeterministic (f : List α → List α) : Prop :=
  ∃ L R : List α → List α, IsLeftSubsequential L ∧ (∀ x, (L x).length ≤ x.length) ∧
    IsRightSubsequential R ∧ R ∘ L = f

theorem IsRightSubsequential.isWeaklyDeterministic (hf : IsRightSubsequential f) :
    IsWeaklyDeterministic f :=
  ⟨id, f, isLeftSubsequential_id, fun _ ↦ le_rfl, hf, rfl⟩

theorem IsLeftSubsequential.isWeaklyDeterministic (hf : IsLeftSubsequential f)
    (hlen : ∀ x, (f x).length ≤ x.length) : IsWeaklyDeterministic f :=
  ⟨f, id, hf, hlen, isRightSubsequential_id, rfl⟩

/-- A right-subsequential function after the pass that moves the first symbol of a word to its
end is weakly deterministic. -/
theorem IsRightSubsequential.isWeaklyDeterministic_comp_rotate [Finite α] {g : List α → List α}
    (hg : IsRightSubsequential g) : IsWeaklyDeterministic (g ∘ fun xs ↦ xs.rotate 1) :=
  have := Fintype.ofFinite α
  ⟨_, g, funext (SubsequentialTransducer.run_rotate (α := α)) ▸
    (SubsequentialTransducer.rotate α).isLeftSubsequential,
    fun xs ↦ (xs.length_rotate 1).le, hg, rfl⟩

/-- A weakly deterministic function is computed by a generalized bimachine. -/
theorem IsWeaklyDeterministic.isGeneralizedBimachineComputable (hf : IsWeaklyDeterministic f) :
    IsGeneralizedBimachineComputable f := by
  obtain ⟨L, R, hL, -, hR, rfl⟩ := hf
  exact hR.isGeneralizedBimachineComputable.comp hL.isGeneralizedBimachineComputable
