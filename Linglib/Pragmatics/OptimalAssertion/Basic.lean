module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.SupClosed

/-!
# Optimal assertions

A speaker's information is a set of worlds `s`, and what she might have said a set of
alternatives. An assertion `φ` is admissible when she is certain of it, `s ⊆ φ`, the Maxim of
Quality, and optimal when it is admissible and she is certain of no alternative that
asymmetrically entails it. An optimal alternative is a minimal element of the alternatives the
speaker is certain of, and their least element when the alternatives are closed under
intersection.

This is Spector's optimal answer at the question that separates every two worlds, and the states
in which an assertion is optimal are those Sauerland's hearer infers from it. Benz and van Rooij's
optimal answers maximize the expert's expected utility in a support problem,
`SupportProblem.IsOptimal`; this predicate compares the alternatives by entailment alone.

## Main definitions

* `OptimalAssertion.IsOptimal`: the speaker is certain of the assertion and of no stronger
  alternative.

## Main results

* `OptimalAssertion.isOptimal_iff_minimal`: an alternative is optimal exactly when it is
  minimal among the alternatives the speaker is certain of.
* `OptimalAssertion.isOptimal_iff_isLeast`: with the alternatives closed under intersection,
  it is optimal exactly when it is the least of them.

## References

* [grice-1975]
* [spector-2007]
* [benz-vanrooij-2007]
* [sauerland-2004]
-/

@[expose] public section

namespace OptimalAssertion

open Set

variable {W : Type*} {s φ ψ : Set W} {alts : Set (Set W)}

/-- `φ` is an optimal assertion for a speaker in the state `s`, against the alternatives `alts`:
she is certain of `φ` and of no alternative that asymmetrically entails it ([spector-2007]'s
optimal answer, at the question that separates every two worlds). -/
@[mk_iff] structure IsOptimal (alts : Set (Set W)) (φ s : Set W) : Prop where
  /-- Quality: the assertion is admissible, in that the speaker is certain of it
  ([benz-vanrooij-2007]). -/
  admissible : s ⊆ φ
  /-- Quantity: she is certain of no stronger alternative. -/
  not_ssubset : ∀ ψ ∈ alts, s ⊆ ψ → ¬ ψ ⊂ φ

/-- An alternative is optimal exactly when it is minimal among the alternatives the speaker is
certain of. -/
theorem isOptimal_iff_minimal (hφ : φ ∈ alts) :
    IsOptimal alts φ s ↔ Minimal (· ∈ {ψ ∈ alts | s ⊆ ψ}) φ :=
  ⟨fun h ↦ ⟨⟨hφ, h.admissible⟩, fun ψ hψ hle ↦
      by_contra fun hn ↦ h.not_ssubset ψ hψ.1 hψ.2 ⟨hle, hn⟩⟩,
    fun h ↦ ⟨h.1.2, fun _ hψ hsψ hlt ↦ hlt.2 (h.2 ⟨hψ, hsψ⟩ hlt.1)⟩⟩

/-- With the alternatives closed under intersection, an alternative is optimal exactly when it
entails every alternative the speaker is certain of. -/
theorem isOptimal_iff_isLeast (hinf : InfClosed alts) (hφ : φ ∈ alts) :
    IsOptimal alts φ s ↔ IsLeast {ψ ∈ alts | s ⊆ ψ} φ :=
  (isOptimal_iff_minimal hφ).trans <| DirectedOn.minimal_iff_isLeast fun _ ha _ hb ↦
    ⟨_, ⟨hinf ha.1 hb.1, subset_inter ha.2 hb.2⟩, inter_subset_left, inter_subset_right⟩

end OptimalAssertion
