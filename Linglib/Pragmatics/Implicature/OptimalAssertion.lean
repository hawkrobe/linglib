module

public import Linglib.Semantics.Exhaustification.MinimalWorlds
public import Mathlib.Order.SupClosed

/-!
# Optimal assertions

A speaker's information is a set of worlds, and what she might have said a set of alternatives.
An assertion is admissible when she is certain of it, the Maxim of Quality, and optimal when it is
admissible and she is certain of no alternative that asymmetrically entails it. This is Spector's
optimal answer at the question that separates every two worlds, and Benz and van Rooij's optimal
assertion with informativity as the only utility. The states in which an assertion is optimal are
those Sauerland's hearer infers from it.

Where every world of the assertion lies above a minimal one, as over finitely many alternatives,
the assertion is [optimal in the state of its minimal
worlds](##Implicature.isOptimalAssertion_exhMW), `Exhaustification.exhMW`. When the alternatives
include the assertion and are closed under intersection and nonempty unions that state is the most
informed one: every consistent state in which the assertion is optimal [contains a world making
the same alternatives true as each minimal
world](##Implicature.IsOptimalAssertion.exists_trueAlternatives_eq).

## References

* [grice-1975]
* [spector-2007]
* [benz-vanrooij-2007]
-/

@[expose] public section

namespace Implicature

open Set

variable {W : Type*} {s φ ψ : Set W} {alts : Set (Set W)}

/-- `φ` is an optimal assertion for a speaker in the state `s`, against the alternatives `alts`:
she is certain of `φ` and of no alternative that asymmetrically entails it ([spector-2007]'s
optimal answer, at the question that separates every two worlds). -/
@[mk_iff] structure IsOptimalAssertion (alts : Set (Set W)) (φ s : Set W) : Prop where
  /-- Quality: the assertion is admissible, in that the speaker is certain of it
  ([benz-vanrooij-2007]). -/
  admissible : s ⊆ φ
  /-- Quantity: she is certain of no stronger alternative. -/
  not_ssubset : ∀ ψ ∈ alts, s ⊆ ψ → ¬ ψ ⊂ φ

/-! ### Minimal worlds -/

section MinimalWorlds

open Exhaustification

/-- Where every world of the assertion lies above a minimal one, as over finitely many
alternatives, the assertion is optimal in the state of its minimal worlds. -/
theorem isOptimalAssertion_exhMW (h : ∀ w ∈ φ, ∃ u ∈ exhᵐʷ alts φ,
    {a ∈ alts | u ∈ a} ⊆ {a ∈ alts | w ∈ a}) :
    IsOptimalAssertion alts φ (exhᵐʷ alts φ) :=
  ⟨exhMW_subset, fun _ hψ hsub hψφ ↦ hψφ.2 fun w hw ↦
    let ⟨_, hu, huw⟩ := h w hw
    (huw ⟨hψ, hsub hu⟩).2⟩

variable (hinf : InfClosed alts) (hsup : ∀ A ⊆ alts, A.Nonempty → ⋃₀ A ∈ alts) (hφ : φ ∈ alts)
  (hne : s.Nonempty) (hs : IsOptimalAssertion alts φ s)
include hinf hsup hφ hne hs

/-- When the alternatives include the assertion and are closed under intersection and nonempty
unions, a consistent state in which the assertion is optimal contains, for each minimal world of
the assertion, a world making the same alternatives true. -/
theorem IsOptimalAssertion.exists_trueAlternatives_eq {u : W} (hu : u ∈ exhᵐʷ alts φ) :
    ∃ w ∈ s, {a ∈ alts | w ∈ a} = {a ∈ alts | u ∈ a} := by
  by_contra hcon
  have hA : ∀ w ∈ s, ∃ a ∈ alts, w ∈ a ∧ u ∉ a := fun w hw ↦ by
    by_contra h
    have hle : {a ∈ alts | w ∈ a} ⊆ {a ∈ alts | u ∈ a} :=
      fun a ha ↦ ⟨ha.1, by_contra fun hua ↦ h ⟨a, ha.1, ha.2, hua⟩⟩
    exact hcon ⟨w, hw, hle.antisymm (hu.2 (hs.admissible hw) hle)⟩
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨a₀, ha₀, -, hua₀⟩ := hA w₀ hw₀
  have hmem : ⋃₀ {a ∈ alts | u ∉ a} ∩ φ ∈ alts :=
    hinf (hsup _ (sep_subset _ _) ⟨a₀, ha₀, hua₀⟩) hφ
  refine hs.not_ssubset _ hmem (fun w hw ↦ ?_) ⟨inter_subset_right, fun h ↦ ?_⟩
  · obtain ⟨a, ha, hwa, hua⟩ := hA w hw
    exact ⟨⟨a, ⟨ha, hua⟩, hwa⟩, hs.admissible hw⟩
  · obtain ⟨a, ha, hua⟩ := (h hu.1).1
    exact ha.2 hua

/-- Under the same closure conditions the minimal worlds are the most informed state in which the
assertion is optimal: they entail every alternative that a consistent such state entails. -/
theorem IsOptimalAssertion.exhMW_subset (hψ : ψ ∈ alts) (hsψ : s ⊆ ψ) :
    exhᵐʷ alts φ ⊆ ψ := fun _ hu ↦
  let ⟨_, hw, h⟩ := hs.exists_trueAlternatives_eq hinf hsup hφ hne hu
  (h.subset ⟨hψ, hsψ hw⟩).2

/-- And they exclude every alternative that such a state excludes. -/
theorem IsOptimalAssertion.exhMW_subset_compl (hψ : ψ ∈ alts) (hsψ : s ⊆ ψᶜ) :
    exhᵐʷ alts φ ⊆ ψᶜ := fun _ hu huψ ↦
  let ⟨_, hw, h⟩ := hs.exists_trueAlternatives_eq hinf hsup hφ hne hu
  hsψ hw (h.superset ⟨hψ, huψ⟩).2

end MinimalWorlds

end Implicature
