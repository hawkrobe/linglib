module

public import Linglib.Pragmatics.Gricean.Basic
public import Linglib.Semantics.Exhaustification.MinimalWorlds

/-!
# Optimal assertions and minimal worlds

The minimal worlds of an assertion `φ` against a set of alternatives are the worlds of `φ` whose
set of true alternatives is minimal, `Exhaustification.exhMW`. Where every world of `φ` lies above
a minimal one, `φ` is an optimal assertion for a speaker whose state is the set of its minimal
worlds, and under closure conditions on the alternatives that state is the most informed one in
which `φ` is optimal.

## Main results

* `Gricean.isOptimalAssertion_exhMW`: where every world of the assertion lies above a minimal
  one, as over finitely many alternatives, the assertion is optimal in the state of its minimal
  worlds.
* `Gricean.IsOptimalAssertion.exists_sep_eq`: when the alternatives include the assertion and are
  closed under intersection and nonempty unions, every consistent state in which the assertion is
  optimal contains a world making the same alternatives true as each minimal world.
* `Gricean.IsOptimalAssertion.exhMW_subset`, `Gricean.IsOptimalAssertion.exhMW_subset_compl`: the
  minimal worlds then entail every alternative such a state entails, and exclude every alternative
  it excludes.

## References

* [spector-2007]
* [groenendijk-stokhof-1984]
-/

@[expose] public section

namespace Gricean

open Set Exhaustification

variable {W : Type*} {s φ ψ : Set W} {alts : Set (Set W)}

/-- Where every world of the assertion lies above a minimal one, as over finitely many
alternatives, the assertion is optimal in the state of its minimal worlds. -/
theorem isOptimalAssertion_exhMW (h : ∀ w ∈ φ, ∃ u ∈ exhᵐʷ alts φ,
    (u ≤ₐ[alts] w)) :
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
theorem IsOptimalAssertion.exists_sep_eq {u : W} (hu : u ∈ exhᵐʷ alts φ) :
    ∃ w ∈ s, {a ∈ alts | w ∈ a} = {a ∈ alts | u ∈ a} := by
  by_contra hcon
  have hA : ∀ w ∈ s, ∃ a ∈ alts, w ∈ a ∧ u ∉ a := fun w hw ↦ by
    by_contra h
    have hle : (w ≤ₐ[alts] u) :=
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
  let ⟨_, hw, h⟩ := hs.exists_sep_eq hinf hsup hφ hne hu
  (h.subset ⟨hψ, hsψ hw⟩).2

/-- And they exclude every alternative that such a state excludes. -/
theorem IsOptimalAssertion.exhMW_subset_compl (hψ : ψ ∈ alts) (hsψ : s ⊆ ψᶜ) :
    exhᵐʷ alts φ ⊆ ψᶜ := fun _ hu huψ ↦
  let ⟨_, hw, h⟩ := hs.exists_sep_eq hinf hsup hφ hne hu
  hsψ hw (h.superset ⟨hψ, huψ⟩).2

end Gricean
