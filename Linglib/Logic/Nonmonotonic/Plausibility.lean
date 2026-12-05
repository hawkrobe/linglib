module

public import Linglib.Logic.Nonmonotonic.Preferential
public import Linglib.Logic.ComparativeProbability.Induced
public import Linglib.Logic.ComparativeProbability.Patterns
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Tactic.TautoSet

/-!
# Plausibility and default consequence

A plausibility measure in the sense of Friedman and Halpern assigns each set of worlds an
element of a partially ordered set with a least and a greatest element, monotonically in the
set. It compares sets of worlds by a monotone preorder, and that relation is all that the
semantics of defaults uses: `ψ` follows by default from `φ` when `φ` is no more plausible than
the empty set, or `φ ∩ ψ` is strictly more plausible than `φ ∩ ψᶜ`. We define this consequence
relation for an arbitrary relation `r` between sets of worlds, where `r a b` says that `a` is at
least as plausible as `b`.

The default consequence of a monotone transitive relation satisfies the rules of system P exactly
when the relation is qualitative and its least sets are closed under union. From the trivial
premise it yields the sets that are more plausible than their complements, so conjunction of
what is probable is the rule AND at that premise.

## Main definitions

* `Nonmonotonic.Default`: the default consequence relation of a comparative relation.

## Main results

* `Nonmonotonic.isPreferential_default_iff`: the relations whose default consequence satisfies
  system P.
* `Nonmonotonic.default_univ_iff`: default consequence from the trivial premise.
* `Nonmonotonic.isPreferential_default_supBotHom`: possibility measures.

## Implementation notes

A plausibility measure enters only through the relation it induces on sets, `Pl ⁻¹'o (· ≥ ·)`,
so the theory is stated for relations with `IsLikelihoodMono` and `IsTrans`, the hypotheses under
which the patterns of comparative likelihood are studied, and a plausibility measure is not a
separate structure.

## TODO

* Probability one conditional on a union as a qualitative relation.
* Rational monotonicity of the default consequence of a total relation.

## References

* [friedman-halpern-1998]
* [halpern-2003]
* [kraus-lehmann-magidor-1990]
-/

@[expose] public section

open ComparativeProbability

namespace Nonmonotonic

variable {W : Type*} (r : Set W → Set W → Prop) {φ ψ χ : Set W}

/-- `Default r φ ψ` says that `ψ` follows by default from `φ` under the comparative relation `r`:
`φ` is no more plausible than the empty set, or `φ ∩ ψ` is strictly more plausible than
`φ ∩ ψᶜ`. -/
def Default (φ ψ : Set W) : Prop := r ∅ φ ∨ AsymmRel r (φ ∩ ψ) (φ ∩ ψᶜ)

variable {r} [IsLikelihoodMono r] [IsTrans (Set W) r]

private theorem bot_of_subset (h : r ∅ φ) (hs : ψ ⊆ φ) : r ∅ ψ :=
  _root_.trans h (IsLikelihoodMono.mono ψ φ hs)

private theorem or_aux (h : Qualitative r) (hφ : r ∅ φ) (hψ : ¬ r ∅ ψ)
    (hχ : AsymmRel r (ψ ∩ χ) (ψ ∩ χᶜ)) : AsymmRel r ((φ ∪ ψ) ∩ χ) ((φ ∪ ψ) ∩ χᶜ) := by
  have hc : r ∅ ((φ ∩ χᶜ) \ ψ) := bot_of_subset hφ (by tauto_set)
  refine (h (ψ ∩ χ) (ψ ∩ χᶜ) ((φ ∩ χᶜ) \ ψ) (by tauto_set) (by tauto_set) (by tauto_set)
    ⟨_root_.trans (IsLikelihoodMono.mono _ _ (Set.empty_subset _)) hc, fun h' ↦ hψ ?_⟩
    (hχ.mono_of_le (by tauto_set) le_rfl)).mono_of_le (by tauto_set) (by tauto_set)
  exact _root_.trans (_root_.trans hc h') (IsLikelihoodMono.mono _ _ (by tauto_set))

/-- In a qualitative relation two default consequences of one premise conjoin. -/
theorem Default.and (h : Qualitative r) (hψ : Default r φ ψ) (hχ : Default r φ χ) :
    Default r φ (ψ ∩ χ) := by
  rcases hψ with h₀ | hψ
  · exact .inl h₀
  rcases hχ with h₀ | hχ
  · exact .inl h₀
  refine .inr ((h (φ ∩ ψ ∩ χ) (φ ∩ ψ ∩ χᶜ) (φ ∩ ψᶜ) (by tauto_set) (by tauto_set) (by tauto_set)
    (hψ.mono_of_le (by tauto_set) le_rfl) (hχ.mono_of_le (by tauto_set) (by tauto_set))).mono_of_le
    (by tauto_set) (by tauto_set))

/-- The default consequence of a monotone transitive relation satisfies the rules of system P
exactly when the relation is qualitative and the union of two sets that are no more plausible
than the empty set is no more plausible than the empty set. -/
theorem isPreferential_default_iff :
    IsPreferential (Default r) ↔
      Qualitative r ∧ ∀ a b : Set W, r ∅ a → r ∅ b → r ∅ (a ∪ b) := by
  refine ⟨fun hP ↦ ⟨fun a b c hab hac hbc h₁ h₂ ↦ ?_, fun a b ha hb ↦ ?_⟩, fun ⟨h, hbot⟩ ↦ ?_⟩
  · have e₁ : AsymmRel r ((a ∪ b ∪ c) ∩ (a ∪ b)) ((a ∪ b ∪ c) ∩ (a ∪ b)ᶜ) :=
      h₁.mono_of_le (by tauto_set) (by tauto_set)
    have e₂ : AsymmRel r ((a ∪ b ∪ c) ∩ (a ∪ c)) ((a ∪ b ∪ c) ∩ (a ∪ c)ᶜ) :=
      h₂.mono_of_le (by tauto_set) (by tauto_set)
    rcases hP.and (.inr e₁) (.inr e₂) with h₀ | h₃
    · exact absurd (_root_.trans (IsLikelihoodMono.mono ∅ c (Set.empty_subset c))
        (bot_of_subset h₀ (by tauto_set))) h₁.2
    · exact h₃.mono_of_le (by tauto_set) (by tauto_set)
  · rcases hP.or (χ := ∅) (.inl ha) (.inl hb) with h | h
    · exact h
    · simpa using h.1
  · refine ⟨fun φ ↦ ?_, fun hψ hs ↦ hψ.imp_right fun h ↦ h.mono_of_le (by tauto_set) (by tauto_set),
      fun hψ hχ ↦ hψ.and h hχ, fun {φ ψ χ} hφ hψ ↦ ?_, fun {φ ψ χ} hψ hχ ↦ ?_⟩
    · by_cases h₀ : r ∅ φ
      · exact .inl h₀
      · exact .inr
          ⟨by simpa using IsLikelihoodMono.mono ∅ φ (Set.empty_subset φ), by simpa using h₀⟩
    · by_cases hφ₀ : r ∅ φ <;> by_cases hψ₀ : r ∅ ψ
      · exact .inl (hbot _ _ hφ₀ hψ₀)
      · exact .inr (or_aux h hφ₀ hψ₀ (hψ.resolve_left hψ₀))
      · exact .inr (Set.union_comm ψ φ ▸ or_aux h hψ₀ hφ₀ (hφ.resolve_left hφ₀))
      · exact .inr ((h.asymmRel_sup (by tauto_set) (hφ.resolve_left hφ₀)
          (hψ.resolve_left hψ₀)).mono_of_le (by tauto_set) (by tauto_set))
    · rcases hψ.and h hχ with h₀ | h₁
      · exact .inl (bot_of_subset h₀ Set.inter_subset_left)
      · exact .inr (h₁.mono_of_le (by tauto_set) (by tauto_set))

omit [IsLikelihoodMono r] [IsTrans (Set W) r] in
/-- What follows by default from the trivial premise is what is probable. -/
theorem default_univ_iff [IsNontrivial r] {a : Set W} : Default r Set.univ a ↔ Probably r a := by
  simp [Default, Probably, show ¬ r ∅ Set.univ from IsNontrivial.bot_not_ge_top]

section Possibility

variable {β : Type*} [LinearOrder β] [OrderBot β] (f : SupBotHom (Set W) β)

/-- The default consequence of a possibility measure satisfies the rules of system P. -/
theorem isPreferential_default_supBotHom : IsPreferential (Default (f ⁻¹'o (· ≥ ·))) := by
  have : IsLikelihoodMono (f ⁻¹'o (· ≥ ·)) := ⟨fun _ _ h ↦ OrderHomClass.mono f h⟩
  refine isPreferential_default_iff.2 ⟨qualitative_of_rightUnion
    ((rightUnion_preimage_ge_iff (OrderHomClass.mono f)).2 (map_sup f)), fun a b ha hb ↦ ?_⟩
  simp only [Order.Preimage, ge_iff_le, map_sup, sup_le_iff] at *
  exact ⟨ha, hb⟩

end Possibility

end Nonmonotonic
