module

public import Linglib.Logic.Nonmonotonic.Cumulative
public import Linglib.Logic.Nonmonotonic.Threshold

/-!
# Preferential consequence relations

A nonmonotonic consequence relation `φ |~ ψ` reads "if `φ`, normally `ψ`". Kraus, Lehmann and
Magidor call it *preferential* when it satisfies reflexivity, left logical equivalence, right
weakening, cut, cautious monotonicity and Or. This is their system P, the cumulative relations
in which a common consequence of two premises follows from their disjunction.

## Main definitions

* `Nonmonotonic.IsPreferential`: the rules of system P.

## Main results

* `Nonmonotonic.IsPreferential.cut`: cut is derivable from the rules taken as fields.
* `Nonmonotonic.IsPreferential.isCumulative`: a preferential relation is cumulative.
* `Nonmonotonic.IsPreferential.isSystemO`: a preferential relation satisfies the family O.

## Implementation notes

* `IsPreferential` takes And in place of cut: And is derivable in the system of Kraus, Lehmann
  and Magidor, and cut from the fields of `IsPreferential`.
* Propositions are sets of worlds, so left logical equivalence holds by extensionality and is
  not a field.

## References

* [kraus-lehmann-magidor-1990]
* [strasser-antonelli-2024]
-/

@[expose] public section

namespace Nonmonotonic

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-- A consequence relation between propositions is *preferential* when it satisfies the rules
of system P. -/
structure IsPreferential (r : Set W → Set W → Prop) : Prop where
  /-- Every proposition is a consequence of itself (reflexivity). -/
  refl : ∀ φ, r φ φ
  /-- A consequence may be weakened (right weakening). -/
  rightWeakening : ∀ {φ ψ χ}, r φ ψ → ψ ⊆ χ → r φ χ
  /-- Two consequences of one premise conjoin (And). -/
  and : ∀ {φ ψ χ}, r φ ψ → r φ χ → r φ (ψ ∩ χ)
  /-- A common consequence of two premises follows from their disjunction (Or). -/
  or : ∀ {φ ψ χ}, r φ χ → r ψ χ → r (φ ∪ ψ) χ
  /-- A premise may be strengthened by one of its consequences (cautious monotonicity). -/
  cautiousMonotonicity : ∀ {φ ψ χ}, r φ ψ → r φ χ → r (φ ∩ ψ) χ

namespace IsPreferential

/-- A preferential relation extends entailment (supraclassicality). -/
theorem of_subset (h : IsPreferential r) (hφψ : φ ⊆ ψ) : r φ ψ :=
  h.rightWeakening (h.refl φ) hφψ

/-- A conjunct of the premise may be moved into the consequence as the antecedent of a material
conditional. -/
theorem compl_union (h : IsPreferential r) (hχ : r (φ ∩ ψ) χ) : r φ (ψᶜ ∪ χ) := by
  have h₁ : r (φ ∩ ψ) (ψᶜ ∪ χ) := h.rightWeakening hχ Set.subset_union_right
  have h₂ : r (φ ∩ ψᶜ) (ψᶜ ∪ χ) := h.of_subset fun _ hw ↦ Or.inl hw.2
  simpa [← Set.inter_union_distrib_left] using h.or h₁ h₂

/-- A consequence used as an extra premise may be discharged (cut). -/
theorem cut (h : IsPreferential r) (hψ : r φ ψ) (hχ : r (φ ∩ ψ) χ) : r φ χ :=
  h.rightWeakening (h.and hψ (h.compl_union hχ)) fun _ hw ↦ hw.2.resolve_left (not_not.2 hw.1)

/-- A preferential relation is cumulative. -/
theorem isCumulative (h : IsPreferential r) : IsCumulative r :=
  ⟨h.refl, h.rightWeakening, h.cut, h.cautiousMonotonicity⟩

/-- A preferential relation satisfies the family O. -/
theorem isSystemO (h : IsPreferential r) : IsSystemO r where
  refl := h.refl
  rightWeakening := h.rightWeakening
  veryCautiousMonotonicity hψχ := h.cautiousMonotonicity
    (h.rightWeakening hψχ Set.inter_subset_left) (h.rightWeakening hψχ Set.inter_subset_right)
  weakOr h₁ h₂ := by simpa [← Set.inter_union_distrib_left] using h.or h₁ h₂
  weakAnd {φ _ χ} hψ hχ := h.and hψ <| by
    have h₁ : r (φ ∩ χ) χ := h.of_subset Set.inter_subset_right
    simpa [← Set.inter_union_distrib_left] using h.or h₁ hχ

end IsPreferential

end Nonmonotonic
