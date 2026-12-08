module

public import Linglib.Semantics.Possession.Relationalizer
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Quantifier.QuantityInvariant

/-!
# Possessive quantifiers

A possessive determiner such as *most students'* denotes a generalized quantifier built from a
possessor quantifier `Q₁` with restriction `C`, a quantifier `Q₂` over the possessed objects and a
possession relation `R`. This file defines it, together with its variant for a possessor noun
phrase, and proves its conservativity and scope monotonicity.

## Main definitions

* `Possession.Poss`: `Poss Q₁ C Q₂ R A B ↔ Q₁ (C ∩ dom A R) {x | Q₂ (π A R x) B}`.
* `Possession.PossNP`: `PossNP Q Q₂ R A B ↔ Q (dom A R ∩ {x | Q₂ (π A R x) B})`.

## Main statements

* `Quantifier.Det.Conservative.poss`: `Poss Q₁ C Q₂ R` is conservative if `Q₂` is (7.29).
* `Quantifier.Det.ScopeMonotone.poss` and its variants: `Poss` is scope monotone in the product of
  the directions of `Q₁` and `Q₂`.
* `Possession.poss_eq_possNP_restrict`: for symmetric `Q₁`, `Poss Q₁ C = PossNP (Q₁ C)`
  (Fact 1).
* `Possession.possNP_individual_the`: `PossNP` at an individual with the definite as `Q₂` is the
  definite over the relationalized noun.
* `Possession.possNP_the_univ_iff_the_iff`: the definite over the possessed inside the scope of
  the possessor agrees with the definite outside it for every relation iff the possessor is an
  individual or holds of no set.
* `Possession.possNP_individual_the_iff_of_imp`: weakening the relation keeps the referent of a
  definite possessive iff the possessor has no further possessed item under the weaker relation.
* `Possession.poss_not_quantityInvariant`: `Poss` is not invariant under permutations
  (p. 256).

## Implementation notes

The restriction of the possessors to `dom A R` is the narrowing of Peters and Westerståhl. The
quantifier `Q₂` of a bare possessive such as *John's bikes* is a parameter.

## References

* [peters-westerstahl-2006]
* [peters-westerstahl-2013]
* [barker-1995]
* [coppock-beaver-2015]
-/

@[expose] public section

namespace Possession

open Quantifier Quantifier.Det

variable {α : Type*}

/-! ### Possessive operators -/

/-- The possessive quantifier of a possessor quantifier `Q₁` with restriction `C`, under which *[Q₁
C]'s A are B* holds iff `Q₁` relates the `C`s that possess some `A` to the `x` with `Q₂ (π A R x) B`
([peters-westerstahl-2006], (7.30)). -/
def Poss (Q₁ : Det α) (C : Set α) (Q₂ : Det α) (R : α → α → Prop) : Det α :=
  fun A B ↦ Q₁ (C ∩ {x | dom (· ∈ A) R x}) {x | Q₂ (π A (fun x ↦ {y | R x y}) x) B}

/-- The possessive quantifier of a possessor noun phrase `Q`, under which *[Q]'s A are B* holds iff
`Q` holds of the `x` that possess some `A` and satisfy `Q₂ (π A R x) B` ([peters-westerstahl-2006],
(7.45)). -/
def PossNP (Q : Quantifier α) (Q₂ : Det α) (R : α → α → Prop) : Det α :=
  fun A B ↦ Q {a | dom (· ∈ A) R a ∧ Q₂ (π A (fun x ↦ {y | R x y}) a) B}

/-! ### Conservativity -/

theorem _root_.Quantifier.Det.Conservative.poss {Q₂ : Det α} (h₂ : Q₂.Conservative) (Q₁ : Det α)
    (C : Set α) (R : α → α → Prop) : (Poss Q₁ C Q₂ R).Conservative := fun _ _ ↦
  iff_of_eq (congrArg (Q₁ _) (Set.ext fun _ ↦
    h₂.congr_scope fun _ hy ↦ (and_iff_right hy.1).symm))

theorem _root_.Quantifier.Det.Conservative.possNP {Q₂ : Det α} (h₂ : Q₂.Conservative)
    (Q : Quantifier α) (R : α → α → Prop) : (PossNP Q Q₂ R).Conservative := fun _ _ ↦
  iff_of_eq (congrArg Q (Set.ext fun _ ↦ and_congr_right fun _ ↦
    h₂.congr_scope fun _ hy ↦ (and_iff_right hy.1).symm))

/-! ### Scope monotonicity

`Poss Q₁ C Q₂ R` is upward monotone in its scope when `Q₁` and `Q₂` are monotone in the same
direction, and downward monotone otherwise (Proposition 5, §7.13). -/

section Monotone

variable {Q₁ Q₂ : Det α} (C : Set α) (R : α → α → Prop)

theorem _root_.Quantifier.Det.ScopeMonotone.poss (h₁ : ScopeMonotone Q₁)
    (h₂ : ScopeMonotone Q₂) : ScopeMonotone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeMonotone.poss_scopeAntitone (h₁ : ScopeMonotone Q₁)
    (h₂ : ScopeAntitone Q₂) : ScopeAntitone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeAntitone.poss (h₁ : ScopeAntitone Q₁)
    (h₂ : ScopeAntitone Q₂) : ScopeMonotone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

theorem _root_.Quantifier.Det.ScopeAntitone.poss_scopeMonotone (h₁ : ScopeAntitone Q₁)
    (h₂ : ScopeMonotone Q₂) : ScopeAntitone (Poss Q₁ C Q₂ R) :=
  fun _ _ _ hB ↦ h₁ _ fun _ ↦ h₂ _ hB

end Monotone

/-! ### Narrowing -/

theorem poss_eq_possNP_restrict {Q₁ : Det α} (hSym : Std.Symm Q₁) (hCons : Q₁.Conservative)
    (C : Set α) (Q₂ : Det α) (R : α → α → Prop) :
    Poss Q₁ C Q₂ R = PossNP (Q₁ C) Q₂ R :=
  funext fun _ ↦ funext fun _ ↦
    propext (hCons.symm_iff_intersective.1 hSym _ _ _ _ (Set.inter_assoc _ _ _))

/-! ### Individual possessors -/

theorem possNP_individual_iff {Q₂ : Det α} {R : α → α → Prop} {a : α} {A B : Set α} :
    PossNP (individual a) Q₂ R A B ↔
      dom (· ∈ A) R a ∧ Q₂ (π A (fun x ↦ {y | R x y}) a) B :=
  Iff.rfl

theorem possNP_individual_existential_import {Q₂ : Det α} {R : α → α → Prop}
    {a : α} {A B : Set α} (h : PossNP (individual a) Q₂ R A B) : dom (· ∈ A) R a :=
  h.1

theorem possNP_individual_the {R : α → α → Prop} {a : α} {A B : Set α} :
    PossNP (individual a) the R A B ↔ the (π A (fun x ↦ {y | R x y}) a) B :=
  ⟨And.right, fun h ↦ ⟨h.elim fun x hx ↦ ⟨x, (hx.1 x).2 rfl⟩, h⟩⟩

/-- Weakening the relation keeps the referent of a definite possessive iff the possessor stands in
the weaker relation to no further `A`. -/
theorem possNP_individual_the_iff_of_imp {R R' : α → α → Prop} {a : α} {A B : Set α}
    (hR : ∀ y, R a y → R' a y) (h : PossNP (individual a) the R A B) :
    PossNP (individual a) the R' A B ↔ ∀ y ∈ A, R' a y → R a y := by
  rw [possNP_individual_the] at h ⊢
  obtain ⟨x, hx, hxB⟩ := h
  have hmem : ∀ y, y ∈ A ∧ R a y ↔ y = x := hx
  refine ⟨?_, fun hall ↦ ⟨x, fun y ↦ ⟨fun hy ↦ (hmem y).1 ⟨hy.1, hall y hy.1 hy.2⟩,
    fun hy ↦ ⟨((hmem y).2 hy).1, hR y ((hmem y).2 hy).2⟩⟩, hxB⟩⟩
  rintro ⟨x', hx', -⟩ y hyA hy
  have hmem' : ∀ y, y ∈ A ∧ R' a y ↔ y = x' := hx'
  have hx_eq : x = x' := (hmem' x).1 ⟨((hmem x).2 rfl).1, hR x ((hmem x).2 rfl).2⟩
  exact ((hmem y).2 (((hmem' y).1 ⟨hyA, hy⟩).trans hx_eq.symm)).2

/-! ### The scope of the definite -/

theorem possNP_the_univ {Q : Quantifier α} {R : α → α → Prop} {B : Set α} :
    PossNP Q the R Set.univ B ↔ Q {u | ∃ x, (∀ y, R u y ↔ y = x) ∧ x ∈ B} := by
  simp only [PossNP, the, π_apply, Set.univ_inter]
  refine iff_of_eq (congrArg Q (Set.ext fun a ↦ and_iff_right_of_imp ?_))
  rintro ⟨x, hx, -⟩
  exact ⟨x, trivial, (hx x).2 rfl⟩

/-- The definite over the possessed inside the scope of the possessor agrees with the definite
outside it, for every relation, iff the possessor is an individual or holds of no set. -/
theorem possNP_the_univ_iff_the_iff {Q : Quantifier α} :
    (∀ (R : α → α → Prop) B, PossNP Q the R Set.univ B ↔ the {y | Q {u | R u y}} B) ↔
      (∀ B, ¬ Q B) ∨ ∃ a, Q = individual a := by
  constructor
  · intro h
    have key : ∀ B, Q B ↔ ∃ x, (∀ y, Q {y} ↔ y = x) ∧ x ∈ B := fun B ↦ by
      have hB := h (fun u y ↦ y = u) B
      rw [possNP_the_univ] at hB
      have e1 : {u | ∃ x, (∀ y, y = u ↔ y = x) ∧ x ∈ B} = B :=
        Set.ext fun u ↦ ⟨fun ⟨x, hx, hxB⟩ ↦ (hx u).1 rfl ▸ hxB, fun hu ↦ ⟨u, fun _ ↦ .rfl, hu⟩⟩
      have e2 : ∀ y, {u | y = u} = ({y} : Set α) := fun y ↦ Set.ext fun u ↦ eq_comm
      simpa only [e1, e2, the, Set.mem_ofPred_eq] using hB
    by_cases hQ : ∃ B, Q B
    · obtain ⟨B, hB⟩ := hQ
      obtain ⟨a, ha, -⟩ := (key B).1 hB
      refine .inr ⟨a, funext fun C ↦ propext ((key C).trans ⟨?_, fun hC ↦ ⟨a, ha, hC⟩⟩)⟩
      rintro ⟨x, hx, hxC⟩
      exact ((hx a).1 ((ha a).2 rfl) : a = x) ▸ hxC
    · exact .inl fun B hB ↦ hQ ⟨B, hB⟩
  · rintro (h | ⟨a, rfl⟩) R B
    · rw [possNP_the_univ]
      exact ⟨fun hc ↦ absurd hc (h _), fun ⟨x, hx, _⟩ ↦ absurd ((hx x).2 rfl) (h _)⟩
    · rw [possNP_the_univ]; exact Iff.rfl

/-! ### Quantity invariance -/

theorem poss_not_quantityInvariant :
    ¬ (Poss (Det.some (α := Bool)) Set.univ Det.some
      fun x y ↦ x = true ∧ y = true).QuantityInvariant := by
  intro h
  have hiff := h (Equiv.swap true false) {true} Set.univ
  have hpos : Poss (Det.some (α := Bool)) Set.univ Det.some
      (fun x y ↦ x = true ∧ y = true) {true} Set.univ :=
    ⟨true, ⟨trivial, true, rfl, rfl, rfl⟩, true, ⟨rfl, rfl, rfl⟩, trivial⟩
  obtain ⟨-, ⟨-, b, hb, -, rfl⟩, -⟩ := hiff.2 hpos
  exact absurd (show Equiv.swap true false true = true from hb) (by simp)

end Possession
