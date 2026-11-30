module

public import Linglib.Logic.Team.Bilateral.Semantics

/-!
# The classical fragment of bilateral state-based modal logic

A classical formula, one without `NE`, is true or false at a world of a Kripke model in the usual
way. A state supports such a formula exactly when it is true at every world of the state, and
anti-supports it exactly when it is false at every one: its meaning is the flat pair of its
truth. Classical formulas are therefore flat, and so is every `◇φ`.

## Main definitions

* `Bilateral.Formula.Realize`: truth at a world.

## Main results

* `Bilateral.den_eq_flatPair`: the meaning of a classical formula is the flat pair of its truth.
* `Bilateral.support_iff_forall_realize`: a state supports a classical formula exactly when the
  formula is true at each of its worlds.
* `Bilateral.isFlat_support`: classical formulas are flat.

## Implementation notes

Truth at a world is defined for every formula, with `NE` true everywhere, and is used only of
classical ones.

## References

* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped SetFamily Bilattice

namespace Bilateral

open Team ModalLogic

variable {W Atom : Type*}

/-- Truth of a formula at a world of a Kripke model. -/
def Formula.Realize (M : KripkeModel W Atom) : Formula Atom → W → Prop
  | .atom p => M.val p
  | .bot => fun _ ↦ False
  | .ne => fun _ ↦ True
  | .neg φ => fun w ↦ ¬ φ.Realize M w
  | .conj φ ψ => fun w ↦ φ.Realize M w ∧ ψ.Realize M w
  | .disj φ ψ => fun w ↦ φ.Realize M w ∨ ψ.Realize M w
  | .poss φ => ◇[M.accessible] (φ.Realize M)

variable [DecidableEq W] {M : KripkeModel W Atom} {φ : Formula Atom} {s : Finset W}

/-- The meaning of a classical formula is the flat pair of its truth: it is supported by the
states throughout which it is true and anti-supported by those throughout which it is false. -/
theorem den_eq_flatPair : ∀ {φ : Formula Atom}, φ.IsClassical →
    φ.den M = flatPair (φ.Realize M)
  | .atom _, _ => rfl
  | .bot, _ => Bilattice.Product.ext (Set.ext fun t ↦ by
      simp [Formula.den, Formula.Realize, Finset.eq_empty_iff_forall_notMem])
      (Set.ext fun t ↦ by simp [Formula.den, Formula.Realize])
  | .ne, h => h.elim
  | .neg φ, h => by
    rw [Formula.den, den_eq_flatPair (φ := φ) h, compl_flatPair]; rfl
  | .conj φ ψ, h => by
    rw [Formula.den, den_eq_flatPair h.1, den_eq_flatPair h.2, conj_flatPair]; rfl
  | .disj φ ψ, h => by
    rw [Formula.den, den_eq_flatPair h.1, den_eq_flatPair h.2, disj_flatPair]; rfl
  | .poss φ, h => by
    rw [Formula.den, den_eq_flatPair (φ := φ) h, map_poss_nec_flatPair]; rfl

/-- A state supports a classical formula exactly when the formula is true at each of its worlds
([aloni-anttila-yang-2024] Fact 2.8). -/
theorem support_iff_forall_realize (h : φ.IsClassical) :
    support M φ s ↔ ∀ w ∈ s, φ.Realize M w := by
  rw [support, den_eq_flatPair h]; rfl

theorem antiSupport_iff_forall_not_realize (h : φ.IsClassical) :
    antiSupport M φ s ↔ ∀ w ∈ s, ¬ φ.Realize M w := by
  rw [antiSupport, den_eq_flatPair h]; rfl

/-- Classical formulas are flat ([aloni-anttila-yang-2024] Fact 2.7). -/
theorem isFlat_support (h : φ.IsClassical) : IsFlat (φ.den M).pro := by
  rw [den_eq_flatPair h]; exact isFlat_flat _

theorem isFlat_support_poss (φ : Formula Atom) : IsFlat ((Formula.poss φ).den M).pro :=
  isFlat_flat _

end Bilateral
