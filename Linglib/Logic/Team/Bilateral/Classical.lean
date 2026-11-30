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
* `Bilateral.isIdeal_pro_den`: classical formulas are flat.

## Implementation notes

Truth at a world is defined for every formula, with `NE` true everywhere, and is used only of
classical ones.

## References

* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped Bilattice

namespace Bilateral

open Team ModalLogic

variable {W Atom : Type*}

/-- Truth of a formula at a world of a Kripke model. -/
def Formula.Realize (M : KripkeModel W Atom) : Formula Atom → W → Prop
  | .atom p, w => M.val p w
  | .bot, _ => False
  | .ne, _ => True
  | .neg φ, w => ¬ φ.Realize M w
  | .conj φ ψ, w => φ.Realize M w ∧ ψ.Realize M w
  | .disj φ ψ, w => φ.Realize M w ∨ ψ.Realize M w
  | .poss φ, w => ∃ v ∈ M.access w, φ.Realize M v

variable {M : KripkeModel W Atom} {φ ψ : Formula Atom} {s : Finset W} {w : W} {p : Atom}

@[simp] theorem realize_atom : (Formula.atom p).Realize M w ↔ M.val p w := .rfl

@[simp] theorem realize_bot : (Formula.bot : Formula Atom).Realize M w ↔ False := .rfl

@[simp] theorem realize_neg : (Formula.neg φ).Realize M w ↔ ¬ φ.Realize M w := .rfl

@[simp] theorem realize_conj :
    (Formula.conj φ ψ).Realize M w ↔ φ.Realize M w ∧ ψ.Realize M w := .rfl

@[simp] theorem realize_disj :
    (Formula.disj φ ψ).Realize M w ↔ φ.Realize M w ∨ ψ.Realize M w := .rfl

@[simp] theorem realize_poss :
    (Formula.poss φ).Realize M w ↔ ∃ v ∈ M.access w, φ.Realize M v := .rfl

/-- Possibility is the possibility modality of the accessibility relation. -/
theorem realize_poss_iff_diamond :
    (Formula.poss φ).Realize M w ↔ ◇[M.accessible] (φ.Realize M) w := .rfl

@[simp] theorem realize_nec : φ.nec.Realize M w ↔ ∀ v ∈ M.access w, φ.Realize M v := by
  simp [Formula.nec]

variable [DecidableEq W]

/-- The meaning of a classical formula is the flat pair of its truth: it is supported by the
states throughout which it is true and anti-supported by those throughout which it is false. -/
theorem den_eq_flatPair (h : φ.IsClassical) : φ.den M = flatPair (φ.Realize M) := by
  induction h with
  | atom _ => rfl
  | bot => exact flatPair_bot.symm
  | neg _ ih => exact (congrArg (·ᶜ) ih).trans (compl_flatPair _)
  | conj _ _ ih₁ ih₂ => exact (congrArg₂ Team.conj ih₁ ih₂).trans (conj_flatPair _ _)
  | disj _ _ ih₁ ih₂ => exact (congrArg₂ Team.disj ih₁ ih₂).trans (disj_flatPair _ _)
  | poss _ ih =>
    exact (congrArg (·.map (Team.poss M.access) (Team.nec M.access)) ih).trans
      (map_poss_nec_flatPair _ _)

/-- A state supports a classical formula exactly when the formula is true at each of its worlds
([aloni-anttila-yang-2024] Fact 2.8). -/
theorem support_iff_forall_realize (h : φ.IsClassical) :
    support M φ s ↔ ∀ w ∈ s, φ.Realize M w :=
  iff_of_eq (congrArg (s ∈ ·.pro) (den_eq_flatPair h))

theorem antiSupport_iff_forall_not_realize (h : φ.IsClassical) :
    antiSupport M φ s ↔ ∀ w ∈ s, ¬ φ.Realize M w :=
  iff_of_eq (congrArg (s ∈ ·.con) (den_eq_flatPair h))

/-- Classical formulas are flat ([aloni-anttila-yang-2024] Fact 2.7). -/
theorem isIdeal_pro_den (h : φ.IsClassical) : Order.IsIdeal (φ.den M).pro :=
  den_eq_flatPair (M := M) h ▸ isIdeal_flat _

/-- The possibility of any formula is flat. -/
theorem isIdeal_pro_den_poss (φ : Formula Atom) : Order.IsIdeal ((Formula.poss φ).den M).pro :=
  isIdeal_poss _ _

end Bilateral
