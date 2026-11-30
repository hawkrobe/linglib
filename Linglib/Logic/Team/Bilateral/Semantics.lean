module

public import Linglib.Logic.Modal.Kripke
public import Linglib.Logic.Team.Bilateral.Basic
public import Linglib.Logic.Team.Bilateral.Syntax

/-!
# Support and anti-support in bilateral state-based modal logic

A formula of BSML is supported or anti-supported at a state, a finite set of worlds of a Kripke
model. Its meaning is the pair of the states that support it and the states that anti-support it,
and negation swaps the two. A disjunction is supported by a state that splits into a part
supporting each disjunct, and `◇φ` by a state each of whose worlds accesses a non-empty state
supporting `φ`.

## Main definitions

* `Bilateral.Formula.den`: the pair of the supporting and the anti-supporting states.
* `Bilateral.support`, `Bilateral.antiSupport`: its two coordinates at a state.

## Main results

* `Bilateral.supClosed_den`: support and anti-support are union closed.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped SetFamily Bilattice

namespace Bilateral

open Team ModalLogic

variable {W Atom : Type*} [DecidableEq W]

/-- The meaning of a formula in a Kripke model is the pair of the states that support it and the
states that anti-support it ([aloni-anttila-yang-2024] Definition 2.3). -/
def Formula.den (M : KripkeModel W Atom) : Formula Atom → TeamProperty W ⊙ TeamProperty W
  | .atom p => flatPair (M.val p)
  | .bot => .mk {∅} Set.univ
  | .ne => .mk Team.ne {∅}
  | .neg φ => (φ.den M)ᶜ
  | .conj φ ψ => Team.conj (φ.den M) (ψ.den M)
  | .disj φ ψ => Team.disj (φ.den M) (ψ.den M)
  | .poss φ => (φ.den M).map (Team.poss M.access) (Team.nec M.access)

/-- A state supports `φ` when it is in the support coordinate of the meaning of `φ`. -/
abbrev support (M : KripkeModel W Atom) (φ : Formula Atom) (s : Finset W) : Prop :=
  s ∈ (φ.den M).pro

/-- A state anti-supports `φ` when it is in the anti-support coordinate of the meaning of `φ`. -/
abbrev antiSupport (M : KripkeModel W Atom) (φ : Formula Atom) (s : Finset W) : Prop :=
  s ∈ (φ.den M).con

variable {M : KripkeModel W Atom} {φ ψ : Formula Atom} {s : Finset W}

@[simp] theorem support_neg : support M (.neg φ) s ↔ antiSupport M φ s := .rfl

@[simp] theorem antiSupport_neg : antiSupport M (.neg φ) s ↔ support M φ s := .rfl

@[simp] theorem support_conj : support M (.conj φ ψ) s ↔ support M φ s ∧ support M ψ s := .rfl

@[simp] theorem antiSupport_disj :
    antiSupport M (.disj φ ψ) s ↔ antiSupport M φ s ∧ antiSupport M ψ s := .rfl

theorem support_poss_iff :
    support M (.poss φ) s ↔ ∀ w ∈ s, ∃ t ⊆ M.access w, t.Nonempty ∧ support M φ t :=
  mem_poss

theorem antiSupport_poss_iff :
    antiSupport M (.poss φ) s ↔ ∀ w ∈ s, antiSupport M φ (M.access w) := .rfl

theorem support_nec_iff : support M φ.nec s ↔ ∀ w ∈ s, support M φ (M.access w) := .rfl

theorem antiSupport_nec_iff :
    antiSupport M φ.nec s ↔ ∀ w ∈ s, ∃ t ⊆ M.access w, t.Nonempty ∧ antiSupport M φ t :=
  mem_poss

/-- Only the empty state anti-supports `NE`, so `φ ∧ NE` is anti-supported where `φ` is. -/
theorem antiSupport_conj_ne : antiSupport M (.conj φ .ne) s ↔ antiSupport M φ s where
  mp := fun ⟨_, h, _, h₂, hu⟩ ↦ by
    obtain rfl : _ = (∅ : Finset W) := h₂
    simpa [← hu] using h
  mpr h := ⟨s, h, ∅, rfl, sup_bot_eq s⟩

/-- Support and anti-support are union closed ([aloni-anttila-yang-2024] Fact 2.7). -/
theorem supClosed_den (M : KripkeModel W Atom) :
    ∀ φ : Formula Atom, SupClosed (φ.den M).pro ∧ SupClosed (φ.den M).con
  | .atom _ => ⟨supClosed_flat _, supClosed_flat _⟩
  | .bot => ⟨supClosed_singleton, supClosed_univ⟩
  | .ne => ⟨supClosed_ne, supClosed_singleton⟩
  | .neg φ => (supClosed_den M φ).symm
  | .conj φ ψ => ⟨(supClosed_den M φ).1.inter (supClosed_den M ψ).1,
      (supClosed_den M φ).2.sups (supClosed_den M ψ).2⟩
  | .disj φ ψ => ⟨(supClosed_den M φ).1.sups (supClosed_den M ψ).1,
      (supClosed_den M φ).2.inter (supClosed_den M ψ).2⟩
  | .poss _ => ⟨supClosed_flat _, supClosed_flat _⟩

end Bilateral
