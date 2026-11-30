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

* `Bilateral.supClosed_pro_den`, `Bilateral.supClosed_con_den`: support and anti-support are union
  closed.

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
  | .ne => .mk {∅}ᶜ {∅}
  | .neg φ => (φ.den M)ᶜ
  | .conj φ ψ => Team.conj (φ.den M) (ψ.den M)
  | .disj φ ψ => Team.disj (φ.den M) (ψ.den M)
  | .poss φ => (φ.den M).map (Team.poss M.access) (Team.nec M.access)

/-- A state supports `φ` when it is in the support coordinate of the meaning of `φ`. -/
def support (M : KripkeModel W Atom) (φ : Formula Atom) (s : Finset W) : Prop :=
  s ∈ (φ.den M).pro

/-- A state anti-supports `φ` when it is in the anti-support coordinate of the meaning of `φ`. -/
def antiSupport (M : KripkeModel W Atom) (φ : Formula Atom) (s : Finset W) : Prop :=
  s ∈ (φ.den M).con

variable {M : KripkeModel W Atom} {φ ψ : Formula Atom} {s : Finset W} {p : Atom}

theorem support_iff_mem : support M φ s ↔ s ∈ (φ.den M).pro := .rfl

theorem antiSupport_iff_mem : antiSupport M φ s ↔ s ∈ (φ.den M).con := .rfl

@[simp] theorem support_atom : support M (.atom p) s ↔ ∀ w ∈ s, M.val p w := .rfl

@[simp] theorem antiSupport_atom : antiSupport M (.atom p) s ↔ ∀ w ∈ s, ¬ M.val p w := .rfl

@[simp] theorem support_bot : support M (.bot : Formula Atom) s ↔ s = ∅ := .rfl

@[simp] theorem antiSupport_bot : antiSupport M (.bot : Formula Atom) s := trivial

@[simp] theorem support_ne : support M (.ne : Formula Atom) s ↔ s.Nonempty :=
  Finset.nonempty_iff_ne_empty.symm

@[simp] theorem antiSupport_ne : antiSupport M (.ne : Formula Atom) s ↔ s = ∅ := .rfl

@[simp] theorem support_neg : support M (.neg φ) s ↔ antiSupport M φ s := .rfl

@[simp] theorem antiSupport_neg : antiSupport M (.neg φ) s ↔ support M φ s := .rfl

@[simp] theorem support_conj : support M (.conj φ ψ) s ↔ support M φ s ∧ support M ψ s := .rfl

theorem antiSupport_conj :
    antiSupport M (.conj φ ψ) s ↔ ∃ t, antiSupport M φ t ∧ ∃ u, antiSupport M ψ u ∧ t ∪ u = s :=
  Set.mem_sups

theorem support_disj :
    support M (.disj φ ψ) s ↔ ∃ t, support M φ t ∧ ∃ u, support M ψ u ∧ t ∪ u = s :=
  Set.mem_sups

@[simp] theorem antiSupport_disj :
    antiSupport M (.disj φ ψ) s ↔ antiSupport M φ s ∧ antiSupport M ψ s := .rfl

@[simp] theorem support_poss :
    support M (.poss φ) s ↔ ∀ w ∈ s, ∃ t ⊆ M.access w, t.Nonempty ∧ support M φ t :=
  mem_poss

@[simp] theorem antiSupport_poss :
    antiSupport M (.poss φ) s ↔ ∀ w ∈ s, antiSupport M φ (M.access w) := .rfl

@[simp] theorem support_nec : support M φ.nec s ↔ ∀ w ∈ s, support M φ (M.access w) := .rfl

@[simp] theorem antiSupport_nec :
    antiSupport M φ.nec s ↔ ∀ w ∈ s, ∃ t ⊆ M.access w, t.Nonempty ∧ antiSupport M φ t :=
  mem_poss

/-- Only the empty state anti-supports `NE`, so `φ ∧ NE` is anti-supported where `φ` is. -/
theorem antiSupport_conj_ne : antiSupport M (.conj φ .ne) s ↔ antiSupport M φ s where
  mp := fun ⟨t, h, _, h₂, hu⟩ ↦ by
    obtain rfl : _ = (∅ : Finset W) := h₂
    exact (by simpa using hu : t = s) ▸ h
  mpr h := ⟨s, h, ∅, rfl, sup_bot_eq s⟩

private theorem supClosed_den (M : KripkeModel W Atom) (φ : Formula Atom) :
    SupClosed (φ.den M).pro ∧ SupClosed (φ.den M).con := by
  induction φ with
  | atom _ => exact ⟨supClosed_flat _, supClosed_flat _⟩
  | bot => exact ⟨supClosed_singleton, supClosed_univ⟩
  | ne => exact ⟨isUpperSet_compl_empty.supClosed, supClosed_singleton⟩
  | neg _ ih => exact ih.symm
  | conj _ _ ih₁ ih₂ => exact ⟨ih₁.1.inter ih₂.1, ih₁.2.sups ih₂.2⟩
  | disj _ _ ih₁ ih₂ => exact ⟨ih₁.1.sups ih₂.1, ih₁.2.inter ih₂.2⟩
  | poss _ _ => exact ⟨supClosed_poss _ _, supClosed_nec _ _⟩

/-- Support is union closed ([aloni-anttila-yang-2024] Fact 2.7). -/
theorem supClosed_pro_den (M : KripkeModel W Atom) (φ : Formula Atom) :
    SupClosed (φ.den M).pro :=
  (supClosed_den M φ).1

/-- Anti-support is union closed. -/
theorem supClosed_con_den (M : KripkeModel W Atom) (φ : Formula Atom) :
    SupClosed (φ.den M).con :=
  (supClosed_den M φ).2

end Bilateral
