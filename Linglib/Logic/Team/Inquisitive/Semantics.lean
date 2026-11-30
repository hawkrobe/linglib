module

public import Linglib.Logic.Modal.Kripke
public import Linglib.Logic.Team.Modality
public import Linglib.Logic.Team.Inquisitive.Syntax
public import Linglib.Core.Order.UpperLower.CompleteLattice

/-!
# Support in inquisitive logic

Inquisitive logic interprets formulas by support at information states, finite sets of worlds, and
not by truth at worlds, so that questions and statements share one language: the inquisitive
disjunction `φ \\/ ψ` is supported by a state that supports either disjunct. The modalities are
interpreted over a model that relates each world to a set of states. Support is persistent, so the
states supporting a formula form a lower set, and the empty state supports every formula.

## Main definitions

* `Inquisitive.Model`: a valuation and a map from worlds to sets of information states.
* `Inquisitive.support`: the lower set of states supporting a formula.

## Main results

* `Inquisitive.support_eq_of_isModalFree`: the support of a modal-free formula depends only on
  the valuation.
* `Inquisitive.empty_mem_support`: the empty state supports every formula.

## Implementation notes

States are finite sets of worlds, as teams are in the other team logics, so that support is
decidable. The states related to a world need not form a downward-closed set, since, as Ciardelli
notes after Meißner and Otto, dropping this requirement yields the same logic.

## References

* [I. Ciardelli, *Inquisitive Logic: Consequence and Inference in the Realm of Questions*
  (2022)][ciardelli-2022]
* [I. Ciardelli, *Modalities in the realm of questions: Axiomatizing inquisitive epistemic
  logic* (2014)][ciardelli-2014]
* [I. Ciardelli and F. Roelofsen, *Inquisitive dynamic epistemic logic*
  (2015)][ciardelli-roelofsen-2015]
-/

@[expose] public section

namespace Inquisitive

variable {W Atom : Type*}

/-! ### Models (§8.3) -/

/-- An inquisitive model has a valuation and relates each world `w` to a set `Σ(w)` of
information states, under the epistemic reading the states in which the agent's issues are
settled. -/
structure Model (W Atom : Type*) where
  /-- `inq w` is the set `Σ(w)` of states related to `w`. -/
  inq : W → Finset (Finset W)
  /-- `val p w` says that the atom `p` is true at the world `w`. -/
  val : Atom → W → Prop

namespace Model

variable [DecidableEq W] (M : Model W Atom)

/-- The induced accessibility `σ(w) = ⋃ Σ(w)`, the agent's epistemic state at `w`. -/
def access (w : W) : Finset W := (M.inq w).sup id

@[simp] theorem mem_access {w v : W} : v ∈ M.access w ↔ ∃ t ∈ M.inq w, v ∈ t := by
  simp [access]

theorem subset_access {w : W} {t : Finset W} (ht : t ∈ M.inq w) : t ⊆ M.access w :=
  Finset.le_sup (f := id) ht

end Model

/-- A Kripke model as the inquisitive modal model relating each world to the single state `R[w]`
of its successors. -/
def _root_.ModalLogic.KripkeModel.toInquisitive (M : ModalLogic.KripkeModel W Atom) :
    Model W Atom :=
  ⟨fun w ↦ {M.access w}, M.val⟩

@[simp] theorem _root_.ModalLogic.KripkeModel.access_toInquisitive [DecidableEq W]
    (M : ModalLogic.KripkeModel W Atom) (w : W) : M.toInquisitive.access w = M.access w :=
  Finset.sup_singleton

/-! ### Support (Definitions 3.1.3 and 3.2.3; §8.2, §8.3) -/

variable [DecidableEq W]

/-- The **support set** of `φ` in `M` is the set of information states that settle it. Support is
persistent (Proposition 3.3.1), so the support set is a lower set of states, and conjunction,
implication and inquisitive disjunction are the operations `⊓`, `⇨`, `⊔` of the Heyting algebra
of lower sets ([ciardelli-groenendijk-roelofsen-2018]); `⊥` is supported by the empty state
alone. -/
def support (M : Model W Atom) : Formula Atom → LowerSet (Finset W)
  | .atom p => ⟨Team.flat (M.val p), Team.isLowerSet_flat _⟩
  | .bot => LowerSet.Iic ∅
  | .conj φ ψ => support M φ ⊓ support M ψ
  | .impl φ ψ => support M φ ⇨ support M ψ
  | .inqDisj φ ψ => support M φ ⊔ support M ψ
  | .nec φ => ⟨Team.nec M.access (support M φ : Set (Finset W)), Team.isLowerSet_flat _⟩
  | .ent φ => ⟨Team.flat fun w ↦ ∀ t ∈ M.inq w, t ∈ support M φ, Team.isLowerSet_flat _⟩

variable (M : Model W Atom) (φ ψ : Formula Atom) (s : Finset W) (w : W)

@[simp] theorem mem_support_atom (p : Atom) :
    s ∈ support M (.atom p) ↔ ∀ w ∈ s, M.val p w := Iff.rfl

@[simp] theorem mem_support_bot : s ∈ support M (.bot : Formula Atom) ↔ s = ∅ :=
  LowerSet.mem_Iic_iff.trans Finset.subset_empty

@[simp] theorem mem_support_conj :
    s ∈ support M (.conj φ ψ) ↔ s ∈ support M φ ∧ s ∈ support M ψ := Iff.rfl

@[simp] theorem mem_support_impl :
    s ∈ support M (.impl φ ψ) ↔ ∀ t ⊆ s, t ∈ support M φ → t ∈ support M ψ :=
  LowerSet.mem_himp

@[simp] theorem mem_support_inqDisj :
    s ∈ support M (.inqDisj φ ψ) ↔ s ∈ support M φ ∨ s ∈ support M ψ := Iff.rfl

@[simp] theorem mem_support_nec :
    s ∈ support M (.nec φ) ↔ ∀ w ∈ s, M.access w ∈ support M φ := Iff.rfl

@[simp] theorem mem_support_ent :
    s ∈ support M (.ent φ) ↔ ∀ w ∈ s, ∀ t ∈ M.inq w, t ∈ support M φ := Iff.rfl

/-- Support at a finite state is decidable, by structural recursion. -/
instance decidableMemSupport [DecidableRel M.val] :
    (φ : Formula Atom) → (s : Finset W) → Decidable (s ∈ support M φ)
  | .atom p, s => decidable_of_iff _ (mem_support_atom M s p).symm
  | .bot, s => decidable_of_iff _ (mem_support_bot M s).symm
  | .conj φ ψ, s =>
    have := decidableMemSupport φ s; have := decidableMemSupport ψ s
    decidable_of_iff _ (mem_support_conj M φ ψ s).symm
  | .impl φ ψ, s =>
    have := decidableMemSupport φ; have := decidableMemSupport ψ
    decidable_of_iff _ (mem_support_impl M φ ψ s).symm
  | .inqDisj φ ψ, s =>
    have := decidableMemSupport φ s; have := decidableMemSupport ψ s
    decidable_of_iff _ (mem_support_inqDisj M φ ψ s).symm
  | .nec φ, s =>
    have := decidableMemSupport φ
    decidable_of_iff _ (mem_support_nec M φ s).symm
  | .ent φ, s =>
    have := decidableMemSupport φ
    decidable_of_iff _ (mem_support_ent M φ s).symm

/-- The support of a modal-free formula depends only on the valuation. -/
theorem support_eq_of_isModalFree {M M' : Model W Atom} (hval : M.val = M'.val) :
    ∀ {φ : Formula Atom}, φ.IsModalFree → support M φ = support M' φ
  | .atom p, _ => by simp only [support, hval]
  | .bot, _ => rfl
  | .conj φ ψ, h => by
    simp only [support, support_eq_of_isModalFree hval h.1, support_eq_of_isModalFree hval h.2]
  | .impl φ ψ, h => by
    simp only [support, support_eq_of_isModalFree hval h.1, support_eq_of_isModalFree hval h.2]
  | .inqDisj φ ψ, h => by
    simp only [support, support_eq_of_isModalFree hval h.1, support_eq_of_isModalFree hval h.2]
  | .nec _, h => h.elim
  | .ent _, h => h.elim

/-! ### The empty state (Proposition 3.3.1) -/

/-- By **the empty state property**, the inconsistent state supports every formula. -/
theorem empty_mem_support : ∅ ∈ support M φ := by
  induction φ with
  | atom p => exact Team.empty_mem_flat _
  | bot => exact (mem_support_bot M ∅).2 rfl
  | conj φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | impl φ ψ _ ihψ =>
    exact (mem_support_impl M φ ψ ∅).2 fun t ht _ ↦ Finset.subset_empty.1 ht ▸ ihψ
  | inqDisj φ ψ ihφ _ => exact Or.inl ihφ
  | nec φ _ => exact Team.empty_mem_flat _
  | ent φ _ => exact Team.empty_mem_flat _

/-! ### Truth (Proposition 3.1.7) -/

/-- A state supports `¬φ` iff it rules `φ` out, no consistent substate supporting `φ`
(Proposition 3.1.6). -/
theorem mem_support_neg : s ∈ support M φ.neg ↔ ∀ t ⊆ s, t ∈ support M φ → t = ∅ := by
  simp [Formula.neg]

theorem singleton_mem_support_impl :
    {w} ∈ support M (.impl φ ψ) ↔ ({w} ∈ support M φ → {w} ∈ support M ψ) := by
  rw [mem_support_impl]
  refine ⟨fun h ↦ h _ subset_rfl, fun h t ht hφ ↦ ?_⟩
  rcases Finset.subset_singleton_iff.1 ht with rfl | rfl
  · exact empty_mem_support M ψ
  · exact h hφ

theorem singleton_mem_support_neg : {w} ∈ support M φ.neg ↔ {w} ∉ support M φ := by
  simp only [Formula.neg, singleton_mem_support_impl, mem_support_bot, Finset.singleton_ne_empty,
    imp_false]

theorem singleton_mem_support_disj :
    {w} ∈ support M (φ.disj ψ) ↔ {w} ∈ support M φ ∨ {w} ∈ support M ψ := by
  simp only [Formula.disj, singleton_mem_support_neg, mem_support_conj, not_and_or, not_not]

end Inquisitive
