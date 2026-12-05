/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Discourse.Commitment.Proposition

/-!
# Yamada (2012): Dynamic Logic of Propositional Commitments

Each agent has two kinds of commitment to a proposition, one incurred by asserting it and a weaker
one incurred by conceding it. A model has an accessibility relation for each agent and kind, the
one for conceding inside the one for asserting, and an agent is committed to a formula at a world
when the formula holds at every accessible world. The act of asserting `χ` removes from both of
the agent's relations the arrows to worlds where `χ` fails, and the act of conceding `χ` does so
for the conceded relation alone; `[assertᵢ χ]φ` holds where `φ` holds after the act. A formula is
`i`-free when `i`'s commitment modalities do not occur in it.

## Main definitions

* `Yamada2012.Kind`: the two kinds of commitment, ordered by strength.
* `Yamada2012.Formula`, `Yamada2012.Model`, `Yamada2012.Formula.realize`: the formulas with act
  modalities, the models, and the worlds of a model where a formula holds.
* `Yamada2012.Model.update`: the model after an act.
* `Yamada2012.translate`: the translation into the formulas without act modalities.
* `Yamada2012.Model.initial`: the initial stage of an argumentation game.
* `Yamada2012.Withdrawal.Formula`, `Yamada2012.Withdrawal.Formula.realize`,
  `Yamada2012.Withdrawal.stage`: the formulas with acts of withdrawing, the worlds where one holds
  after a history of acts, and the model at the stage a history leads to.

## Implementation notes

The two kinds of commitment are ordered with the asserted kind below the conceded kind, and an act
that incurs a commitment of one kind cuts the relations of that kind and of the kinds above it.
Asserting and conceding are then one act modality `Formula.after` and one update, indexed by the
kind, and a model's relations are antitone in the kind.

A model's worlds are not required to be nonempty, and the agents and atoms are arbitrary types.
The chapter defines `i`-freeness for formulas without act modalities; here it is defined for
every formula, and the results about `i`-free formulas are stated for every formula. The
translation is defined by recursion on the formula under the act modality, and satisfies the
chapter's clauses for an act under an act. The model in which an assertion fails to commit its
author is constructed here; the chapter states the restriction and cites the phenomenon.

A formula with acts of withdrawing is evaluated after a history of acts of asserting and
conceding, the latest first. The chapter evaluates after a sequence that may contain acts of
withdrawing and reduces it to such a history first; here an act of withdrawing is applied to the
history when its modality is evaluated, so only reduced histories arise. The truth definition and
the model at a stage are defined by mutual recursion on the total size of the formula and the
history, with the worlds, atoms and agents in one universe.

## TODO

* The proof systems and the two completeness theorems.
* Whether the logic with acts of withdrawing has a complete axiomatization.

## References

* [yamada-2012]
-/

@[expose] public section

namespace Yamada2012

open Commitment

/-- A commitment is incurred by asserting or by conceding. -/
inductive Kind
  | asserted
  | conceded
  deriving DecidableEq

namespace Kind

/-- The kinds of commitment ordered by strength, the asserted kind least: whoever has asserted a
proposition has conceded it. -/
instance : LE Kind := ⟨fun a k ↦ a = asserted ∨ k = conceded⟩

instance : DecidableLE Kind := fun a k ↦ inferInstanceAs (Decidable (a = asserted ∨ k = conceded))

instance : PartialOrder Kind where
  le_refl a := by cases a <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

@[simp] theorem asserted_le (k : Kind) : asserted ≤ k := .inl rfl

@[simp] theorem le_conceded (k : Kind) : k ≤ conceded := .inr rfl

@[simp] theorem not_conceded_le_asserted : ¬conceded ≤ asserted := by decide

end Kind

/-- The formulas of the dynamified logic, with atoms `P` and agents `I`. `cmt k i φ` is the
commitment modality `[a-cmt]ᵢφ` or `[c-cmt]ᵢφ`, and `after a i χ φ` is the act modality
`[assertᵢ χ]φ` or `[concedeᵢ χ]φ`, according to the kind. -/
inductive Formula (P I : Type*)
  | top
  | atom (p : P)
  | neg (φ : Formula P I)
  | and (φ ψ : Formula P I)
  | cmt (k : Kind) (i : I) (φ : Formula P I)
  | after (a : Kind) (i : I) (χ φ : Formula P I)

/-- A model has an accessibility for each agent and kind of commitment, smaller for a weaker
kind, so that an asserted commitment is a conceded one. -/
structure Model (W P I : Type*) where
  /-- The accessibility of `i`'s commitments of each kind. -/
  acc : I × Kind → SetRel W W
  acc_anti : ∀ i ⦃k k' : Kind⦄, k ≤ k' → acc (i, k') ⊆ acc (i, k)
  /-- The worlds where an atom holds. -/
  val : P → Set W

variable {W P I : Type*}

namespace Model

variable (M : Model W P I) (a : Kind) (i j : I) (k : Kind) (X Y : Set W)

/-- The model after `i` incurs a commitment of kind `a` to a content true at `X`, by asserting it
or by conceding it: `i`'s relations of kind `a` and weaker lose the arrows that leave `X`. -/
def update : Model W P I where
  acc p := {q | q ∈ M.acc p ∧ (p.1 = i → a ≤ p.2 → q.2 ∈ X)}
  acc_anti j _ _ h _ hq := ⟨M.acc_anti j h hq.1, fun e ha ↦ hq.2 e (ha.trans h)⟩
  val := M.val

variable {M a i j k X Y}

@[simp] theorem mem_update_acc {q : W × W} :
    q ∈ (M.update a i X).acc (j, k) ↔ q ∈ M.acc (j, k) ∧ (j = i → a ≤ k → q.2 ∈ X) := .rfl

@[simp] theorem update_val : (M.update a i X).val = M.val := rfl

theorem update_acc_self (h : a ≤ k) :
    (M.update a i X).acc (i, k) = perform M.acc (i, k) X (i, k) :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun hq _ ↦ hq rfl h, fun hq _ _ ↦ hq rfl⟩

theorem update_acc_of_not (h : ¬(j = i ∧ a ≤ k)) : (M.update a i X).acc (j, k) = M.acc (j, k) :=
  Set.ext fun _ ↦ ⟨And.left, fun hq ↦ ⟨hq, fun e ha ↦ (h ⟨e, ha⟩).elim⟩⟩

theorem update_acc_of_ne (h : j ≠ i) : (M.update a i X).acc (j, k) = M.acc (j, k) :=
  update_acc_of_not fun e ↦ h e.1

theorem committed_update_self (h : a ≤ k) :
    ((i, k) ⊢[(M.update a i X).acc] Y) = ((i, k) ⊢[M.acc] (Xᶜ ∪ Y)) := by
  rw [update_acc_self h]
  exact committed_perform

theorem committed_update_of_not (h : ¬(j = i ∧ a ≤ k)) :
    ((j, k) ⊢[(M.update a i X).acc] Y) = ((j, k) ⊢[M.acc] Y) := by
  rw [update_acc_of_not h]

theorem committed_update_of_ne (h : j ≠ i) :
    ((j, k) ⊢[(M.update a i X).acc] Y) = ((j, k) ⊢[M.acc] Y) := by
  rw [update_acc_of_ne h]

end Model

namespace Formula

/-- The worlds of a model where a formula holds. A commitment holds where every accessible world
satisfies its content, and an act modality evaluates its scope in the updated model. -/
def realize : Formula P I → Model W P I → Set W
  | top, _ => Set.univ
  | atom p, M => M.val p
  | neg φ, M => (φ.realize M)ᶜ
  | and φ ψ, M => φ.realize M ∩ ψ.realize M
  | cmt k i φ, M => ((i, k) ⊢[M.acc] (φ.realize M))
  | after a i χ φ, M => φ.realize (M.update a i (χ.realize M))

/-- Material implication. -/
def imp (φ ψ : Formula P I) : Formula P I := neg (and φ (neg ψ))

/-- A formula without act modalities, a formula of the static logic. -/
def Static : Formula P I → Prop
  | top | atom _ => True
  | neg φ => φ.Static
  | and φ ψ => φ.Static ∧ ψ.Static
  | cmt _ _ φ => φ.Static
  | after .. => False

/-- A formula is `i`-free when neither of `i`'s commitment modalities occurs in it. -/
def IsFree (i : I) : Formula P I → Prop
  | top | atom _ => True
  | neg φ => φ.IsFree i
  | and φ ψ => φ.IsFree i ∧ ψ.IsFree i
  | cmt _ j φ => j ≠ i ∧ φ.IsFree i
  | after _ _ χ φ => χ.IsFree i ∧ φ.IsFree i

end Formula

open Formula Model

variable {M : Model W P I} {i j : I} {a k : Kind} {χ φ ψ : Formula P I}

@[simp] theorem realize_top : (top : Formula P I).realize M = Set.univ := rfl

@[simp] theorem realize_atom (p : P) : (atom p : Formula P I).realize M = M.val p := rfl

@[simp] theorem realize_neg : (neg φ).realize M = (φ.realize M)ᶜ := rfl

@[simp] theorem realize_and : (and φ ψ).realize M = φ.realize M ∩ ψ.realize M := rfl

@[simp] theorem realize_cmt : (cmt k i φ).realize M = ((i, k) ⊢[M.acc] (φ.realize M)) := rfl

@[simp] theorem realize_after :
    (after a i χ φ).realize M = φ.realize (M.update a i (χ.realize M)) := rfl

@[simp] theorem realize_imp : (φ.imp ψ).realize M = (φ.realize M)ᶜ ∪ ψ.realize M := by
  simp [imp]

-- (Mix)
theorem realize_cmt_subset_of_le {k' : Kind} (h : k ≤ k') :
    (cmt k i φ).realize M ⊆ (cmt k' i φ).realize M :=
  SetRel.core_subset_core_left (M.acc_anti i h)

-- Proposition 1
theorem realize_cmt_subset (h : φ.realize M ⊆ ψ.realize M) :
    (cmt k i φ).realize M ⊆ (cmt k i ψ).realize M :=
  SetRel.core_subset_core h

theorem realize_cmt_and :
    (cmt k i (and φ ψ)).realize M = (cmt k i φ).realize M ∩ (cmt k i ψ).realize M :=
  SetRel.core_inter ..

/-! ### The reduction axioms -/

/-- After `i` asserts or concedes `χ`, `i` has a commitment of the kind incurred, or of a weaker
kind, to `ψ` where it had one to `χ` implying that `ψ` holds after the act: axioms (A6), (A8) and
(C7). -/
theorem realize_after_cmt_self (h : a ≤ k) :
    (after a i χ (cmt k i ψ)).realize M = (cmt k i (χ.imp (after a i χ ψ))).realize M := by
  simp only [realize_after, realize_cmt, realize_imp, committed_update_self h]

-- (A5), (A7), (C5), (C6)
theorem realize_after_cmt_of_not (h : ¬(j = i ∧ a ≤ k)) :
    (after a i χ (cmt k j ψ)).realize M = (cmt k j (after a i χ ψ)).realize M := by
  simp only [realize_after, realize_cmt, committed_update_of_not h]

/-! ### Formulas free of the agent's commitments -/

variable {X : Set W}

/-- Two models with the same valuation and the same relations for every agent other than `i` make
an `i`-free formula true at the same worlds. -/
theorem realize_congr_of_isFree {M' : Model W P I} (h : φ.IsFree i) (hval : M.val = M'.val)
    (hacc : ∀ j k, j ≠ i → M.acc (j, k) = M'.acc (j, k)) : φ.realize M = φ.realize M' := by
  induction φ generalizing M M' with
  | top => rfl
  | atom p => exact congrFun hval p
  | neg φ ih => simp only [realize_neg, ih h hval hacc]
  | and φ ψ ihφ ihψ => simp only [realize_and, ihφ h.1 hval hacc, ihψ h.2 hval hacc]
  | cmt k j φ ih => simp only [realize_cmt, ih h.2 hval hacc, hacc j k h.1]
  | after a j χ φ ihχ ihφ =>
    simp only [realize_after, ihχ h.1 hval hacc]
    exact ihφ h.2 hval fun j' k hj ↦ Set.ext fun _ ↦ by
      rw [mem_update_acc, mem_update_acc, hacc j' k hj]

-- Corollary 2
theorem realize_update_of_isFree (h : φ.IsFree i) : φ.realize (M.update a i X) = φ.realize M :=
  realize_congr_of_isFree h rfl fun _ _ hj ↦ update_acc_of_ne hj

-- Proposition 2
theorem realize_after_cmt_of_isFree (h : φ.IsFree i) (hak : a ≤ k) :
    (after a i φ (cmt k i φ)).realize M = Set.univ := by
  simp only [realize_after, realize_cmt, committed_update_self hak, realize_update_of_isFree h,
    Set.compl_union_self, SetRel.core_univ]

-- incompatible assertions by two agents commit each to their own
theorem realize_after_after_neg (hij : i ≠ j) (hi : φ.IsFree i) (hj : φ.IsFree j) :
    (after .asserted i φ (after .asserted j (neg φ)
      (and (cmt .asserted i φ) (cmt .asserted j (neg φ))))).realize M = Set.univ := by
  simp only [realize_after, realize_and, realize_cmt, realize_neg, committed_update_self le_rfl,
    committed_update_of_ne hij, realize_update_of_isFree hi, realize_update_of_isFree hj,
    compl_compl, Set.compl_union_self, Set.union_compl_self, SetRel.core_univ, Set.inter_self]

-- an agent who asserts a formula and its negation is committed to every formula
theorem realize_after_after_neg_cmt_self (h : φ.IsFree i) (hak : a ≤ k) :
    (after a i φ (after a i (neg φ) (cmt k i ψ))).realize M = Set.univ := by
  simp only [realize_after, realize_cmt, realize_neg, committed_update_self hak,
    realize_update_of_isFree h, compl_compl, ← Set.union_assoc, Set.compl_union_self,
    Set.univ_union, SetRel.core_univ]

/-- An assertion need not commit its author to its content: asserting "`p`, and I am not
committed to `p`" leaves the author uncommitted to it. -/
theorem exists_not_mem_realize_after_cmt :
    ∃ (M : Model Bool Unit Unit) (φ : Formula Unit Unit),
      true ∉ (after .asserted () φ (cmt .asserted () φ)).realize M := by
  let M : Model Bool Unit Unit := ⟨fun _ ↦ Set.univ, fun _ _ _ _ ↦ subset_rfl, fun _ ↦ {true}⟩
  let φ : Formula Unit Unit := and (atom ()) (neg (cmt .asserted () (atom ())))
  have hX : φ.realize M = {true} :=
    Set.ext fun w ↦ ⟨And.left, fun hw ↦ ⟨hw, fun hc ↦ Bool.false_ne_true (@hc false trivial)⟩⟩
  refine ⟨M, φ, fun h ↦ ?_⟩
  have h₁ : true ∈ (((), .asserted) ⊢[M.acc]
      ((φ.realize M)ᶜ ∪ φ.realize (M.update .asserted () (φ.realize M)))) :=
    committed_update_self le_rfl ▸ h
  rw [hX] at h₁
  have h₂ : true ∈ φ.realize (M.update .asserted () {true}) :=
    (@h₁ true trivial).resolve_left fun hn ↦ hn rfl
  have h₃ : true ∈ (((), .asserted) ⊢[(M.update .asserted () {true}).acc] {true}) := by
    rw [committed_update_self le_rfl, Set.compl_union_self, SetRel.core_univ]
    trivial
  exact h₂.2 h₃

/-! ### The translation into the static logic -/

section Translate

variable [DecidableEq I]

/-- The static equivalent of `[assertᵢ χ]ψ` or `[concedeᵢ χ]ψ` for a static `ψ`, pushing the act
through `ψ` by the reduction axioms. -/
def reduce (a : Kind) (i : I) (χ : Formula P I) : Formula P I → Formula P I
  | .neg ψ => .neg (reduce a i χ ψ)
  | .and ψ ψ' => .and (reduce a i χ ψ) (reduce a i χ ψ')
  | .cmt k j ψ =>
    if j = i ∧ a ≤ k then .cmt k j (χ.imp (reduce a i χ ψ)) else .cmt k j (reduce a i χ ψ)
  | ψ => ψ

/-- The translation of a formula into the static logic (Definition 8). -/
def translate : Formula P I → Formula P I
  | .top => .top
  | .atom p => .atom p
  | .neg φ => .neg (translate φ)
  | .and φ ψ => .and (translate φ) (translate ψ)
  | .cmt k i φ => .cmt k i (translate φ)
  | .after a i χ φ => reduce a i (translate χ) (translate φ)

theorem realize_reduce (hψ : ψ.Static) :
    (reduce a i χ ψ).realize M = ψ.realize (M.update a i (χ.realize M)) := by
  induction ψ with
  | top | atom => rfl
  | neg ψ ih => simp only [reduce, realize_neg, ih hψ]
  | and ψ ψ' ih ih' => simp only [reduce, realize_and, ih hψ.1, ih' hψ.2]
  | cmt k j ψ ih =>
    rw [reduce]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      simp only [realize_cmt, realize_imp, ih hψ, committed_update_self h]
    · simp only [realize_cmt, ih hψ, committed_update_of_not h]
  | after => exact hψ.elim

theorem static_reduce (hχ : χ.Static) (hψ : ψ.Static) : (reduce a i χ ψ).Static := by
  induction ψ with
  | top | atom => trivial
  | neg ψ ih => exact ih hψ
  | and ψ ψ' ih ih' => exact ⟨ih hψ.1, ih' hψ.2⟩
  | cmt k j ψ ih =>
    rw [reduce]
    split_ifs
    exacts [⟨hχ, ih hψ⟩, ih hψ]
  | after => exact hψ.elim

theorem static_translate (φ : Formula P I) : (translate φ).Static := by
  induction φ with
  | top | atom => trivial
  | neg φ ih => exact ih
  | and φ ψ ih ih' => exact ⟨ih, ih'⟩
  | cmt k i φ ih => exact ih
  | after a i χ φ ihχ ihφ => exact static_reduce ihχ ihφ

theorem translate_of_static (h : φ.Static) : translate φ = φ := by
  induction φ with
  | top | atom => rfl
  | neg φ ih => rw [translate, ih h]
  | and φ ψ ih ih' => rw [translate, ih h.1, ih' h.2]
  | cmt k i φ ih => rw [translate, ih h]
  | after => exact h.elim

@[simp] theorem translate_translate (φ : Formula P I) : translate (translate φ) = translate φ :=
  translate_of_static (static_translate φ)

-- the clauses of Definition 8 for an act under an act
theorem translate_after_translate (a : Kind) (i : I) (χ φ : Formula P I) :
    translate (after a i χ (translate φ)) = translate (after a i χ φ) := by
  rw [translate, translate_translate, translate]

/-- Every formula holds at the same worlds as its translation, which has no act modalities: the
dynamified logic is no more expressive than the static one. -/
theorem realize_translate (φ : Formula P I) (M : Model W P I) :
    (translate φ).realize M = φ.realize M := by
  induction φ generalizing M with
  | top | atom => rfl
  | neg φ ih => simp only [translate, realize_neg, ih]
  | and φ ψ ih ih' => simp only [translate, realize_and, ih, ih']
  | cmt k i φ ih => simp only [translate, realize_cmt, ih]
  | after a i χ φ ihχ ihφ =>
    rw [translate, realize_reduce (static_translate φ), ihχ, ihφ, realize_after]

end Translate

/-! ### The initial stage -/

variable (P I) in
/-- The initial stage of an argumentation game: the worlds are the sets of atoms, and each agent's
relations hold between any two worlds (Definition 13). -/
def Model.initial : Model (Set P) P I where
  acc _ := Set.univ
  acc_anti _ _ _ _ := subset_rfl
  val p := {w | p ∈ w}

-- at the initial stage an agent is committed to the formulas that hold at every world
theorem realize_cmt_initial :
    (cmt k i φ).realize (Model.initial P I) = {_w | φ.realize (Model.initial P I) = Set.univ} :=
  Set.ext fun _ ↦ ⟨fun h ↦ Set.eq_univ_of_forall fun _ ↦ h trivial, fun h _ _ ↦ h ▸ trivial⟩

-- at the initial stage nobody is committed to an atom or to its negation
theorem realize_initial_not_cmt_atom (p : P) :
    (and (neg (cmt k i (atom p))) (neg (cmt k i (neg (atom p))))).realize (Model.initial P I) =
      Set.univ :=
  Set.eq_univ_of_forall fun _ ↦
    ⟨fun h ↦ Set.notMem_empty p (@h ∅ trivial), fun h ↦ @h Set.univ trivial (Set.mem_univ p)⟩

/-! ### Acts of withdrawing -/

namespace Withdrawal

/-- The formulas of the logic with withdrawals: `withdraw a i χ φ` is `[↺assertᵢ χ]φ` or
`[↺concedeᵢ χ]φ`, according to the kind. -/
inductive Formula (P I : Type*)
  | top
  | atom (p : P)
  | neg (φ : Formula P I)
  | and (φ ψ : Formula P I)
  | cmt (k : Kind) (i : I) (φ : Formula P I)
  | after (a : Kind) (i : I) (χ φ : Formula P I)
  | withdraw (a : Kind) (i : I) (χ φ : Formula P I)
  deriving DecidableEq

/-- An act of asserting or conceding: its kind, its agent and its content. A history is a list
of acts, the latest first. -/
abbrev Act (P I : Type*) := Kind × I × Formula P I

namespace Formula

/-- The number of symbols of a formula, an act modality counting twice. -/
def size : Formula P I → ℕ
  | top | atom _ => 1
  | neg φ => φ.size + 1
  | and φ ψ => φ.size + ψ.size + 1
  | cmt _ _ φ => φ.size + 1
  | after _ _ χ φ => χ.size + φ.size + 2
  | withdraw _ _ χ φ => χ.size + φ.size + 1

/-- Material implication. -/
def imp (φ ψ : Formula P I) : Formula P I := neg (and φ (neg ψ))

/-- A formula without withdrawals as a formula of the logic with them. -/
def ofFormula : Yamada2012.Formula P I → Formula P I
  | .top => top
  | .atom p => atom p
  | .neg φ => neg (ofFormula φ)
  | .and φ ψ => and (ofFormula φ) (ofFormula ψ)
  | .cmt k i φ => cmt k i (ofFormula φ)
  | .after a i χ φ => after a i (ofFormula χ) (ofFormula φ)

end Formula

/-- The total size of the contents of a history. -/
def weight (σ : List (Act P I)) : ℕ := (σ.map fun π ↦ π.2.2.size + 1).sum

@[simp] theorem weight_nil : weight ([] : List (Act P I)) = 0 := rfl

@[simp] theorem weight_cons (π : Act P I) (σ : List (Act P I)) :
    weight (π :: σ) = π.2.2.size + 1 + weight σ := by
  simp [weight]

theorem weight_filter_le (p : Act P I → Bool) (σ : List (Act P I)) :
    weight (σ.filter p) ≤ weight σ := by
  induction σ with
  | nil => rfl
  | cons π σ ih =>
    rw [List.filter_cons]
    split_ifs
    · simpa using ih
    · exact ih.trans (by simp)

universe u

mutual

/-- The worlds of a model where a formula holds after a history of acts of asserting and
conceding. A commitment is evaluated in the model at that stage, an act of asserting or conceding
joins the history, and an act of withdrawing removes from it every act it withdraws
(Definition 12). -/
def Formula.realize {W P I : Type u} [DecidableEq P] [DecidableEq I] (M : Model W P I) :
    Formula P I → List (Act P I) → Set W
  | .top, _ => Set.univ
  | .atom p, _ => M.val p
  | .neg φ, σ => (φ.realize M σ)ᶜ
  | .and φ ψ, σ => φ.realize M σ ∩ ψ.realize M σ
  | .cmt k i φ, σ => ((i, k) ⊢[(stage M σ).acc] (φ.realize M σ))
  | .after a i χ φ, σ => φ.realize M ((a, i, χ) :: σ)
  | .withdraw a i χ φ, σ => φ.realize M (σ.filter (· ≠ (a, i, χ)))
termination_by φ σ => 2 * (φ.size + weight σ) + 1
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Formula.size]; omega)
    | (have := weight_filter_le (fun π : Act P I ↦ !decide (π = (a, i, χ))) σ
       simp only [Formula.size]; omega)

/-- The model at the stage a history leads to: each act updates the model at the stage before
it with its content as it holds there. -/
def stage {W P I : Type u} [DecidableEq P] [DecidableEq I] (M : Model W P I) :
    List (Act P I) → Model W P I
  | [] => M
  | (a, i, χ) :: σ => (stage M σ).update a i (χ.realize M σ)
termination_by σ => 2 * weight σ
decreasing_by
  simp_wf
  have : weight ((a, i, χ) :: σ) = χ.size + 1 + weight σ := weight_cons _ _
  omega

end

variable {W P I : Type u} [DecidableEq P] [DecidableEq I] {M : Model W P I}
  {σ : List (Act P I)} {a k : Kind} {i : I} {χ φ ψ : Formula P I}

namespace Formula

@[simp] theorem realize_top : (top : Formula P I).realize M σ = Set.univ := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_atom (p : P) : (atom p : Formula P I).realize M σ = M.val p := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_neg : (neg φ).realize M σ = (φ.realize M σ)ᶜ := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_and : (and φ ψ).realize M σ = φ.realize M σ ∩ ψ.realize M σ := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_cmt :
    (cmt k i φ).realize M σ = ((i, k) ⊢[(stage M σ).acc] (φ.realize M σ)) := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_after : (after a i χ φ).realize M σ = φ.realize M ((a, i, χ) :: σ) := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_withdraw :
    (withdraw a i χ φ).realize M σ = φ.realize M (σ.filter (· ≠ (a, i, χ))) := by
  rw [Withdrawal.Formula.realize]

@[simp] theorem realize_imp : (φ.imp ψ).realize M σ = (φ.realize M σ)ᶜ ∪ ψ.realize M σ := by
  simp [imp]

end Formula

open Formula

@[simp] theorem stage_nil : stage M ([] : List (Act P I)) = M := by
  rw [stage]

@[simp] theorem stage_cons :
    stage M ((a, i, χ) :: σ) = (stage M σ).update a i (χ.realize M σ) := by
  rw [stage]

@[simp] theorem stage_val (σ : List (Act P I)) : (stage M σ).val = M.val := by
  induction σ with
  | nil => rw [stage_nil]
  | cons π σ ih => rw [stage_cons, Model.update_val, ih]

-- a formula without withdrawals holds where it holds in the model at the stage the history leads to
theorem realize_ofFormula (φ : Yamada2012.Formula P I) (σ : List (Act P I)) :
    (ofFormula φ).realize M σ = φ.realize (stage M σ) := by
  induction φ generalizing σ with
  | top => simp [ofFormula]
  | atom p => simp [ofFormula]
  | neg φ ih => simp [ofFormula, ih]
  | and φ ψ ih ih' => simp [ofFormula, ih, ih']
  | cmt k i φ ih => simp [ofFormula, ih]
  | after a i χ φ ihχ ihφ => simp [ofFormula, ihφ, ihχ]

-- withdrawing an act just performed is withdrawing it
theorem realize_after_withdraw :
    (after a i χ (withdraw a i χ φ)).realize M σ = (withdraw a i χ φ).realize M σ := by
  simp

-- Proposition 3
theorem realize_withdraw_cmt_of_ne {p q : P} (h : q ≠ p) :
    (after .asserted i (atom q) (after .asserted i (imp (atom q) (atom p))
      (after .asserted i (atom p) (withdraw .asserted i (atom p)
        (cmt .asserted i (atom p)))))).realize M σ = Set.univ := by
  simp only [Withdrawal.Formula.realize_after, Withdrawal.Formula.realize_withdraw]
  rw [List.filter_cons_of_neg (by simp),
    List.filter_cons_of_pos (by simp [Withdrawal.Formula.imp]),
    List.filter_cons_of_pos (by simp [h])]
  simp only [Withdrawal.Formula.realize_cmt, stage_cons, Model.committed_update_self le_rfl,
    Withdrawal.Formula.realize_imp, Withdrawal.Formula.realize_atom]
  convert SetRel.core_univ
  ext w
  by_cases hq : w ∈ M.val q <;> by_cases hp : w ∈ M.val p <;> simp [hq, hp]

/-- No formula without withdrawals holds, in every model and after every history, exactly where
"after `i` withdraws the assertion of `p`, `i` is committed to `p`" holds. -/
theorem not_exists_realize_ofFormula_eq_withdraw :
    ¬∃ ψ : Yamada2012.Formula Unit Unit, ∀ (M : Model Bool Unit Unit) (σ : List (Act Unit Unit)),
      (ofFormula ψ).realize M σ =
        (withdraw .asserted () (atom ()) (cmt .asserted () (atom ()))).realize M σ := by
  rintro ⟨ψ, h⟩
  let M : Model Bool Unit Unit := ⟨fun _ ↦ Set.univ, fun _ _ _ _ ↦ subset_rfl, fun _ ↦ {true}⟩
  have e : stage M [(.asserted, (), atom ())] =
      stage M [(.asserted, (), and (atom ()) (atom ()))] := by
    simp
  have h₁ := h M [(.asserted, (), atom ())]
  rw [realize_ofFormula, e, ← realize_ofFormula, h M] at h₁
  simp only [realize_withdraw, ne_eq, decide_not, Prod.mk.injEq, reduceCtorEq, and_false,
    decide_false, Bool.not_false, List.filter_cons_of_pos, List.filter_nil, Formula.realize_cmt,
    stage_cons, stage_nil, Formula.realize_and, Formula.realize_atom, Std.le_refl,
    inf_of_le_left, decide_true, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
    List.filter_cons_of_neg] at h₁
  have h₂ : true ∈ (((), Kind.asserted) ⊢[(M.update .asserted () (M.val ())).acc] M.val ()) :=
    fun _ hv ↦ hv.2 rfl le_rfl
  rw [h₁] at h₂
  exact Bool.false_ne_true (@h₂ false trivial)

end Withdrawal

end Yamada2012
