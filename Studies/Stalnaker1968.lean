module

public import Linglib.Semantics.Conditionals.SelectionFunction
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Stalnaker (1968): A Theory of Conditionals

A conditional *if A, B* is true at a world when `B` is true at the world a selection function
picks for `A` there: a world where `A` holds, the base world itself when `A` holds there, and an
absurd world, where every sentence is true, only when no world possible relative to the base world
verifies `A`. Under a centered similarity ordering that is linear and well-founded, the closest
accessible antecedent-world is such a selection. The selections at a world linearly order the
worlds selected there, the base world first, and each antecedent selects the first of its selected
worlds. The logic C2 adds a conditional connective, the corner `>`, to classical propositional
logic and defines necessity `□A` as `¬A > A`; its theorems are valid, and the corner is not
transitive and validates neither strengthening of the antecedent nor contraposition.

## Main definitions

* `Stalnaker1968.IsSelectionFunction`: the four conditions on a selection function for a model
  structure.
* `Stalnaker1968.selected`: the worlds selected at a world.
* `Stalnaker1968.Prior`: the priority among worlds that the selections at a world establish.
* `Stalnaker1968.Formula`, `Stalnaker1968.Provable`, `Stalnaker1968.Valid`: the formulas, the
  theorems and the valid formulas of C2.

## Implementation notes

The value of a selection function is a set of worlds with at most one member, the empty set
standing for the absurd world, so that a conditional whose antecedent selects the absurd world is
vacuously true. A world is prior to every world of an antecedent that selects it, whether or not
that world is possible relative to the base world.

## TODO

The completeness of C2, proved by Stalnaker and Thomason.

## References

* [stalnaker-1968]
* [stalnaker-thomason-1970]
-/

@[expose] public section

namespace Stalnaker1968

open Conditional

universe u

variable {W : Type*} {R : W → Set W} {D : W → Set W → Set W} {w v : W} {p : Set W}

/-! ### Selection functions -/

/-- A selection function for a model structure with relative possibility `R` (§II), its value for
an antecedent at a base world read as a domain: the selected world, or no world when the absurd
world is selected. -/
structure IsSelectionFunction (R : W → Set W) (D : W → Set W → Set W) : Prop where
  /-- Every world is possible relative to itself. -/
  refl : ∀ w, w ∈ R w
  /-- At most one world is selected. -/
  subsingleton : ∀ w A, (D w A).Subsingleton
  /-- Condition (1): the antecedent holds at the selected world. -/
  subset : ∀ w A, D w A ⊆ A
  /-- Condition (2): the absurd world is selected only when no world possible relative to the
  base world verifies the antecedent. -/
  absurdity : ∀ w A, D w A = ∅ → R w ∩ A = ∅
  /-- Condition (3): an antecedent true at the base world selects the base world. -/
  centering : ∀ w A, w ∈ A → D w A = {w}
  /-- Condition (4): antecedents each true at the world selected for the other select the same
  world. -/
  cso : ∀ w A B, D w B ⊆ A → D w A ⊆ B → D w A = D w B

-- The closest accessible antecedent-world is a selection function when a centered total ordering
-- gives every antecedent true at an accessible world exactly one closest accessible such world.
theorem isSelectionFunction_minimals {ord : W → Preorder W} (hR : ∀ w, w ∈ R w)
    [IsCentered ord] [∀ w, Std.Total (ord w).le]
    (h : ∀ w, StalnakerAssumption R ord w) :
    IsSelectionFunction R fun w A ↦ (ord w).minimals (R w ∩ A) where
  refl := hR
  subsingleton w A x hx _ hy :=
    let ⟨v, hv⟩ := h w A ⟨x, hx.1⟩
    Set.subsingleton_singleton (a := v) (hv ▸ hx) (hv ▸ hy)
  subset w _ := ((ord w).minimals_subset _).trans Set.inter_subset_right
  absurdity w A hA := Set.not_nonempty_iff_eq_empty.1 fun hne ↦
    let ⟨v, hv⟩ := h w A hne
    Set.singleton_ne_empty v (hv ▸ hA)
  centering w _ h := minimals_eq_singleton ⟨hR w, h⟩
  cso w A B h₁ h₂ := Preorder.minimals_eq_of_subset_of_subset
    (fun hne ↦ (h w A hne).elim fun v hv ↦ ⟨v, hv ▸ rfl⟩)
    (fun hne ↦ (h w B hne).elim fun v hv ↦ ⟨v, hv ▸ rfl⟩)
    (Set.subset_inter (((ord w).minimals_subset _).trans Set.inter_subset_left) h₂)
    (Set.subset_inter (((ord w).minimals_subset _).trans Set.inter_subset_left) h₁)

/-- Under Stalnaker's assumption, a centered similarity ordering that is linear and well-founded,
the closest accessible antecedent-world is a selection function. -/
theorem isSelectionFunction_minimals_of_wellFounded {ord : W → Preorder W} (hR : ∀ w, w ∈ R w)
    [IsCentered ord] [∀ w, Std.Total (ord w).le] [∀ w, Std.Antisymm (ord w).le]
    (hwf : ∀ w, WellFounded (ord w).lt) :
    IsSelectionFunction R fun w A ↦ (ord w).minimals (R w ∩ A) :=
  isSelectionFunction_minimals hR fun w _ hA ↦
    Set.exists_eq_singleton_iff_nonempty_subsingleton.2
      ⟨(Preorder.minimals_nonempty_iff (hwf w)).2 hA, Preorder.minimals_subsingleton⟩

theorem isSelectionFunction_domain {s : SelectionFunction W} (hs : s.IsCSO) :
    IsSelectionFunction (fun _ ↦ Set.univ) s.domain := by
  have (w : W) : Std.Total (hs.linearOrder w).toPreorder.le := ⟨@le_total W (hs.linearOrder w)⟩
  have (w : W) : Std.Antisymm (hs.linearOrder w).toPreorder.le :=
    ⟨@le_antisymm W (hs.linearOrder w).toPartialOrder⟩
  have := hs.isCentered
  have h := isSelectionFunction_minimals_of_wellFounded (R := fun _ ↦ Set.univ) (fun _ ↦ trivial)
    hs.wellFounded
  have hD : (fun w A ↦ (hs.linearOrder w).toPreorder.minimals (Set.univ ∩ A)) = s.domain := by
    funext w A
    rw [Set.univ_inter, hs.minimals_eq_domain]
  exact hD ▸ h

/-! ### Selected worlds -/

/-- The worlds selected at `w`, each for some antecedent. -/
def selected (D : W → Set W → Set W) (w : W) : Set W := ⋃ A, D w A

theorem mem_selected : v ∈ selected D w ↔ ∃ A, v ∈ D w A := Set.mem_iUnion

/-! ### Priority

A selection establishes an ordering of the worlds it selects (fn. 8): selecting `v` for an
antecedent makes `v` prior to every world of the antecedent. When each domain is a set of
antecedent-worlds with at most one member, condition (4) says that priority is antisymmetric, and
priority is then a total ordering of the selected worlds. -/

section Priority

variable {A : Set W} {u x : W}

/-- `v` is prior to `u` at `w` when some antecedent true at `u` has the domain `{v}`. -/
def Prior (D : W → Set W → Set W) (w v u : W) : Prop := ∃ A, D w A = {v} ∧ u ∈ A

theorem Prior.of_mem (hD : (D w A).Subsingleton) (hv : v ∈ D w A) (hu : u ∈ A) :
    Prior D w v u :=
  ⟨A, hD.eq_singleton_of_mem hv, hu⟩

section CSO

variable (hcso : ∀ A B, D w B ⊆ A → D w A ⊆ B → D w A = D w B)
include hcso

theorem Prior.antisymm (h : Prior D w v u) (h' : Prior D w u v) : v = u := by
  obtain ⟨A, hA, huA⟩ := h
  obtain ⟨B, hB, hvB⟩ := h'
  have := hcso A B (by simpa [hB] using huA) (by simpa [hA] using hvB)
  rwa [hA, hB, Set.singleton_eq_singleton_iff] at this

theorem Prior.nonempty (h : Prior D w v u) (hv : v ∈ A) : (D w A).Nonempty := by
  obtain ⟨B, hB, -⟩ := h
  refine Set.nonempty_iff_ne_empty.2 fun hA ↦ ?_
  have := hcso A B (by simpa [hB] using hv) (by simp [hA])
  simp [hA, hB] at this

variable (hss : ∀ A, (D w A).Subsingleton) (hsub : ∀ A, D w A ⊆ A)
include hss hsub

theorem Prior.trans (h : Prior D w v u) (h' : Prior D w u x) : Prior D w v x := by
  obtain ⟨y, hy⟩ := h.nonempty hcso (A := {v, u, x}) (by simp)
  have hle : ∀ z ∈ ({v, u, x} : Set W), Prior D w y z := fun _ hz ↦ .of_mem (hss _) hy hz
  rcases hsub _ hy with rfl | rfl | rfl
  · exact hle x (by simp)
  · exact (Prior.antisymm hcso h (hle v (by simp))) ▸ h'
  · exact (Prior.antisymm hcso h' (hle u (by simp))) ▸ h

theorem Prior.total (hv : Prior D w v v) : Prior D w v u ∨ Prior D w u v := by
  obtain ⟨y, hy⟩ := hv.nonempty hcso (A := {v, u}) (by simp)
  rcases hsub _ hy with rfl | rfl
  exacts [.inl (.of_mem (hss _) hy (by simp)), .inr (.of_mem (hss _) hy (by simp))]

end CSO

end Priority

namespace IsSelectionFunction

variable (hM : IsSelectionFunction R D)
include hM

theorem prior_self_iff : Prior D w v v ↔ v ∈ selected D w :=
  ⟨fun ⟨A, hA, _⟩ ↦ mem_selected.2 ⟨A, by rw [hA]; rfl⟩, fun h ↦
    let ⟨A, hA⟩ := mem_selected.1 h
    .of_mem (hM.subsingleton w A) hA (hM.subset w A hA)⟩

/-- Conditions (3) and (4) make priority a total ordering of the selected worlds (§II). -/
theorem isLinearOrder_prior (w : W) : IsLinearOrder (selected D w) (Prior D w · ·) where
  refl v := hM.prior_self_iff.2 v.2
  trans _ _ _ := Prior.trans (hM.cso w) (hM.subsingleton w) (hM.subset w)
  antisymm _ _ h h' := Subtype.ext (Prior.antisymm (hM.cso w) h h')
  total v _ := Prior.total (hM.cso w) (hM.subsingleton w) (hM.subset w) (hM.prior_self_iff.2 v.2)

-- The world selected for an antecedent is the first of its selected worlds.
theorem mem_iff_forall_prior {A : Set W} :
    v ∈ D w A ↔ v ∈ selected D w ∩ A ∧ ∀ u ∈ selected D w ∩ A, Prior D w v u := by
  refine ⟨fun h ↦ ⟨⟨mem_selected.2 ⟨A, h⟩, hM.subset w A h⟩,
    fun u hu ↦ .of_mem (hM.subsingleton w A) h hu.2⟩, fun ⟨⟨hv, hvA⟩, h⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Prior.nonempty (hM.cso w) (hM.prior_self_iff.2 hv) hvA
  rwa [Prior.antisymm (hM.cso w) (h y ⟨mem_selected.2 ⟨A, hy⟩, hM.subset w A hy⟩)
    (.of_mem (hM.subsingleton w A) hy hvA)]

theorem prior_iff_mem_pair {u : W} : Prior D w v u ↔ v ∈ D w {v, u} := by
  refine ⟨fun ⟨A, hA, huA⟩ ↦ ?_, fun h ↦ .of_mem (hM.subsingleton w _) h (by simp)⟩
  have hvA : v ∈ A := hM.subset w A (by rw [hA]; rfl)
  rw [hM.cso w {v, u} A (by rw [hA]; simp) ((hM.subset w _).trans (Set.pair_subset hvA huA)), hA]
  rfl

-- (3)
theorem prior_base (w u : W) : Prior D w w u :=
  ⟨{w, u}, hM.centering w _ (by simp), by simp⟩

theorem subset_selected (w : W) : R w ⊆ selected D w := fun v hv ↦
  mem_selected.2 ⟨{v}, (Set.nonempty_iff_ne_empty.2 fun h ↦
    Set.eq_empty_iff_forall_notMem.1 (hM.absurdity w {v} h) v ⟨hv, rfl⟩).elim fun _ hy ↦
      Set.mem_singleton_iff.1 (hM.subset w {v} hy) ▸ hy⟩

theorem mem_ofDomain_compl_iff : w ∈ ofDomain D pᶜ p ↔ selected D w ⊆ p := by
  refine ⟨fun h v hv ↦ by_contra fun hvp ↦ ?_, fun h y hy ↦ h (mem_selected.2 ⟨_, hy⟩)⟩
  obtain ⟨y, hy⟩ := Prior.nonempty (hM.cso w) (A := pᶜ) (hM.prior_self_iff.2 hv) hvp
  exact hM.subset w _ hy (h hy)

end IsSelectionFunction

/-! ### The formal system C2 -/

/-- The formulas of C2, built from propositional letters by negation, material implication and the
corner. -/
inductive Formula (α : Type*) where
  | atom (a : α)
  | neg (A : Formula α)
  | imp (A B : Formula α)
  | corner (A B : Formula α)

namespace Formula

variable {α : Type*} {V : α → Set W}

/-- Disjunction, `A ∨ B = ¬A ⊃ B`. -/
def or (A B : Formula α) : Formula α := imp (neg A) B

/-- Conjunction, `A & B = ¬(A ⊃ ¬B)`. -/
def and (A B : Formula α) : Formula α := neg (imp A (neg B))

/-- Material equivalence. -/
def iff (A B : Formula α) : Formula α := and (imp A B) (imp B A)

/-- Necessity, `□A = ¬A > A`. -/
def box (A : Formula α) : Formula α := corner (neg A) A

/-- Possibility, `◇A = ¬(A > ¬A)`. -/
def dia (A : Formula α) : Formula α := neg (corner A (neg A))

/-- The biconditional, `(A > B) & (B > A)`. -/
def bicond (A B : Formula α) : Formula α := and (corner A B) (corner B A)

/-- The proposition a formula expresses, given the domains of the corner and a valuation of the
letters. -/
def eval (D : W → Set W → Set W) (V : α → Set W) : Formula α → Set W
  | atom a => V a
  | neg A => (A.eval D V)ᶜ
  | imp A B => materialImp (A.eval D V) (B.eval D V)
  | corner A B => ofDomain D (A.eval D V) (B.eval D V)

@[simp] theorem eval_atom {a : α} : (atom a).eval D V = V a := rfl

@[simp] theorem eval_neg {A : Formula α} : A.neg.eval D V = (A.eval D V)ᶜ := rfl

theorem mem_eval_neg {A : Formula α} : w ∈ A.neg.eval D V ↔ w ∉ A.eval D V := Iff.rfl

@[simp] theorem mem_eval_imp {A B : Formula α} :
    w ∈ (A.imp B).eval D V ↔ (w ∈ A.eval D V → w ∈ B.eval D V) := Iff.rfl

@[simp] theorem mem_eval_corner {A B : Formula α} :
    w ∈ (A.corner B).eval D V ↔ D w (A.eval D V) ⊆ B.eval D V := Iff.rfl

@[simp] theorem mem_eval_and {A B : Formula α} :
    w ∈ (A.and B).eval D V ↔ w ∈ A.eval D V ∧ w ∈ B.eval D V := by
  simp [and, eval]

@[simp] theorem eval_and {A B : Formula α} : (A.and B).eval D V = A.eval D V ∩ B.eval D V :=
  Set.ext fun _ ↦ mem_eval_and

theorem eval_box (A : Formula α) : A.box.eval D V = ofDomain D (A.eval D V)ᶜ (A.eval D V) := rfl

/-- A tautology is true under every valuation of the formulas that respects negation and material
implication, the conditional formulas valued freely. -/
def IsTautology (A : Formula α) : Prop :=
  ∀ val : Formula α → Prop, (∀ B, val B.neg ↔ ¬ val B) →
    (∀ B C, val (B.imp C) ↔ (val B → val C)) → val A

end Formula

open Formula

variable {α : Type*}

/-- The theorems of C2: the axiom schemata (a1)–(a7), closed under modus ponens and
necessitation. -/
inductive Provable : Formula α → Prop
  | taut {A : Formula α} : A.IsTautology → Provable A
  | a2 (A B : Formula α) : Provable ((A.imp B).box.imp (A.box.imp B.box))
  | a3 (A B : Formula α) : Provable ((A.imp B).box.imp (A.corner B))
  | a4 (A B : Formula α) : Provable (A.dia.imp ((A.corner B).imp (A.corner B.neg).neg))
  | a5 (A B C : Formula α) : Provable ((A.corner (B.or C)).imp ((A.corner B).or (A.corner C)))
  | a6 (A B : Formula α) : Provable ((A.corner B).imp (A.imp B))
  | a7 (A B C : Formula α) : Provable ((A.bicond B).imp ((A.corner C).imp (B.corner C)))
  | mp {A B : Formula α} : Provable (A.imp B) → Provable A → Provable B
  | nec {A : Formula α} : Provable A → Provable A.box

/-- A formula is valid when it holds at every world of every model. -/
def Valid (A : Formula α) : Prop :=
  ∀ {W : Type u} {R : W → Set W} {D : W → Set W → Set W}, IsSelectionFunction R D →
    ∀ V : α → Set W, A.eval D V = Set.univ

/-- Every theorem of C2 is valid. -/
theorem Provable.sound {A : Formula α} (h : Provable A) : Valid.{u} A := by
  intro W R D hM V
  refine Set.eq_univ_of_forall fun w ↦ ?_
  induction h generalizing w with
  | taut h => exact h (fun B ↦ w ∈ B.eval D V) (fun _ ↦ Iff.rfl) fun _ _ ↦ Iff.rfl
  | a2 A B =>
    simp only [mem_eval_imp, eval_box, hM.mem_ofDomain_compl_iff]
    exact fun h hA v hv ↦ h hv (hA hv)
  | a3 A B =>
    simp only [mem_eval_imp, eval_box, hM.mem_ofDomain_compl_iff, mem_eval_corner]
    exact fun h y hy ↦ h (mem_selected.2 ⟨_, hy⟩) (hM.subset w _ hy)
  | a4 A B =>
    simp only [dia, mem_eval_imp, mem_eval_neg, mem_eval_corner]
    exact fun hdia hAB hAnB ↦ hdia fun y hy ↦ absurd (hAB hy) (hAnB hy)
  | a5 A B C =>
    simp only [Formula.or, mem_eval_imp, mem_eval_neg, mem_eval_corner]
    intro h hnB y hy
    have hD := (hM.subsingleton w _).eq_singleton_of_mem hy
    exact h hy fun hyB ↦ hnB fun z hz ↦ (Set.mem_singleton_iff.1 (hD ▸ hz)) ▸ hyB
  | a6 A B =>
    simp only [mem_eval_imp, mem_eval_corner]
    exact fun h hA ↦ h ((hM.centering w _ hA).symm ▸ rfl)
  | a7 A B C =>
    simp only [bicond, mem_eval_imp, mem_eval_and, mem_eval_corner]
    exact fun ⟨hAB, hBA⟩ hAC ↦ hM.cso w _ _ hBA hAB ▸ hAC
  | mp _ _ ihab iha => exact ihab w (iha w)
  | nec _ ih => exact fun y _ ↦ ih y

theorem provable_cem (A B : Formula α) : Provable ((A.corner B).or (A.corner B.neg)) :=
  .mp (.a5 A B B.neg) <| .mp (.a3 A (B.or B.neg)) <| .nec <| .taut fun _ _ hi ↦ by
    simp only [Formula.or, hi]; exact fun _ h ↦ h

-- (2)
theorem provable_neg_corner (A B : Formula α) :
    Provable (A.dia.imp ((A.corner B).neg.iff (A.corner B.neg))) := by
  refine .mp (.mp (.taut fun val hn hi ↦ ?_) (provable_cem A B)) (.a4 A B)
  simp only [Formula.or, Formula.iff, Formula.and, hi, hn]
  tauto

/-! ### Invalid inferences

The countermodels order three worlds cyclically, `0` closest to itself, then `1`, then `2`. -/

/-- The closest antecedent-world when the worlds of `Fin 3` are ordered by distance ahead. -/
def cyclicSelection (w : Fin 3) (A : Set (Fin 3)) : Set (Fin 3) :=
  (Preorder.lift (· - w)).minimals (Set.univ ∩ A)

theorem cyclicSelection_subset_iff {w : Fin 3} {A B : Set (Fin 3)} :
    cyclicSelection w A ⊆ B ↔ ∀ v ∈ A, (∀ b ∈ A, v - w ≤ b - w) → v ∈ B := by
  simp only [Set.subset_def, cyclicSelection, Preorder.mem_minimals_lift, Set.univ_inter]
  exact ⟨fun h v hv hl ↦ h v ⟨hv, hl⟩, fun h v hv ↦ h v hv.1 hv.2⟩

theorem isSelectionFunction_cyclicSelection :
    IsSelectionFunction (fun _ ↦ Set.univ) cyclicSelection :=
  have (w : Fin 3) : Std.Antisymm (Preorder.lift (· - w)).le :=
    ⟨(by decide : ∀ w a b : Fin 3, a - w ≤ b - w → b - w ≤ a - w → a = b) w⟩
  have : IsCentered fun w : Fin 3 ↦ Preorder.lift (· - w) :=
    ⟨fun w w' ↦ (by decide : ∀ w w' : Fin 3, w ≠ w' → w - w < w' - w) w w'⟩
  isSelectionFunction_minimals_of_wellFounded (fun _ ↦ trivial)
    fun _ ↦ Preorder.wellFounded_lt_lift _

theorem not_valid_of_cyclicSelection {β : Type} {A : Formula β} (V : β → Set (Fin 3))
    (h : (0 : Fin 3) ∉ A.eval cyclicSelection V) : ¬ Valid.{0} A := fun hA ↦
  h (by rw [hA isSelectionFunction_cyclicSelection V]; trivial)

/-- The corner is not transitive: if Hoover were a communist he would be a traitor, and if he had
been born a Russian he would be a communist, but not: if he had been born a Russian he would be a
traitor. -/
theorem not_valid_trans :
    ¬ Valid.{0} ((((atom 0 : Formula (Fin 3)).corner (atom 1)).and ((atom 1).corner (atom 2))).imp
      ((atom 0).corner (atom 2))) :=
  not_valid_of_cyclicSelection ![{v | v = 2}, {v | v ≠ 0}, {v | v = 1}] <| by
    simp only [mem_eval_imp, mem_eval_corner, eval_atom, eval_and, cyclicSelection_subset_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Set.mem_ofPred_eq, Set.mem_inter_iff]
    decide

theorem not_valid_strengthening :
    ¬ Valid.{0} (((atom 0 : Formula (Fin 3)).corner (atom 2)).imp
      (((atom 0).and (atom 1)).corner (atom 2))) :=
  not_valid_of_cyclicSelection ![{v | v ≠ 0}, {v | v = 2}, {v | v = 1}] <| by
    simp only [mem_eval_imp, mem_eval_corner, eval_atom, eval_and, cyclicSelection_subset_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Set.mem_ofPred_eq, Set.mem_inter_iff]
    decide

/-- Contraposition fails: if the bombing were halted North Vietnam would not negotiate, but not:
if North Vietnam negotiated the bombing would not have been halted. -/
theorem not_valid_contraposition :
    ¬ Valid.{0} (((atom 0 : Formula (Fin 2)).corner (atom 1)).imp
      ((atom 1).neg.corner (atom 0).neg)) :=
  not_valid_of_cyclicSelection ![{v | v ≠ 1}, {v | v ≠ 2}] <| by
    simp only [mem_eval_imp, mem_eval_corner, eval_atom, eval_neg, cyclicSelection_subset_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq, Set.mem_compl_iff]
    decide

/-! ### Valid inferences

Footnote 10 notes that `C` follows from `A > B`, `B > C` and `A`, and that the biconditional is
transitive; footnote 11 that modus tollens is valid. -/

theorem valid_corner_trans_of_mem (A B C : Formula α) :
    Valid.{u} ((((A.corner B).and (B.corner C)).and A).imp C) := fun hM _ ↦
  Set.eq_univ_of_forall fun w ↦ by
    simp only [mem_eval_imp, mem_eval_and, mem_eval_corner]
    rintro ⟨⟨hAB, hBC⟩, hA⟩
    rw [hM.centering w _ hA, Set.singleton_subset_iff] at hAB
    rwa [hM.centering w _ hAB, Set.singleton_subset_iff] at hBC

theorem valid_bicond_trans (A B C : Formula α) :
    Valid.{u} (((A.bicond B).and (B.bicond C)).imp (A.bicond C)) := fun hM _ ↦
  Set.eq_univ_of_forall fun w ↦ by
    simp only [bicond, mem_eval_imp, mem_eval_and, mem_eval_corner]
    rintro ⟨⟨hAB, hBA⟩, hBC, hCB⟩
    rw [hM.cso w _ _ hBA hAB, ← hM.cso w _ _ hCB hBC]
    exact ⟨hBC, hBA⟩

theorem valid_modus_tollens (A B : Formula α) :
    Valid.{u} (((A.corner B).and B.neg).imp A.neg) := fun hM _ ↦
  Set.eq_univ_of_forall fun w ↦ by
    simp only [mem_eval_imp, mem_eval_and, mem_eval_corner, mem_eval_neg]
    exact fun ⟨hAB, hnB⟩ hA ↦ hnB (hAB ((hM.centering w _ hA).symm ▸ rfl))

end Stalnaker1968
