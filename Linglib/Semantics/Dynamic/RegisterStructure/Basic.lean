module

public import Linglib.Semantics.Dynamic.Update
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Function

/-!
# Register structures

A register structure is a type `S` of states with a type `R` of registers. Each register `r` has a
value `val r i : E` in each state `i`, and `extend i r e` is the state `i` with the value of `r` set
to `e` and every other register left as it was; `val` and `extend` obey the laws of
`Function.update`. The canonical register structure is `V → E`, whose registers are the coordinates
and whose update is `Function.update`.

Compositional DRT interprets discourse referents as registers. Random assignment `[r]`, as in
dynamic predicate logic, relates a state `i` to every state `extend i r e`; it is an equivalence
relation, and random assignments commute. The box `[u₁ … uₙ | C]` resets the registers
`u₁, …, uₙ` and then tests the condition `C`, so it depends only on the set of its registers. When
a state is determined by the values of its registers, a box relates `i` to exactly the states that
satisfy `C` and agree with `i` on every register outside the box. The outputs of a box over
distinct registers realize every tuple of values for them, so a quantifier over the outputs is a
quantifier over the tuples.

## Main definitions

* `RegisterStructure R S E`: registers `R` with values in `E` on the states `S`.
* `Update.randomAssign r`: random assignment, the graph of `extend · r`.
* `Update.box s C`: the box over the finite set of registers `s` with condition `C`.
* `Update.Fixes r D`: no output of `D` changes the value of `r`.

## Main results

* `Update.commute_randomAssign`: random assignments commute.
* `Update.mem_box_iff`: where states are determined by their registers, a box relates `i` to the
  states that satisfy its condition and agree with `i` off its registers.
* `Update.exists_box_map_iff`: the unselective binding lemma.

## Implementation notes

Muskens defines `i[r]j` as agreement on every register other than `r` and asserts as an axiom
that enough states exist. Here `[r]` is the graph of `extend · r`, which picks a witness for that
axiom. The two agree when a state is determined by its registers. The graph also serves states
that carry several sorts of registers, each sort a register structure of its own, where agreement
on the registers of one sort would leave those of the others free. Constant registers, which hold
the same value in every state, are constant functions of the state, and the requirement that
distinct referents denote distinct registers is a hypothesis where it is used.

## References

* [muskens-1996]
* [groenendijk-stokhof-1991]
-/

@[expose] public section

namespace DynamicSemantics

/-- A register structure has registers `R` (Muskens's type `π`), a value function `val` (his `V`)
and a register-wise update `extend` satisfying the laws of `Function.update`. `extend`
skolemizes AX1. -/
class RegisterStructure (R S : Type*) (E : outParam Type*) where
  /-- The value of a register in a state (Muskens's `V`). -/
  val : R → S → E
  /-- Update a state at a register (AX1's witness). -/
  extend : S → R → E → S
  /-- The updated register holds the new value. -/
  val_extend_self (i : S) (r : R) (e : E) : val r (extend i r e) = e
  /-- Other registers are untouched. -/
  val_extend_of_ne (i : S) (r r' : R) (e : E) : r' ≠ r → val r' (extend i r e) = val r' i
  /-- Updating a register to its own value does nothing. -/
  extend_eq_self (i : S) (r : R) : extend i r (val r i) = i
  /-- A second update of a register overrides the first. -/
  extend_idem (i : S) (r : R) (e e' : E) : extend (extend i r e) r e' = extend i r e'
  /-- Updates of distinct registers commute. -/
  extend_comm (i : S) {r r' : R} (h : r ≠ r') (e e' : E) :
    extend (extend i r e) r' e' = extend (extend i r' e') r e

namespace RegisterStructure

/-- In the canonical register structure the registers are the coordinates of a function type and
update is `Function.update`. -/
instance instPi {V E : Type*} [DecidableEq V] : RegisterStructure V (V → E) E where
  val v g := g v
  extend g v e := Function.update g v e
  val_extend_self _ _ _ := Function.update_self ..
  val_extend_of_ne _ _ _ _ h := Function.update_of_ne h ..
  extend_eq_self _ _ := Function.update_eq_self ..
  extend_idem _ _ _ _ := Function.update_idem ..
  extend_comm _ _ _ h _ _ := Function.update_comm h ..

section Pi

variable {V E : Type*} [DecidableEq V]

@[simp] theorem extend_eq_update (g : V → E) (x : V) (e : E) :
    extend g x e = Function.update g x e := rfl

@[simp] theorem val_apply (g : V → E) (x : V) : val x g = g x := rfl

end Pi

end RegisterStructure

namespace Update

open SetRel RegisterStructure

variable {R S E : Type*} [RegisterStructure R S E] {r r' : R} {i j : S} {C t : Condition S}

/-- Random assignment `[r]` gives the register `r` an arbitrary value. -/
def randomAssign (r : R) : Update S :=
  {(a, b) | ∃ e : E, b = extend a r e}

theorem mem_randomAssign : i ~[randomAssign r] j ↔ ∃ e : E, j = extend i r e := Iff.rfl

instance : (randomAssign r : Update S).IsRefl where
  refl i := ⟨val r i, (extend_eq_self i r).symm⟩

instance : (randomAssign r : Update S).IsSymm where
  symm i _ := by
    rintro ⟨e, rfl⟩
    exact ⟨val r i, by rw [extend_idem, extend_eq_self]⟩

instance : (randomAssign r : Update S).IsTrans where
  trans _ _ _ := by
    rintro ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e', extend_idem ..⟩

/-- Random assignment is idempotent. -/
@[simp] theorem randomAssign_comp_self :
    randomAssign r ○ randomAssign r = (randomAssign r : Update S) :=
  comp_eq_self

/-- Random assignments commute. -/
theorem commute_randomAssign (r r' : R) :
    Commute (randomAssign r : Update S) (randomAssign r') := by
  obtain rfl | h := eq_or_ne r r'
  · rfl
  ext ⟨i, k⟩
  exact ⟨fun ⟨_, ⟨e, hj⟩, e', hk⟩ ↦ ⟨_, ⟨e', rfl⟩, e, hk.trans (hj ▸ extend_comm i h e e')⟩,
    fun ⟨_, ⟨e', hj⟩, e, hk⟩ ↦ ⟨_, ⟨e, rfl⟩, e', hk.trans (hj ▸ (extend_comm i h e e').symm)⟩⟩

theorem mem_randomAssign_comp {D : Update S} :
    i ~[randomAssign r ○ D] j ↔ ∃ e, extend i r e ~[D] j :=
  ⟨by rintro ⟨_, ⟨e, rfl⟩, hD⟩; exact ⟨e, hD⟩, fun ⟨e, hD⟩ ↦ ⟨_, ⟨e, rfl⟩, hD⟩⟩

/-- The dual weakest precondition of a random assignment is universal quantification over the
register. -/
theorem core_randomAssign (r : R) (t : Condition S) :
    (randomAssign r).core t = {i | ∀ e : E, extend i r e ∈ t} := by
  ext i
  exact ⟨fun h e ↦ h ⟨e, rfl⟩, by rintro h _ ⟨e, rfl⟩; exact h e⟩

theorem mem_core_randomAssign : i ∈ (randomAssign r).core t ↔ ∀ e : E, extend i r e ∈ t := by
  rw [core_randomAssign]; rfl

/-! ### Frame conditions and maximization -/

/-- An update `D` fixes the register `r` if no output of `D` changes its value. -/
def Fixes (r : R) (D : Update S) : Prop :=
  ∀ i j, i ~[D] j → val r j = val r i

theorem Fixes.comp {D₁ D₂ : Update S} (h₁ : Fixes r D₁) (h₂ : Fixes r D₂) : Fixes r (D₁ ○ D₂) :=
  fun _ _ ⟨k, hk, hj⟩ ↦ (h₂ k _ hj).trans (h₁ _ k hk)

theorem fixes_id (r : R) : Fixes r (SetRel.id : Update S) :=
  fun _ _ h ↦ SetRel.mem_id.mp h ▸ rfl

theorem fixes_test (r : R) (C : Condition S) : Fixes r (test C) :=
  fun _ _ h ↦ h.1 ▸ rfl

theorem fixes_randomAssign_of_ne (h : r' ≠ r) : Fixes r' (randomAssign (S := S) r) :=
  fun _ _ ⟨e, he⟩ ↦ he ▸ val_extend_of_ne _ r r' e h

/-- Maximization over a register keeps the outputs of `D` at which no other output gives `r` a
strictly greater value. -/
abbrev maxAt [Preorder E] (r : R) (D : Update S) : Update S :=
  maxBy (val r) D

theorem Fixes.maxBy {α : Type*} [Preorder α] {f : S → α} {D : Update S} (h : Fixes r D) :
    Fixes r (maxBy f D) :=
  fun _ _ hD ↦ h _ _ hD.1

theorem maxAt_eq_of_fixes [Preorder E] {D : Update S} (h : Fixes r D) : maxAt r D = D :=
  maxBy_eq_self h

/-! ### Boxes -/

/-- The box `[u₁ … uₙ | C]` of [muskens-1996]'s ABB3 assigns the registers of `s` at random and
then tests `C`. Random assignments commute, so a box needs only the set of its registers. -/
def box (s : Finset R) (C : Condition S) : Update S :=
  s.noncommProd randomAssign (fun r _ r' _ _ ↦ commute_randomAssign r r') * test C

@[simp] theorem box_empty (C : Condition S) : box (∅ : Finset R) C = test C := by
  simp [box]

theorem box_singleton (r : R) (C : Condition S) : box {r} C = randomAssign r ○ test C := by
  rw [box, Finset.noncommProd_singleton, mul_def]

theorem mem_box_singleton : i ~[box {r} C] j ↔ i ~[randomAssign r] j ∧ j ∈ C := by
  rw [box_singleton, mem_comp_test]

theorem mem_box_singleton_comp {D : Update S} :
    i ~[box {r} C ○ D] j ↔ ∃ e, extend i r e ∈ C ∧ extend i r e ~[D] j := by
  rw [box_singleton, comp_assoc, mem_randomAssign_comp]
  simp only [mem_test_comp]

theorem fixes_box {s : Finset R} (h : r ∉ s) (C : Condition S) : Fixes r (box s C) :=
  (Finset.noncommProd_induction _ _ _ (Fixes r) (fun _ _ ↦ Fixes.comp) (fixes_id r)
    fun _ hr' ↦ fixes_randomAssign_of_ne fun hr ↦ h (hr ▸ hr')).comp (fixes_test r C)

variable [DecidableEq R]

theorem box_insert (r : R) (s : Finset R) (C : Condition S) :
    box (insert r s) C = randomAssign r ○ box s C := by
  by_cases hr : r ∈ s
  · rw [Finset.insert_eq_of_mem hr]
    have : box s C = randomAssign r ○ box (s.erase r) C := by
      conv_lhs => rw [← Finset.insert_erase hr]
      rw [box, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase r s), mul_assoc,
        mul_def]
      rfl
    rw [this, ← comp_assoc, randomAssign_comp_self]
  · rw [box, Finset.noncommProd_insert_of_notMem _ _ _ _ hr, mul_assoc, mul_def]
    rfl

/-- Resetting a list of registers one after another and then testing `C` is the box over the
set of those registers. -/
theorem box_toFinset (l : List R) (C : Condition S) :
    box l.toFinset C = (l.map randomAssign).prod * test C := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.toFinset_cons, box_insert, ih, List.map_cons, List.prod_cons, mul_assoc]
    rfl

theorem mem_box_insert {s : Finset R} :
    i ~[box (insert r s) C] j ↔ ∃ e, extend i r e ~[box s C] j := by
  rw [box_insert, mem_randomAssign_comp]

theorem mem_box_insert_of_mem {s : Finset R} {k : S} (hk : i ~[randomAssign r] k)
    (hj : k ~[box s C] j) : i ~[box (insert r s) C] j := by
  rw [box_insert]
  exact ⟨k, hk, hj⟩

/-- Where a state is determined by the values of its registers, as at `V → E`, a box relates `i`
to the states that agree with `i` on every register outside the box and satisfy its condition:
the box of [muskens-1996]'s ABB3 as printed. -/
theorem mem_box_iff (hS : Function.Injective fun (i : S) (r : R) ↦ val r i) {s : Finset R} :
    i ~[box s C] j ↔ Set.EqOn (val · i) (val · j) (s : Set R)ᶜ ∧ j ∈ C := by
  induction s using Finset.induction_on generalizing i with
  | empty =>
    simp only [box_empty, mem_test, Finset.coe_empty, Set.compl_empty]
    exact ⟨fun ⟨h, hC⟩ ↦ ⟨fun _ _ ↦ h ▸ rfl, hC⟩,
      fun ⟨h, hC⟩ ↦ ⟨hS (funext fun r ↦ h (Set.mem_univ r)), hC⟩⟩
  | insert x s hx ih =>
    simp only [mem_box_insert, ih, Finset.coe_insert]
    constructor
    · rintro ⟨e, hj, hC⟩
      refine ⟨fun y hy ↦ ?_, hC⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Finset.mem_coe] at hy
      exact (val_extend_of_ne _ _ _ _ hy.1).symm.trans (hj (by simpa using hy.2))
    · rintro ⟨hj, hC⟩
      refine ⟨val x j, fun y hy ↦ ?_, hC⟩
      obtain rfl | hyx := eq_or_ne y x
      · exact val_extend_self ..
      · exact (val_extend_of_ne _ _ _ _ hyx).trans (hj (by simp_all))

/-- Where a state is determined by the values of its registers, random assignment `[r]` relates
the states that agree on every register other than `r`, as [muskens-1996] defines it. -/
theorem mem_randomAssign_iff_eqOn (hS : Function.Injective fun (i : S) (r : R) ↦ val r i) :
    i ~[randomAssign r] j ↔ Set.EqOn (val · i) (val · j) {r}ᶜ := by
  rw [← SetRel.comp_id (randomAssign r), ← test_univ, ← box_singleton, mem_box_iff hS]
  simp

private theorem map_univ_succ {n : ℕ} (u : Fin (n + 1) ↪ R) :
    Finset.univ.map u = insert (u 0) (Finset.univ.map ((Fin.succEmb n).trans u)) := by
  ext r
  simp [Fin.exists_fin_succ, eq_comm]

/-- For distinct registers `u₀ … uₙ₋₁`, the outputs at `i` of the box over them realize every
tuple of values, so a quantifier over them is a quantifier over the tuples (the Unselective
Binding Lemma of [muskens-1996]). -/
theorem exists_box_map_iff {n : ℕ} (u : Fin n ↪ R) (φ : (Fin n → E) → Prop) (i : S) :
    (∃ j, i ~[box (Finset.univ.map u) Set.univ] j ∧ φ fun k ↦ val (u k) j) ↔ ∃ x, φ x := by
  induction n generalizing i with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.map_empty, box_empty, test_univ, SetRel.mem_id,
      exists_eq_left']
    exact ⟨fun h ↦ ⟨_, h⟩, fun ⟨x, h⟩ ↦ by rwa [Subsingleton.elim (fun k ↦ val (u k) i) x]⟩
  | succ n ih =>
    set u' := (Fin.succEmb n).trans u
    have h0 {e : E} {j : S} (hj : extend i (u 0) e ~[box (Finset.univ.map u') Set.univ] j) :
        Fin.cons e (fun k ↦ val (u' k) j) = fun k ↦ val (u k) j := by
      refine funext (Fin.cases ?_ fun _ ↦ rfl)
      have hu0 : u 0 ∉ Finset.univ.map u' := by
        simp [u', Fin.succ_ne_zero]
      rw [Fin.cons_zero, fixes_box hu0 _ _ _ hj, val_extend_self]
    rw [map_univ_succ, Fin.exists_fin_succ_pi]
    simp only [mem_box_insert]
    constructor
    · rintro ⟨j, ⟨e, hj⟩, hφ⟩
      exact ⟨e, (ih u' (fun y ↦ φ (Fin.cons e y)) _).1 ⟨j, hj, (h0 hj).symm ▸ hφ⟩⟩
    · rintro ⟨e, y, hφ⟩
      obtain ⟨j, hj, hφ⟩ := (ih u' (fun y ↦ φ (Fin.cons e y)) (extend i (u 0) e)).2 ⟨y, hφ⟩
      exact ⟨j, ⟨e, hj⟩, h0 hj ▸ hφ⟩

/-- A box over distinct registers whose condition reads only those registers is true exactly
when some tuple of values satisfies the condition. -/
theorem mem_dom_box_map {n : ℕ} (u : Fin n ↪ R) (P : (Fin n → E) → Prop) (i : S) :
    i ∈ (box (Finset.univ.map u) {j | P fun k ↦ val (u k) j}).dom ↔ ∃ x, P x := by
  have : box (Finset.univ.map u) {j | P fun k ↦ val (u k) j} =
      box (Finset.univ.map u) Set.univ ○ test {j : S | P fun k ↦ val (u k) j} := by
    simp only [box, ← mul_def, test_univ, ← one_def, mul_one]
  rw [this, mem_dom, ← exists_box_map_iff u P i]
  simp only [mem_comp_test, Set.mem_ofPred_eq]

end Update

end DynamicSemantics
