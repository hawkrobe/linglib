module

public import Linglib.Logic.Truthmaker.Formula
public import Mathlib.Order.Concept

/-!
# Possible states and worlds

A modalized state space distinguishes the possible states among the states. They form a lower set
`P`, since every part of a possible state is possible. Two states are compatible over `P` when
their fusion is possible and incompatible otherwise, and a world is a maximal possible state,
`Maximal (· ∈ P) w`.

A bilateral proposition is exclusive under an incompatibility relation `r` when every verifier is
incompatible with every falsifier, `A.con ⊆ upperPolar r A.pro`, and exhaustive over `P` when
every possible state is compatible with a verifier or with a falsifier. A proposition that is
exclusive and exhaustive over `P` is true or false, and not both, at every world. By the results
of `Formula`, a formula over such letters is then true at a world exactly when the classical truth
tables make it true.

## Main definitions

* `Truthmaker.Incompatible`: two states are incompatible over `P` when their fusion is not possible.
* `Truthmaker.Exclusive`: every verifier is incompatible with every falsifier.
* `Truthmaker.Exhaustive`: every possible state is compatible with a verifier or a falsifier.

## Main results

* `Truthmaker.Exclusive.conj`, `Truthmaker.Exhaustive.conj`: the connectives preserve exclusivity
  and exhaustivity.
* `Truthmaker.Formula.exclusive_denote`, `Truthmaker.Formula.exhaustive_denote`: formulas over
  exclusive letters are exclusive, and formulas over exhaustive letters are exhaustive.
* `Truthmaker.exclusive_iff`: a proposition is exclusive over `P` exactly when no possible state
  makes it both true and false.
* `Truthmaker.exhaustive_iff`: when every possible state is part of a world, a proposition is
  exhaustive exactly when it is true or false at every world.
* `Truthmaker.mem_upperClosure_con_iff`: a world makes an exclusive and exhaustive proposition
  false exactly when it does not make it true.

## Implementation notes

Exclusivity takes an incompatibility relation, and not the possible states, as its parameter, so
that it can be stated for the incompatibility of `P` and for the conflict relation of `Exclusion`
alike. The closure results need the relation to be symmetric and monotone, which makes the state
space a perp frame in Dunn's sense.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [J. M. Dunn, *Star and Perp: Two Treatments of Negation* (1993)][dunn-1993]
-/

@[expose] public section

open SetFamily
open scoped Bilattice
open Bilattice.Product (mk)

namespace Truthmaker

variable {S : Type*} [SemilatticeSup S] {P : LowerSet S} {A B : Set S ⊙ Set S}

/-! ### Incompatibility, exclusivity and exhaustivity -/

/-- Two states are incompatible over the possible states `P` if their fusion is not possible. -/
def Incompatible (P : LowerSet S) (s t : S) : Prop :=
  s ⊔ t ∉ P

instance : Std.Symm (Incompatible P) :=
  ⟨fun s t h ↦ by rwa [Incompatible, sup_comm]⟩

theorem incompatible_monotone : Monotone (Incompatible P) :=
  fun _ _ h t ht hP ↦ ht (P.lower (sup_le_sup_right h t) hP)

@[simp] theorem incompatible_self {s : S} : Incompatible P s s ↔ s ∉ P := by
  rw [Incompatible, sup_idem]

/-- A bilateral proposition is exclusive under the incompatibility relation `r` if every verifier
is incompatible with every falsifier. -/
def Exclusive (r : S → S → Prop) (A : Set S ⊙ Set S) : Prop :=
  A.con ⊆ upperPolar r A.pro

/-- A bilateral proposition is exhaustive over the possible states `P` if every possible state has
a possible fusion with a verifier or with a falsifier. -/
def Exhaustive (P : LowerSet S) (A : Set S ⊙ Set S) : Prop :=
  ∀ ⦃s⦄, s ∈ P → (∃ t ∈ A.pro, s ⊔ t ∈ P) ∨ ∃ t ∈ A.con, s ⊔ t ∈ P

section Exclusive

variable {r r' : S → S → Prop}

omit [SemilatticeSup S] in
@[gcongr]
theorem Exclusive.mono (h : Exclusive r A) (hr : r ≤ r') : Exclusive r' A :=
  fun _ ht _ hs ↦ hr _ _ (h ht hs)

omit [SemilatticeSup S] in
theorem Exclusive.compl [Std.Symm r] (h : Exclusive r A) : Exclusive r Aᶜ :=
  fun _ hs _ ht ↦ Std.Symm.symm _ _ (h ht hs)

omit [SemilatticeSup S] in
@[simp] theorem exclusive_compl [Std.Symm r] : Exclusive r Aᶜ ↔ Exclusive r A :=
  ⟨.compl, .compl⟩

theorem Exclusive.conj (hr : Monotone r) (hA : Exclusive r A) (hB : Exclusive r B) :
    Exclusive r (conj A B) := by
  rintro t (ht | ht) _ ⟨a, ha, b, hb, rfl⟩
  · exact hr le_sup_left t (hA ht ha)
  · exact hr le_sup_right t (hB ht hb)

theorem Exclusive.disj [Std.Symm r] (hr : Monotone r) (hA : Exclusive r A)
    (hB : Exclusive r B) : Exclusive r (disj A B) :=
  (hA.compl.conj hr hB.compl).compl

/-- A state containing both a verifier and a falsifier of an exclusive proposition is incompatible
with itself. -/
theorem Exclusive.rel_self [Std.Symm r] (hr : Monotone r) (h : Exclusive r A) {s : S}
    (hp : s ∈ upperClosure A.pro) (hc : s ∈ upperClosure A.con) : r s s :=
  let ⟨_, ha, has⟩ := mem_upperClosure.1 hp
  let ⟨_, hb, hbs⟩ := mem_upperClosure.1 hc
  hr hbs s (Std.Symm.symm _ _ (hr has _ (h hb ha)))

end Exclusive

theorem Exhaustive.compl (h : Exhaustive P A) : Exhaustive P Aᶜ :=
  fun _ hs ↦ (h hs).symm

@[simp] theorem exhaustive_compl : Exhaustive P Aᶜ ↔ Exhaustive P A :=
  ⟨.compl, .compl⟩

theorem Exhaustive.conj (hA : Exhaustive P A) (hB : Exhaustive P B) :
    Exhaustive P (conj A B) := by
  intro s hs
  obtain ⟨a, ha, hsa⟩ | ⟨t, ht, hst⟩ := hA hs
  · obtain ⟨b, hb, hsab⟩ | ⟨t, ht, hsat⟩ := hB hsa
    · exact .inl ⟨a ⊔ b, Set.sup_mem_sups ha hb, sup_assoc s a b ▸ hsab⟩
    · exact .inr ⟨t, .inr ht, P.lower (sup_le_sup_right le_sup_left t) hsat⟩
  · exact .inr ⟨t, .inl ht, hst⟩

theorem Exhaustive.disj (hA : Exhaustive P A) (hB : Exhaustive P B) :
    Exhaustive P (disj A B) :=
  (hA.compl.conj hB.compl).compl

/-- A proposition is exclusive over the possible states exactly when no possible state contains
both a verifier and a falsifier of it. -/
theorem exclusive_iff :
    Exclusive (Incompatible P) A ↔ ∀ s ∈ P, s ∈ upperClosure A.pro → s ∉ upperClosure A.con :=
  ⟨fun h _ hs hp hc ↦ incompatible_self.1 (h.rel_self incompatible_monotone hp hc) hs,
    fun h b hb a ha hab ↦ h _ hab (mem_upperClosure.2 ⟨a, ha, le_sup_left⟩)
      (mem_upperClosure.2 ⟨b, hb, le_sup_right⟩)⟩

theorem Exhaustive.mem_upperClosure (h : Exhaustive P A) {w : S} (hw : Maximal (· ∈ P) w) :
    w ∈ upperClosure A.pro ∨ w ∈ upperClosure A.con := by
  obtain ⟨t, ht, hwt⟩ | ⟨t, ht, hwt⟩ := h hw.prop
  · exact .inl ⟨t, ht, le_sup_right.trans (hw.le_of_ge hwt le_sup_left)⟩
  · exact .inr ⟨t, ht, le_sup_right.trans (hw.le_of_ge hwt le_sup_left)⟩

/-- A world contains a falsifier of an exclusive and exhaustive proposition exactly when it
contains no verifier of it. -/
theorem mem_upperClosure_con_iff (hx : Exclusive (Incompatible P) A) (he : Exhaustive P A) {w : S}
    (hw : Maximal (· ∈ P) w) : w ∈ upperClosure A.con ↔ w ∉ upperClosure A.pro :=
  ⟨fun hc hp ↦ exclusive_iff.1 hx w hw.prop hp hc, (he.mem_upperClosure hw).resolve_left⟩

/-- When every possible state is part of a world, a proposition is exhaustive exactly when it is
true or false at every world. -/
theorem exhaustive_iff (hP : ∀ s ∈ P, ∃ w, s ≤ w ∧ Maximal (· ∈ P) w) :
    Exhaustive P A ↔
      ∀ w, Maximal (· ∈ P) w → w ∈ upperClosure A.pro ∨ w ∈ upperClosure A.con := by
  refine ⟨fun h w hw ↦ h.mem_upperClosure hw, fun h s hs ↦ ?_⟩
  obtain ⟨w, hsw, hw⟩ := hP s hs
  rcases h w hw with h | h <;> obtain ⟨t, ht, htw⟩ := mem_upperClosure.1 h
  · exact .inl ⟨t, ht, P.lower (sup_le hsw htw) hw.prop⟩
  · exact .inr ⟨t, ht, P.lower (sup_le hsw htw) hw.prop⟩

theorem Exhaustive.mem_upperClosure_disj_compl (h : Exhaustive P A) {w : S}
    (hw : Maximal (· ∈ P) w) : w ∈ upperClosure (Truthmaker.disj A Aᶜ).pro := by
  simpa [upperClosure_union] using h.mem_upperClosure hw

/-! ### Formulas -/

namespace Formula

variable {L : Type*} {V : L → Set S ⊙ Set S}

theorem exclusive_denote {r : S → S → Prop} [Std.Symm r] (hr : Monotone r)
    (hV : ∀ a, Exclusive r (V a)) (φ : Formula L) : Exclusive r (φ.denote V) := by
  induction φ with
  | atom a => exact hV a
  | neg φ ih => exact ih.compl
  | conj φ ψ ihφ ihψ => exact ihφ.conj hr ihψ
  | disj φ ψ ihφ ihψ => exact ihφ.disj hr ihψ

theorem exhaustive_denote (hV : ∀ a, Exhaustive P (V a)) (φ : Formula L) :
    Exhaustive P (φ.denote V) := by
  induction φ with
  | atom a => exact hV a
  | neg φ ih => exact ih.compl
  | conj φ ψ ihφ ihψ => exact ihφ.conj ihψ
  | disj φ ψ ihφ ihψ => exact ihφ.disj ihψ

end Formula

end Truthmaker
