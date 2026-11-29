module

public import Linglib.Core.Data.Set.Sups
public import Linglib.Logic.Truthmaker.Basic
public import Linglib.Logic.Bilattice.Product
public import Mathlib.Order.Concept

/-!
# Bilateral truthmaker propositions

This file develops Kit Fine's bilateral propositions. A bilateral proposition pairs a set of
verifiers with a set of falsifiers, an element of the product bilattice `Set S ⊙ Set S` with the
verifiers as its `pro` and the falsifiers as its `con` coordinate. Negation is the bilattice's
swap `ᶜ`, conjunction fuses verifiers and pools falsifiers, and disjunction pools verifiers and
fuses falsifiers.

The possible states form a lower set `P`, and two states are compatible when their fusion is
possible. A proposition is exclusive under an incompatibility relation when every verifier is
incompatible with every falsifier, exclusive over `P` when the relation is that of `P`, and
exhaustive when every possible state is compatible with a verifier or a falsifier. The maximal
possible states are the worlds, and a proposition is true at a world containing one of its
verifiers. When the states form a complete lattice, the subject-matter of a proposition is the
fusion of all its verifiers and falsifiers.

Conjunction, negation and disjunction preserve exclusivity and exhaustivity
(`Truthmaker.Exclusive.conj`, `Truthmaker.Exhaustive.conj`). A proposition is exclusive exactly
when no possible state makes it both true and false (`Truthmaker.exclusive_iff`), and, when every
possible state is part of a world, exhaustive exactly when it is true or false at every world
(`Truthmaker.exhaustive_iff`). Negation keeps the subject-matter and conjunction fuses
subject-matters (`Truthmaker.subjectMatter_compl`, `Truthmaker.subjectMatter_conj`).

## Implementation notes

Fine defines conjunction only between propositions with a verifier and disjunction only between
propositions with a falsifier. Here both are total, and the subject-matter lemmas carry the
nonemptiness hypotheses instead.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [K. Fine, *A Theory of Truthmaker Content II: Subject-matter, Common Content, Remainder and
  Ground* (2017)][fine-2017b]
* [K. Fine, *Truthmaker Semantics* (2017)][fine-2017]
-/

@[expose] public section

open SetFamily
open scoped Bilattice
open Bilattice.Product (mk)

namespace Truthmaker

variable {S : Type*}

section SemilatticeSup

variable [SemilatticeSup S] {P : LowerSet S} {A B : Set S ⊙ Set S}

/-- The conjunction of `A` and `B` is verified by the fusion of a verifier of each and falsified
by a falsifier of either. -/
def conj (A B : Set S ⊙ Set S) : Set S ⊙ Set S :=
  mk (A.pro ⊻ B.pro) (A.con ∪ B.con)

/-- The disjunction of `A` and `B`, the De Morgan dual `¬(¬A ∧ ¬B)` of conjunction, is verified
by a verifier of either and falsified by the fusion of a falsifier of each. -/
def disj (A B : Set S ⊙ Set S) : Set S ⊙ Set S :=
  (conj Aᶜ Bᶜ)ᶜ

@[simp] theorem pro_conj (A B : Set S ⊙ Set S) : (conj A B).pro = A.pro ⊻ B.pro := rfl

@[simp] theorem con_conj (A B : Set S ⊙ Set S) : (conj A B).con = A.con ∪ B.con := rfl

@[simp] theorem pro_disj (A B : Set S ⊙ Set S) : (disj A B).pro = A.pro ∪ B.pro := rfl

@[simp] theorem con_disj (A B : Set S ⊙ Set S) : (disj A B).con = A.con ⊻ B.con := rfl

@[simp] theorem compl_conj (A B : Set S ⊙ Set S) : (conj A B)ᶜ = disj Aᶜ Bᶜ := rfl

@[simp] theorem compl_disj (A B : Set S ⊙ Set S) : (disj A B)ᶜ = conj Aᶜ Bᶜ := rfl

/-- The value of a proposition at a state records whether the state contains a verifier and whether
it contains a falsifier. -/
def valueAt (w : S) (A : Set S ⊙ Set S) : Prop ⊙ Prop :=
  mk (w ∈ upperClosure A.pro) (w ∈ upperClosure A.con)

theorem valueAt_compl (w : S) (A : Set S ⊙ Set S) : valueAt w Aᶜ = (valueAt w A)ᶜ :=
  rfl

theorem valueAt_conj (w : S) (A B : Set S ⊙ Set S) :
    valueAt w (conj A B) = valueAt w A ⊓ valueAt w B := by
  ext <;> simp [valueAt, upperClosure_sups, upperClosure_union]

theorem valueAt_disj (w : S) (A B : Set S ⊙ Set S) :
    valueAt w (disj A B) = valueAt w A ⊔ valueAt w B := by
  ext <;> simp [valueAt, upperClosure_sups, upperClosure_union]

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

end SemilatticeSup

section CompleteLattice

variable [CompleteLattice S] {A B : Set S ⊙ Set S}

/-- The subject-matter of a bilateral proposition is the fusion of all its verifiers and all its
falsifiers. -/
def subjectMatter (A : Set S ⊙ Set S) : S :=
  sSup A.pro ⊔ sSup A.con

@[simp] theorem subjectMatter_compl (A : Set S ⊙ Set S) : subjectMatter Aᶜ = subjectMatter A :=
  sup_comm _ _

/-- The subject-matter of a conjunction of propositions with verifiers fuses their
subject-matters. -/
theorem subjectMatter_conj (hA : A.pro.Nonempty) (hB : B.pro.Nonempty) :
    subjectMatter (conj A B) = subjectMatter A ⊔ subjectMatter B := by
  simp only [subjectMatter, pro_conj, con_conj, Set.sSup_sups hA hB, sSup_union]
  exact sup_sup_sup_comm _ _ _ _

theorem subjectMatter_disj (hA : A.con.Nonempty) (hB : B.con.Nonempty) :
    subjectMatter (disj A B) = subjectMatter A ⊔ subjectMatter B := by
  simp only [subjectMatter, pro_disj, con_disj, Set.sSup_sups hA hB, sSup_union]
  exact sup_sup_sup_comm _ _ _ _

theorem subjectMatter_disj_compl (hv : A.pro.Nonempty) (hf : A.con.Nonempty) :
    subjectMatter (disj A Aᶜ) = subjectMatter A := by
  rw [subjectMatter_disj (B := Aᶜ) hf hv, subjectMatter_compl, sup_idem]

end CompleteLattice

end Truthmaker
