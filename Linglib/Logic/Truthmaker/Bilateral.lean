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

In the canonical space the states are sets of literals, `Truthmaker.Canonical.mirror` sends a
literal to the one with the same atom and the opposite polarity, and the possible states are the
sets containing no literal with its mirror image. Its worlds contain exactly one of each literal
and its mirror image, and every possible state is part of one
(`Truthmaker.Canonical.maximal_possible_iff`, `Truthmaker.Canonical.exists_le_maximal_possible`).
The excluded middle of an atom is true at every world, yet distinct atoms give excluded middles
with distinct subject-matters, each an impossible state
(`Truthmaker.Canonical.mem_upperClosure_disj_compl_atom`,
`Truthmaker.Canonical.subjectMatter_disj_compl_atom_injective`).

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

namespace Canonical

variable {α : Type*}

/-- The mirror image of a literal has the same atom and the opposite polarity. -/
def mirror (x : α × Bool) : α × Bool :=
  (x.1, !x.2)

@[simp] theorem mirror_mk (a : α) (b : Bool) : mirror (a, b) = (a, !b) :=
  rfl

@[simp] theorem mirror_mirror (x : α × Bool) : mirror (mirror x) = x := by
  simp [mirror]

theorem mirror_involutive : Function.Involutive (mirror (α := α)) :=
  mirror_mirror

/-- Mirroring as a permutation of the literals. -/
def mirrorPerm : Equiv.Perm (α × Bool) :=
  mirror_involutive.toPerm

@[simp] theorem coe_mirrorPerm : ⇑(mirrorPerm (α := α)) = mirror :=
  rfl

@[simp] theorem mirrorPerm_symm : (mirrorPerm (α := α)).symm = mirrorPerm :=
  rfl

theorem mirror_ne (x : α × Bool) : mirror x ≠ x :=
  fun h ↦ Bool.not_ne_self x.2 (congrArg Prod.snd h)

/-- The possible states of the canonical space are the consistent sets of literals, those
containing no literal together with its mirror image. The literal `(a, true)` asserts the atom
`a` and `(a, false)` denies it. -/
def possible : LowerSet (Set (α × Bool)) where
  carrier := {L | ∀ x ∈ L, mirror x ∉ L}
  lower' := by
    intro L K hKL hL x hx hx'
    exact hL x (hKL hx) (hKL hx')

theorem mem_possible {L : Set (α × Bool)} : L ∈ possible ↔ ∀ x ∈ L, mirror x ∉ L :=
  Iff.rfl

/-- The worlds of the canonical space are the sets of literals that contain exactly one of each
literal and its mirror image. -/
theorem maximal_possible_iff {w : Set (α × Bool)} :
    Maximal (· ∈ possible) w ↔ ∀ x, x ∈ w ↔ mirror x ∉ w := by
  refine ⟨fun hw x ↦ ⟨hw.prop x, fun hx ↦ ?_⟩, fun h ↦ ⟨fun x hx ↦ (h x).1 hx, ?_⟩⟩
  · refine hw.le_of_ge (fun y hy hy' ↦ ?_) (Set.subset_insert x w) (Set.mem_insert x w)
    rcases hy with rfl | hy <;> rcases hy' with hy' | hy'
    · exact mirror_ne _ hy'
    · exact hx hy'
    · exact hx (hy' ▸ (mirror_mirror y).symm ▸ hy)
    · exact hw.prop y hy hy'
  · intro s hs hws y hy
    by_contra hyw
    exact hs y hy (hws (not_not.1 (mt (h y).2 hyw)))

theorem mem_or_mirror_mem_of_maximal {w : Set (α × Bool)} (hw : Maximal (· ∈ possible) w)
    (x : α × Bool) : x ∈ w ∨ mirror x ∈ w :=
  or_iff_not_imp_left.2 fun hx ↦ not_not.1 (mt (maximal_possible_iff.1 hw x).2 hx)

/-- Every consistent set of literals is part of a world, so the canonical space is a W-space. -/
theorem exists_le_maximal_possible {L : Set (α × Bool)} (hL : L ∈ possible) :
    ∃ w, L ≤ w ∧ Maximal (· ∈ possible) w := by
  refine ⟨{x | x ∈ L ∨ x.2 = true ∧ mirror x ∉ L}, fun x hx ↦ .inl hx,
    maximal_possible_iff.2 fun ⟨a, b⟩ ↦ ?_⟩
  have h₁ := hL (a, true)
  have h₂ := hL (a, false)
  cases b <;> simp only [Set.mem_ofPred_eq, mirror_mk, Bool.not_true, Bool.not_false] at h₁ h₂ ⊢ <;>
    tauto

/-- The atomic proposition `a` is verified by its assertion and falsified by its denial. -/
def atom (a : α) : Set (Set (α × Bool)) ⊙ Set (Set (α × Bool)) :=
  mk {{(a, true)}} {{(a, false)}}

@[simp] theorem pro_atom (a : α) : (atom a).pro = {{(a, true)}} :=
  rfl

@[simp] theorem con_atom (a : α) : (atom a).con = {{(a, false)}} :=
  rfl

theorem exclusive_atom (a : α) : Exclusive (Incompatible possible) (atom a) := by
  rintro _ rfl _ rfl h
  exact h (a, true) (.inl rfl) (.inr rfl)

theorem exhaustive_atom (a : α) : Exhaustive possible (atom a) :=
  (exhaustive_iff fun _ ↦ exists_le_maximal_possible).2 fun _ hw ↦
    (mem_or_mirror_mem_of_maximal hw (a, true)).imp
      (fun h ↦ mem_upperClosure.2 ⟨_, rfl, Set.singleton_subset_iff.2 h⟩)
      (fun h ↦ mem_upperClosure.2 ⟨_, rfl, Set.singleton_subset_iff.2 h⟩)

theorem subjectMatter_atom (a : α) : subjectMatter (atom a) = {(a, true), (a, false)} := by
  simpa [subjectMatter, atom] using Set.pair_comm _ _

/-- The excluded middle of an atom is true at every world of the canonical space. -/
theorem mem_upperClosure_disj_compl_atom (a : α) {w : Set (α × Bool)}
    (hw : Maximal (· ∈ possible) w) : w ∈ upperClosure (disj (atom a) (atom a)ᶜ).pro :=
  (exhaustive_atom a).mem_upperClosure_disj_compl hw

theorem subjectMatter_disj_compl_atom (a : α) :
    subjectMatter (disj (atom a) (atom a)ᶜ) = {(a, true), (a, false)} := by
  rw [subjectMatter_disj_compl ⟨_, rfl⟩ ⟨_, rfl⟩, subjectMatter_atom]

theorem subjectMatter_disj_compl_atom_not_mem (a : α) :
    subjectMatter (disj (atom a) (atom a)ᶜ) ∉ possible := by
  rw [subjectMatter_disj_compl_atom]
  exact fun h ↦ h (a, true) (.inl rfl) (.inr rfl)

/-- Excluded middles of distinct atoms have distinct subject-matters. -/
theorem subjectMatter_disj_compl_atom_injective :
    Function.Injective fun a : α ↦ subjectMatter (disj (atom a) (atom a)ᶜ) := by
  intro a b h
  have : (a, true) ∈ ({(b, true), (b, false)} : Set (α × Bool)) := by
    simp only [subjectMatter_disj_compl_atom] at h
    rw [← h]
    exact .inl rfl
  simpa using this

end Canonical

end Truthmaker
