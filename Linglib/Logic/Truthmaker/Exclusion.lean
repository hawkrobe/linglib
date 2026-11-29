module

public import Linglib.Logic.Truthmaker.Possibility
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Concept

/-!
# Exclusion

An exclusion relation `excl` on a state space relates a state to the states it rules out, each
wholly relevant to the other. Two states conflict when a part of one excludes a part of the
other, `Conflict excl s t ↔ ∃ s' ≤ s, ∃ t' ≤ t, excl s' t'`, so that conflict is isotone in both
positions. A state is possible when it does not conflict with itself.

The states that every member of a set `P` conflicts with are `upperPolar (Conflict excl) P`, and
those that conflict with every member of `P` are `lowerPolar (Conflict excl) P`; the two agree
when exclusion is symmetric. These are the states at which a proposition with verifiers `P` is
inexactly false.

## Main definitions

* `Truthmaker.Conflict`: two states conflict when a part of one excludes a part of the other.
* `Truthmaker.possible`: the lower set of states that do not conflict with themselves.
* `Truthmaker.MaximalCompat`: every state that does not conflict with the state is part of it.
* `Truthmaker.PossibleFusion`: two possible states that do not conflict have a possible fusion.

## Main results

* `Truthmaker.isGreatest_setOf_not_conflict_iff`: a possible state is maximal with respect to
  compatibility exactly when it is the greatest state that does not conflict with it.
* `Truthmaker.mem_upperClosure_upperPolar_conflict_iff`: such a state contains a state that every
  member of `P` conflicts with exactly when it contains no member of `P`.
* `Truthmaker.conflict_le_incompatible`: two states that conflict have an impossible fusion.
* `Truthmaker.mem_upperClosure_setOf_sSup_image`: in a complete lattice, a state contains a fusion
  of one `r`-related state for each member of `P` exactly when it contains an `r`-related state
  for each member of `P`.

## Implementation notes

Fine takes the possible states as given and constrains exclusion against them. Plebani, Rosella and
Saitta, and Champollion and Bernard, derive them from exclusion, which is what `possible` does.
Fine's conditions on exclusion and his negations are in `Studies/Fine2017a.lean`. A state space
with `Conflict excl` is a perp frame in Dunn's sense, the polars are his two Galois connected
negations, and a possible state maximal with respect to compatibility is one that is its own star.

## References

* [J. M. Dunn, *Star and Perp: Two Treatments of Negation* (1993)][dunn-1993]
* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [M. Plebani, G. Rosella and V. Saitta, *Truthmakers, Incompatibility, and Modality*
  (2022)][plebani-rosella-saitta-2022]
* [L. Champollion and T. Bernard, *Negation and modality in unilateral truthmaker semantics*
  (2024)][champollion-bernard-2024]
-/

@[expose] public section

open SetFamily

namespace Truthmaker

variable {S : Type*}

/-! ### Conflict and possibility -/

section Preorder

variable [Preorder S] {excl : S → S → Prop} {s t : S}

variable (excl) in
/-- Two states conflict when some part of the first excludes some part of the second. -/
def Conflict (s t : S) : Prop :=
  ∃ s' ≤ s, ∃ t' ≤ t, excl s' t'

theorem Conflict.of_excl (h : excl s t) : Conflict excl s t :=
  ⟨s, le_rfl, t, le_rfl, h⟩

@[gcongr]
theorem Conflict.mono {s' t' : S} (h : Conflict excl s t) (hs : s ≤ s') (ht : t ≤ t') :
    Conflict excl s' t' :=
  let ⟨a, ha, b, hb, hx⟩ := h
  ⟨a, ha.trans hs, b, hb.trans ht, hx⟩

theorem Conflict.symm [Std.Symm excl] (h : Conflict excl s t) : Conflict excl t s :=
  let ⟨a, ha, b, hb, hx⟩ := h
  ⟨b, hb, a, ha, Std.Symm.symm _ _ hx⟩

instance [Std.Symm excl] : Std.Symm (Conflict excl) :=
  ⟨fun _ _ ↦ Conflict.symm⟩

theorem conflict_monotone : Monotone (Conflict excl) :=
  fun _ _ h _ hc ↦ hc.mono h le_rfl

variable (excl) in
/-- A state is possible when it does not conflict with itself, and every part of a possible state
is possible. -/
def possible : LowerSet S where
  carrier := {s | ¬ Conflict excl s s}
  lower' := by
    intro s t hts hs hc
    exact hs (hc.mono hts hts)

theorem mem_possible : s ∈ possible excl ↔ ¬ Conflict excl s s :=
  Iff.rfl

/-- A state is possible exactly when no two of its parts conflict. -/
theorem mem_possible_iff_forall : s ∈ possible excl ↔ ∀ t ≤ s, ∀ u ≤ s, ¬ Conflict excl t u :=
  ⟨fun hs _ ht _ hu hc ↦ hs (hc.mono ht hu), fun h ↦ h s le_rfl s le_rfl⟩

variable (excl) in
/-- A state is maximal with respect to compatibility when it is an upper bound of the states that
do not conflict with it. -/
def MaximalCompat (s : S) : Prop :=
  s ∈ upperBounds {u | ¬ Conflict excl u s}

/-- A possible state is maximal with respect to compatibility exactly when it is the greatest
state that does not conflict with it. -/
theorem isGreatest_setOf_not_conflict_iff :
    IsGreatest {u | ¬ Conflict excl u s} s ↔ s ∈ possible excl ∧ MaximalCompat excl s :=
  Iff.rfl

/-- A possible state that is maximal with respect to compatibility contains a state that every
member of `P` conflicts with exactly when it contains no member of `P`. -/
theorem mem_upperClosure_upperPolar_conflict_iff (hs : s ∈ possible excl)
    (h : MaximalCompat excl s) {P : Set S} :
    s ∈ upperClosure (upperPolar (Conflict excl) P) ↔ s ∉ upperClosure P :=
  ⟨fun ⟨_, hu, hus⟩ ⟨_, ht, hts⟩ ↦ hs ((hu ht).mono hts hus),
    fun hP ↦ subset_upperClosure fun t ht ↦ by_contra fun hc ↦ hP ⟨t, ht, h hc⟩⟩

end Preorder

section SemilatticeSup

variable [SemilatticeSup S] {excl : S → S → Prop} {s t : S}

theorem sup_not_mem_possible (h : excl s t) : s ⊔ t ∉ possible excl :=
  fun hp ↦ hp ((Conflict.of_excl h).mono le_sup_left le_sup_right)

theorem not_conflict_of_sup_mem_possible (h : s ⊔ t ∈ possible excl) : ¬ Conflict excl s t :=
  fun hc ↦ h (hc.mono le_sup_left le_sup_right)

theorem conflict_le_incompatible : Conflict excl ≤ Incompatible (possible excl) :=
  fun _ _ hc h ↦ not_conflict_of_sup_mem_possible h hc

variable (excl) in
/-- Possible Fusion holds when two possible states that do not conflict have a possible
fusion. -/
def PossibleFusion : Prop :=
  ∀ ⦃s : S⦄, s ∈ possible excl → ∀ ⦃t : S⦄, t ∈ possible excl → ¬ Conflict excl s t →
    s ⊔ t ∈ possible excl

theorem possibleFusion_iff : PossibleFusion excl ↔
    ∀ s ∈ possible excl, ∀ t ∈ possible excl, (s ⊔ t ∈ possible excl ↔ ¬ Conflict excl s t) :=
  ⟨fun h _ hs _ ht ↦ ⟨not_conflict_of_sup_mem_possible, fun hc ↦ h hs ht hc⟩,
    fun h _ hs _ ht ↦ (h _ hs _ ht).2⟩

end SemilatticeSup

/-! ### Fusions of related states -/

section CompleteLattice

variable [CompleteLattice S] {r : S → S → Prop} {P : Set S} {x : S}

/-- A state contains a fusion of one `r`-related state for each member of `P` exactly when it
contains an `r`-related state for each member of `P`. -/
theorem mem_upperClosure_setOf_sSup_image :
    x ∈ upperClosure {e | ∃ h : S → S, (∀ p ∈ P, r (h p) p) ∧ sSup (h '' P) = e} ↔
      ∀ p ∈ P, ∃ q ≤ x, r q p := by
  refine ⟨fun hx p hp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, ⟨h, hh, rfl⟩, hle⟩ := mem_upperClosure.1 hx
    exact ⟨h p, (le_sSup (Set.mem_image_of_mem h hp)).trans hle, hh p hp⟩
  · choose! h hhx hh using h
    exact mem_upperClosure.2 ⟨_, ⟨h, hh, rfl⟩, sSup_le (Set.forall_mem_image.2 hhx)⟩

end CompleteLattice

end Truthmaker
