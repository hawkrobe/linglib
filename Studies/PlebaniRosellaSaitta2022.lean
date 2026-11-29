module

public import Linglib.Logic.Truthmaker.Exclusion
public import Linglib.Logic.Truthmaker.Formula
public import Mathlib.Tactic.FinCases

/-!
# Plebani, Rosella and Saitta (2022): Truthmakers, incompatibility, and modality

Plebani, Rosella and Saitta build truthmaker semantics on a primitive, symmetric relation of exact
incompatibility between states in place of Fine's primitive set of possible states. Two states are
inexactly incompatible when a part of one is exactly incompatible with a part of the other, and
compatible otherwise. A state is possible when it is compatible with itself.

A state is maximal with respect to compatibility when every state compatible with it is part of
it, and maximal with respect to parthood when no possible state properly contains it. The first
implies the second, and the subsets of a two-element set under an incompatibility that relates one
singleton to itself show that the converse fails. The converse holds when any two compatible
states have a possible fusion, a condition under which the null state is incompatible with every
impossible state. When only possible compatible states are required to have a possible fusion, a
possible state is maximal with respect to parthood exactly when every possible state compatible
with it is part of it.

The falsifiers of a sentence letter are the states incompatible with all its verifiers, and the
connectives follow Fine's bilateral clauses. Under exact incompatibility every verifier of a
formula is inexactly incompatible with every falsifier of it, so every formula is exclusive over
the possible states: the fusion of a verifier and a falsifier, which is a verifier of the
conjunction of the formula with its negation, is impossible.

Under inexact incompatibility a letter is false at the states inexactly incompatible with all its
verifiers. A possible state is then never both true and false of a formula, a state maximal with
respect to compatibility is always one or the other, and at a world, a possible state maximal with
respect to compatibility, a formula is true exactly when the classical truth tables make it true.
In the canonical model the maximal consistent sets of literals are such worlds.

## Implementation notes

States form a complete lattice. Maximality with respect to parthood is mathlib's `Maximal` among
the possible states, which is the paper's definition for possible states, the only ones its claims
about it concern. The falsifiers of a letter are `upperPolar r` of its verifiers, the states that
every verifier bears `r` to; the paper writes the relation, which it takes to be symmetric, with
the falsifier first. Truth and falsity at a state are containment of a verifier and of a falsifier
under the valuation by inexact incompatibility, which satisfy the paper's recursive clauses for
inexact verification and falsification. The applications to first-degree entailment, analytic
containment, the Routley star and Kripke frames are not formalized.

## References

* [M. Plebani, G. Rosella and V. Saitta, *Truthmakers, Incompatibility, and Modality*
  (2022)][plebani-rosella-saitta-2022]
* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
-/

@[expose] public section

open SetFamily Truthmaker
open scoped Bilattice

namespace PlebaniRosellaSaitta2022

variable {S A : Type*} [CompleteLattice S] {excl : S → S → Prop} {s t : S}

/-! ### Possible worlds -/

variable (excl) in
/-- A state is maximal with respect to compatibility when every state compatible with it is part
of it (def. 10). -/
def MaximalCompat (s : S) : Prop :=
  ∀ ⦃u⦄, ¬ Conflict excl u s → u ≤ s

/-- A possible state that is maximal with respect to compatibility is maximal with respect to
parthood. -/
theorem maximal_of_maximalCompat (hs : s ∈ possible excl) (h : MaximalCompat excl s) :
    Maximal (· ∈ possible excl) s :=
  ⟨hs, fun _ hu hsu ↦ h fun hc ↦ hu (hc.mono le_rfl hsu)⟩

-- Claim 4: under Fine's condition, maximality with respect to parthood implies maximality with
-- respect to compatibility
theorem maximalCompat_of_maximal
    (hF : ∀ ⦃s t : S⦄, ¬ Conflict excl s t → s ⊔ t ∈ possible excl)
    (hs : Maximal (· ∈ possible excl) s) : MaximalCompat excl s :=
  fun _ hu ↦ le_sup_left.trans (hs.le_of_ge (hF hu) le_sup_right)

theorem conflict_bot_of_not_mem_possible
    (hF : ∀ ⦃s t : S⦄, ¬ Conflict excl s t → s ⊔ t ∈ possible excl) (ht : t ∉ possible excl) :
    Conflict excl ⊥ t :=
  by_contra fun hc ↦ ht (by simpa using hF hc)

/-- Under Possible Fusion, a possible state is maximal with respect to parthood exactly when
every possible state compatible with it is part of it. -/
theorem maximal_iff_forall_le (hR : PossibleFusion excl) (hs : s ∈ possible excl) :
    Maximal (· ∈ possible excl) s ↔ ∀ u ∈ possible excl, ¬ Conflict excl u s → u ≤ s :=
  ⟨fun h _ hu hc ↦ le_sup_left.trans (h.le_of_ge (hR hu hs hc) le_sup_right),
    fun h ↦ ⟨hs, fun u hu hsu ↦ h u hu fun hc ↦ hu (hc.mono le_rfl hsu)⟩⟩

/-! ### Maximality with respect to parthood without compatibility -/

/-- The exact incompatibility of the paper's counterexample on the subsets of `{0, 1}`, under which
only `{1}` is incompatible, and only with itself. -/
def counterExcl (a b : Set (Fin 2)) : Prop :=
  a = {1} ∧ b = {1}

instance : Std.Symm counterExcl :=
  ⟨fun _ _ h ↦ h.symm⟩

theorem conflict_counterExcl_iff {a b : Set (Fin 2)} :
    Conflict counterExcl a b ↔ 1 ∈ a ∧ 1 ∈ b := by
  constructor
  · rintro ⟨_, ha, _, hb, rfl, rfl⟩
    exact ⟨ha rfl, hb rfl⟩
  · rintro ⟨ha, hb⟩
    exact ⟨{1}, Set.singleton_subset_iff.2 ha, {1}, Set.singleton_subset_iff.2 hb, rfl, rfl⟩

theorem maximal_counterExcl : Maximal (· ∈ possible counterExcl) {0} := by
  refine ⟨by simp [mem_possible, conflict_counterExcl_iff], fun u hu h0u x hx ↦ ?_⟩
  simp only [mem_possible, conflict_counterExcl_iff, and_self] at hu
  fin_cases x
  · rfl
  · exact absurd hx hu

theorem not_maximalCompat_counterExcl : ¬ MaximalCompat counterExcl {0} := fun h ↦ by
  have := h (u := {1}) (by simp [conflict_counterExcl_iff])
  simp at this

/-! ### Formulas -/

/-- (def. 8): The bilateral proposition of a letter with verifiers `V a` is falsified by the states
that every verifier bears the incompatibility relation `r` to. -/
def valuation (r : S → S → Prop) (V : A → Set S) (a : A) : Set S ⊙ Set S :=
  .mk (V a) (upperPolar r (V a))

/-- Every verifier of a formula is inexactly incompatible with every falsifier of it. -/
theorem conflict_of_mem_pro_of_mem_con [Std.Symm excl] (V : A → Set S) (φ : Formula A)
    (hs : s ∈ (φ.denote (valuation excl V)).pro) (ht : t ∈ (φ.denote (valuation excl V)).con) :
    Conflict excl s t := by
  induction φ generalizing s t with
  | atom a => exact .of_excl (ht hs)
  | neg φ ih => exact (ih ht hs).symm
  | conj φ ψ ihφ ihψ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    rcases ht with ht | ht
    · exact (ihφ ha ht).mono le_sup_left le_rfl
    · exact (ihψ hb ht).mono le_sup_right le_rfl
  | disj φ ψ ihφ ihψ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ht
    rcases hs with hs | hs
    · exact (ihφ hs ha).mono le_rfl le_sup_left
    · exact (ihψ hs hb).mono le_rfl le_sup_right

/-- Every formula is exclusive over the possible states, so no possible state verifies the
conjunction of a formula with its negation. -/
theorem exclusive_denote_valuation [Std.Symm excl] (V : A → Set S) (φ : Formula A) :
    Exclusive (possible excl) (φ.denote (valuation excl V)) :=
  fun _ hs _ ht hp ↦ not_conflict_of_sup_mem_possible hp (conflict_of_mem_pro_of_mem_con V φ hs ht)

/-! ### Inexact verification -/

theorem mem_upperClosure_upperPolar_conflict_iff (hs : s ∈ possible excl)
    (h : MaximalCompat excl s) {P : Set S} :
    s ∈ upperClosure (upperPolar (Conflict excl) P) ↔ s ∉ upperClosure P :=
  ⟨fun ⟨_, hu, hus⟩ ⟨_, ht, hts⟩ ↦ hs ((hu ht).mono hts hus),
    fun hP ↦ subset_upperClosure fun t ht ↦ by_contra fun hc ↦ hP ⟨t, ht, h hc⟩⟩

-- Propositions 4 and 5: a world makes a formula false exactly when it does not make it true
theorem mem_upperClosure_con_denote_iff (hs : s ∈ possible excl) (h : MaximalCompat excl s)
    (V : A → Set S) (φ : Formula A) :
    s ∈ upperClosure (φ.denote (valuation (Conflict excl) V)).con ↔
      s ∉ upperClosure (φ.denote (valuation (Conflict excl) V)).pro :=
  Formula.mem_upperClosure_con_denote_iff (V := valuation (Conflict excl) V)
    (fun _ ↦ mem_upperClosure_upperPolar_conflict_iff hs h) φ

/-- A possible state that is maximal with respect to compatibility makes a formula true exactly
when the formula is realized by the valuation making a letter true when the state contains one of
its verifiers. -/
theorem mem_upperClosure_pro_denote_iff (hs : s ∈ possible excl) (h : MaximalCompat excl s)
    (V : A → Set S) (φ : Formula A) :
    s ∈ upperClosure (φ.denote (valuation (Conflict excl) V)).pro ↔
      φ.Realize fun a ↦ s ∈ upperClosure (V a) :=
  Formula.mem_upperClosure_pro_denote_iff (V := valuation (Conflict excl) V)
    (fun _ ↦ mem_upperClosure_upperPolar_conflict_iff hs h) φ

-- the worlds of the canonical model are the maximal consistent sets of literals
theorem maximalCompat_excl {α : Type*} {w : Set (α × Bool)}
    (hw : Maximal (· ∈ Canonical.possible) w) : MaximalCompat Canonical.excl w :=
  fun _ hu x hx ↦ (Canonical.mem_or_mirror_mem_of_maximal hw x).resolve_right fun hm ↦
    hu (Canonical.conflict_excl_iff.2 ⟨x, hx, hm⟩)

end PlebaniRosellaSaitta2022
