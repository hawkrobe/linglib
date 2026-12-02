module

public import Linglib.Semantics.Quantifier.Generic
public import Linglib.Core.Order.Filter.AtBotOn

/-!
# Krifka et al. (1995): the semantics of the generic operator

[krifka-etal-1995] compare analyses of the operator GEN of characterizing sentences. Three of
them are stated here over a type `X` of cases, with restrictors and matrices sets of cases.

On *relevant quantification* GEN quantifies universally over the cases of the restrictor in a
contextually given set, the selection of a fixed set. Any generic is then true under some
restriction, that to the cases of its own matrix. On the *prototype* analysis GEN quantifies over
the typical cases of the restrictor, where typicality is any selection. Two generics with one
restrictor whose matrices are disjoint on it then leave the restrictor no typical case, so that
every generic with that restrictor is true.

On the *modal* analysis GEN is evaluated with a modal base `B` and an ordering source `p`. The
matrix `S` is necessary from a case `u` when some case of `B` at least as normal as `u` has `S`
holding of every case at least as normal as it, and `modalGen B p R S` holds when `S` is necessary
from every case of `R` in `B`. With the trivial restrictor this is the paper's **must**, which is
Kratzer's necessity when the modal base is closed under more normal cases. The restrictor only
selects the cases to start from, so the modal GEN weakens with its restrictor, is the GEN of no
selection, and over incomparable most normal cases does not conjoin its matrices. When the
ordering source ranks worlds, one world at least as normal as the rest must have every individual
of the restrictor satisfy the matrix at once.

## Implementation notes

* The individuals that the paper binds in the restrictor and the worlds of its modal base are
  one type of cases here, a pair of an individual and a world in the intended models, ordered by
  the ordering source on the world with the individual held fixed.
* `modalGen` follows the printed clause, in which only the first quantifier is restricted by the
  restrictor, the second by the modal base, and the third by neither. The conditional whose
  antecedent restricts the modal base throughout is `Conditional.variablyStrictImp`. The rule of
  [heim-1982] that the paper compares its clause with quantifies over the accessible cases of
  the restrictor at least as normal as every other, which on a total preorder are the normal
  cases of `(Selection.minimals p).comp (Selection.restrict B)`.

## TODO

* The situation-semantic and nonmonotonic analyses of the same section are not formalized.
* The universal analysis is said to be too weak as well as too strong: a universal generalization
  can hold by accident where the generic fails. Only the second half is stated here.

## References

* [krifka-etal-1995]
* [heim-1982]
* [kratzer-1981]
-/

@[expose] public section

namespace KrifkaEtAl1995

open Quantifier Nonmonotonic Set
open scoped Filter

variable {X : Type*} {N : Selection X} {B R R' S S' : Set X} {p : Preorder X}

/-! ### Relevant quantification and prototypes -/

-- (74)
theorem exists_mem_gen_not_subset :
    ∃ (N : Selection Bool) (R S : Set Bool), N.gen R S ∧ ¬ R ⊆ S :=
  ⟨.restrict {true}, univ, {true}, fun _ hx ↦ hx.1,
    fun h ↦ Bool.false_ne_true (h (mem_univ false))⟩

-- (79): restricted to the cases of its own matrix, every generic is true
theorem gen_restrict_self : (Selection.restrict S).gen R S :=
  inter_subset_left

/-- (82): two generics with one restrictor whose matrices are disjoint on it make every generic
with that restrictor true. -/
theorem gen_of_disjoint (hS : N.gen R S) (hS' : N.gen R S') (h : Disjoint (R ∩ S) S')
    (T : Set X) : N.gen R T := by
  simp [N.select_eq_empty_of_disjoint hS hS' h]

/-! ### The modal analysis -/

/-- The cases from which the matrix `S` is necessary relative to a modal base `B` and an ordering
source `p`: those with a case in `B` at least as normal, every case at least as normal as which
is a case of `S`. -/
def necessary (B : Set X) (p : Preorder X) (S : Set X) : Set X :=
  {u | ∃ v ∈ B, p.le v u ∧ ∀ w, p.le w v → w ∈ S}

/-- (86): GEN over a modal base `B` and an ordering source `p` holds when the matrix is necessary
from every case of the restrictor in `B`. -/
def modalGen (B : Set X) (p : Preorder X) : Quantifier.Det X :=
  fun R S ↦ Quantifier.Det.every (B ∩ R) (necessary B p S)

theorem modalGen_iff :
    modalGen B p R S ↔ ∀ u ∈ B ∩ R, ∃ v ∈ B, p.le v u ∧ ∀ w, p.le w v → w ∈ S := Iff.rfl

theorem monotone_necessary : Monotone (necessary B p) :=
  fun _ _ h _ ⟨v, hv, hvu, hvS⟩ ↦ ⟨v, hv, hvu, fun w hw ↦ h (hvS w hw)⟩

theorem scopeMonotone_modalGen : (modalGen B p).ScopeMonotone :=
  fun _ _ _ h hS ↦ hS.trans (monotone_necessary h)

theorem restrictorAntitone_modalGen : (modalGen B p).RestrictorAntitone :=
  fun _ _ _ h hR ↦ (inter_subset_inter_right B h).trans hR

/-- The necessity operator **must** of the modal analysis is GEN with the trivial restrictor.
When the modal base is closed under more normal cases it is necessity in the sense of
[kratzer-1981], which looks only at cases of the modal base. -/
theorem modalGen_univ_iff_mem_atBotOn (hB : ∀ ⦃u v⦄, u ∈ B → p.le v u → v ∈ B) :
    modalGen B p univ S ↔ S ∈ atBotOn[p] B := by
  rw [Filter.mem_atBotOn]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, hv, hvu, hvS⟩ := h (a := u) ⟨hu, mem_univ u⟩
    exact ⟨v, hv, hvu, fun w _ hw ↦ hvS w hw⟩
  · obtain ⟨v, hv, hvu, hvS⟩ := h u hu.1
    exact ⟨v, hv, hvu, fun w hw ↦ hvS w (hB hv hw) hw⟩

/-- (100), (101): when cases are pairs of an individual and a world, comparable only for one
individual, and each individual's case at one world is at least as normal as its other cases, a
generic on the modal analysis makes every individual of the restrictor satisfy the matrix at that
one world. -/
theorem mem_of_modalGen_of_forall_le {E W : Type*} {p : Preorder (E × W)} {w₀ : W}
    {B R S : Set (E × W)} (hfix : ∀ ⦃x x' : E⦄ ⦃w w' : W⦄, p.le (x, w) (x', w') → x = x')
    (hw₀ : ∀ x w, p.le (x, w₀) (x, w)) (h : modalGen B p R S) {x : E} {w : W}
    (hx : (x, w) ∈ B ∩ R) : (x, w₀) ∈ S := by
  obtain ⟨⟨x', w'⟩, -, hvu, hvS⟩ := h hx
  obtain rfl := hfix hvu
  exact hvS _ (hw₀ x' w')

/-- The modal analysis is the GEN of no normality: over two cases of which the more normal is not
a case of the restrictor, a matrix true of that case alone holds and the empty matrix does not. -/
theorem not_exists_gen_eq_modalGen :
    ¬ ∃ N : Selection Bool, N.gen = modalGen univ inferInstance := by
  rintro ⟨N, hN⟩
  have h : N.gen {true} {false} := by
    rw [hN]
    exact fun u _ ↦ ⟨false, trivial, Bool.false_le u, fun w hw ↦ le_bot_iff.1 hw⟩
  have h' : N.gen {true} ∅ := fun x hx ↦
    Bool.noConfusion ((N.select_subset _ hx).symm.trans (h hx))
  rw [hN] at h'
  obtain ⟨v, -, -, hv⟩ := h' (a := true) ⟨trivial, rfl⟩
  exact hv v le_rfl

/-- Over a preorder with incomparable most normal cases, two matrices can each hold on the modal
analysis while their intersection does not. -/
theorem exists_modalGen_not_inter :
    ∃ R S S' : Set (Set Bool),
      modalGen {s | s.Nonempty} inferInstance R S ∧ modalGen {s | s.Nonempty} inferInstance R S' ∧
        ¬ modalGen {s | s.Nonempty} inferInstance R (S ∩ S') := by
  refine ⟨{univ}, {s | s ⊆ {true}}, {s | s ⊆ {false}}, ?_, ?_, fun h ↦ ?_⟩
  · rintro u ⟨-, rfl⟩
    exact ⟨{true}, singleton_nonempty _, subset_univ _, fun _ hw ↦ hw⟩
  · rintro u ⟨-, rfl⟩
    exact ⟨{false}, singleton_nonempty _, subset_univ _, fun _ hw ↦ hw⟩
  obtain ⟨v, ⟨x, hx⟩, -, hv⟩ := h (a := univ) ⟨univ_nonempty, rfl⟩
  exact Bool.noConfusion ((hv v le_rfl).1 hx ▸ (hv v le_rfl).2 hx)

end KrifkaEtAl1995
