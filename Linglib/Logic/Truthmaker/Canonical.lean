module

public import Linglib.Logic.Truthmaker.Containment
public import Linglib.Logic.Truthmaker.Exclusion

/-!
# The canonical state space

The states of the canonical space over atoms `α` are the sets of literals, pairs of an atom and a
polarity, ordered by inclusion. The mirror image of a literal has the same atom and the opposite
polarity, a state is possible when it contains no literal together with its mirror image, and a
literal excludes its mirror image.

## Main definitions

* `Truthmaker.Canonical.mirror`: the literal with the same atom and the opposite polarity.
* `Truthmaker.Canonical.possible`: the consistent sets of literals.
* `Truthmaker.Canonical.atom`: the proposition verified by the assertion of an atom and falsified
  by its denial.
* `Truthmaker.Canonical.excl`: the exclusion relation between a literal and its mirror image.

## Main results

* `Truthmaker.Canonical.maximal_possible_iff`: the worlds contain exactly one of each literal and
  its mirror image.
* `Truthmaker.Canonical.exists_le_maximal_possible`: every possible state is part of a world.
* `Truthmaker.Canonical.subjectMatter_disj_compl_atom_injective`: distinct atoms give excluded
  middles with distinct subject-matters.
* `Truthmaker.Canonical.possible_excl`: the states possible under canonical exclusion are the
  consistent sets of literals.
* `Truthmaker.Canonical.possibleFusion_excl`: canonical exclusion satisfies Possible Fusion.

## References

* [K. Fine, *A Theory of Truthmaker Content I: Conjunction, Disjunction and Negation*
  (2017)][fine-2017a]
* [M. Plebani, G. Rosella and V. Saitta, *Truthmakers, Incompatibility, and Modality*
  (2022)][plebani-rosella-saitta-2022]
-/

@[expose] public section

open SetFamily
open scoped Bilattice
open Bilattice.Product (mk)

namespace Truthmaker.Canonical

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

/-! ### Exclusion -/

/-- In the canonical space a literal excludes its mirror image and nothing else holds. -/
def excl (s t : Set (α × Bool)) : Prop :=
  ∃ x, s = {x} ∧ t = {mirror x}

instance : Std.Symm (excl (α := α)) :=
  ⟨fun _ _ ⟨x, hs, ht⟩ ↦ ⟨mirror x, ht, by rw [hs, mirror_mirror]⟩⟩

theorem conflict_excl_iff {s t : Set (α × Bool)} :
    Conflict excl s t ↔ ∃ x ∈ s, mirror x ∈ t := by
  constructor
  · rintro ⟨_, h₁, _, h₂, x, rfl, rfl⟩
    exact ⟨x, h₁ rfl, h₂ rfl⟩
  · rintro ⟨x, hx₁, hx₂⟩
    exact ⟨{x}, Set.singleton_subset_iff.2 hx₁, _, Set.singleton_subset_iff.2 hx₂, x, rfl, rfl⟩

/-- The states possible under canonical exclusion are the consistent sets of literals. -/
theorem possible_excl : Truthmaker.possible (excl (α := α)) = possible :=
  SetLike.ext fun _ ↦ by
    simp [Truthmaker.mem_possible, conflict_excl_iff, Canonical.mem_possible]

theorem possibleFusion_excl : PossibleFusion (excl (α := α)) := by
  intro s hs t ht hc
  rw [possible_excl] at hs ht ⊢
  rw [conflict_excl_iff] at hc
  rintro x (hx | hx) (hx' | hx')
  · exact hs x hx hx'
  · exact hc ⟨x, hx, hx'⟩
  · exact hc ⟨mirror x, hx', by rwa [mirror_mirror]⟩
  · exact ht x hx hx'

end Truthmaker.Canonical
