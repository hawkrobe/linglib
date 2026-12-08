module

public import Linglib.Core.Relation.SetRel
public import Linglib.Logic.Temporal.PartitionScheme
public import Linglib.Logic.Temporal.Allen
public import Linglib.Logic.Temporal.PointAlgebra

/-!
# The interval algebra

An element of the interval algebra is a set of relations, the ways in which one interval of a
linear order may stand to another, read as their disjunction. Intervals may be points, so the
relations are the twenty-six of Vilain's calculus of points and intervals, Ligozat's
$A(\{1, 2\})$, of which the thirteen between intervals that are not points are Allen's. The
elements form a Boolean algebra with a converse, which reads each relation from the second interval
to the first, and a reversal, which reads it on reversed time.

Each element is a relation between intervals, holding of two intervals when their Allen relation
is one of its members. Reading elements as relations preserves the Boolean operations and takes
the converse to the converse relation, and on an order with four points it is faithful: the
relations of two elements are ordered as the elements are. In the terms of Ligozat and Renz the
relations are the basic relations of the partition scheme of intervals, and the relation of
an element is its reading in that scheme.

The elements that tense and aspect use are defined by comparisons of endpoints: precedence,
containment, overlap, and the relations of a final and of a nonfinal subinterval. The point
algebra gives elements in two ways: by the position of one interval relative to another, before
it, after it or overlapping it, and as the relations between point intervals whose points compare
as an element of the point algebra allows.

## Main definitions

* `IntervalAlgebra`: sets of relations between intervals.
* `IntervalAlgebra.toSetRel`: the relation of an element.
* `IntervalAlgebra.toSetRelHom`, `IntervalAlgebra.toSetRelEmbedding`: reading as relations, as a
  bounded lattice homomorphism and, given four points, as an order embedding.
* `IntervalAlgebra.scheme`: the partition scheme of the intervals of a linear order.
* `IntervalAlgebra.dual`: an element on reversed time.
* `IntervalAlgebra.precedes`, `IntervalAlgebra.le`, `IntervalAlgebra.overlaps`,
  `IntervalAlgebra.nonfinalSubinterval`: precedence, containment, overlap and the relation of a
  nonfinal subinterval, among the named elements.
* `IntervalAlgebra.ofPosition`: the relations whose position is one of an element of the point
  algebra.
* `IntervalAlgebra.pure`: the relations between point intervals that an element of the point
  algebra allows.

## Main results

* `IntervalAlgebra.toSetRel_subset_toSetRel_iff`: on an order with four points the relations of
  two elements are ordered as the elements are.
* `IntervalAlgebra.toSetRel_inv`: the relation of the converse is the converse relation.
* `IntervalAlgebra.toSetRel_eq_rel`: the relation of an element is its reading in the partition
  scheme.

## Implementation notes

The named elements are irreducible, so that elaboration, which never needs their values, does not
compute them. Each is the set of relations satisfying a predicate on the comparisons of their
endpoints.

## References

* [allen-1983]
* [vilain-kautz-1986]
* [ligozat-1991]
* [ligozat-renz-2004]
-/

@[expose] public section

/-- An element of the interval algebra is a set of Allen relations, the ways in which one interval
may stand to another. -/
def IntervalAlgebra : Type := Finset Allen.Relation
deriving DecidableEq, BooleanAlgebra, Membership, Singleton, Insert

namespace IntervalAlgebra

open SetRel Allen

variable {C D : IntervalAlgebra} {r : Relation}

instance : DecidablePred (· ∈ C) := fun r ↦ Finset.decidableMem r C

instance : DecidableLE IntervalAlgebra := fun (C D : Finset Relation) ↦
  inferInstanceAs (Decidable (C ⊆ D))

instance : DecidableLT IntervalAlgebra := fun (C D : Finset Relation) ↦
  inferInstanceAs (Decidable (C ⊂ D))

@[ext] theorem ext (h : ∀ r, r ∈ C ↔ r ∈ D) : C = D := Finset.ext h

@[simp] theorem mem_sup : r ∈ C ⊔ D ↔ r ∈ C ∨ r ∈ D := Finset.mem_union

@[simp] theorem mem_inf : r ∈ C ⊓ D ↔ r ∈ C ∧ r ∈ D := Finset.mem_inter

/-- The relations that satisfy a predicate. -/
def ofPred (p : Relation → Prop) [DecidablePred p] : IntervalAlgebra := Finset.univ.filter p

@[simp] theorem mem_ofPred {p : Relation → Prop} [DecidablePred p] : r ∈ ofPred p ↔ p r :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ r))

theorem notMem_bot : r ∉ (⊥ : IntervalAlgebra) := Finset.notMem_empty r

theorem not_disjoint_iff : ¬ Disjoint C D ↔ ∃ r ∈ C, r ∈ D := Finset.not_disjoint_iff

/-! ### The relation of an element -/

section LinearOrder

variable {T : Type*} [LinearOrder T]

/-- The relation of an element relates an interval to the intervals that stand to it in one of
the element's relations. -/
def toSetRel (C : IntervalAlgebra) : SetRel (NonemptyInterval T) (NonemptyInterval T) :=
  {p | relation p.snd p.fst ∈ C}

variable {i j : NonemptyInterval T}

@[simp] theorem mem_toSetRel : (j, i) ∈ toSetRel C ↔ relation i j ∈ C := .rfl

instance : Decidable ((j, i) ∈ toSetRel C) := inferInstanceAs (Decidable (relation i j ∈ C))

@[simp] theorem toSetRel_bot : (toSetRel ⊥ : SetRel (NonemptyInterval T) _) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ notMem_bot h

theorem toSetRel_sup (C D : IntervalAlgebra) :
    (toSetRel (C ⊔ D) : SetRel (NonemptyInterval T) _) = toSetRel C ∪ toSetRel D := by
  ext ⟨j, i⟩
  simp

@[gcongr] theorem toSetRel_mono (h : C ≤ D) :
    (toSetRel C : SetRel (NonemptyInterval T) _) ⊆ toSetRel D :=
  fun _ hp ↦ h hp

/-- The relation of an element is its preimage under the classification of a pair of intervals
by their relation. -/
theorem toSetRel_eq_preimage (C : IntervalAlgebra) :
    (toSetRel C : SetRel (NonemptyInterval T) _) =
      (fun p : NonemptyInterval T × NonemptyInterval T ↦ relation p.snd p.fst) ⁻¹' {r | r ∈ C} :=
  rfl

@[simp] theorem toSetRel_top : (toSetRel ⊤ : SetRel (NonemptyInterval T) _) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦ Finset.mem_univ (relation p.snd p.fst)

theorem toSetRel_inf (C D : IntervalAlgebra) :
    (toSetRel (C ⊓ D) : SetRel (NonemptyInterval T) _) = toSetRel C ∩ toSetRel D := by
  ext ⟨j, i⟩
  simp

theorem toSetRel_compl (C : IntervalAlgebra) :
    (toSetRel Cᶜ : SetRel (NonemptyInterval T) _) = (toSetRel C)ᶜ := by
  ext ⟨j, i⟩
  exact Finset.mem_compl

/-- Reading an element as a relation preserves joins, meets, top and bottom. -/
def toSetRelHom :
    BoundedLatticeHom IntervalAlgebra (SetRel (NonemptyInterval T) (NonemptyInterval T)) where
  toFun := toSetRel
  map_sup' := toSetRel_sup
  map_inf' := toSetRel_inf
  map_top' := toSetRel_top
  map_bot' := toSetRel_bot

@[simp] theorem coe_toSetRelHom :
    ⇑(toSetRelHom (T := T)) = toSetRel := rfl

/-- On an order with four points every relation is that of some two intervals. -/
theorem surjective_relation (f : Fin 4 ↪o T) :
    Function.Surjective fun p : NonemptyInterval T × NonemptyInterval T ↦ relation p.snd p.fst :=
  fun r ↦ let ⟨i, j, h⟩ := exists_relation_eq r
    ⟨(j.map f.toOrderHom, i.map f.toOrderHom), (relation_map f i j).trans h⟩

/-- On an order with four points the relations of two elements are ordered as the elements
are. -/
theorem toSetRel_subset_toSetRel_iff (f : Fin 4 ↪o T) :
    (toSetRel C : SetRel (NonemptyInterval T) _) ⊆ toSetRel D ↔ C ≤ D := by
  rw [toSetRel_eq_preimage, toSetRel_eq_preimage,
    (surjective_relation f).preimage_subset_preimage_iff]
  exact Iff.rfl

/-- One element's relation lies in another's on every linear order exactly when the element lies
in the other. -/
theorem forall_toSetRel_subset_iff :
    (∀ (T : Type) [LinearOrder T], (toSetRel C : SetRel (NonemptyInterval T) _) ⊆ toSetRel D) ↔
      C ≤ D :=
  ⟨fun h ↦ (toSetRel_subset_toSetRel_iff (RelEmbedding.refl _)).1 (h (Fin 4)),
    fun h _ _ ↦ toSetRel_mono h⟩

/-- On an order with four points, reading elements as relations is an order embedding. -/
def toSetRelEmbedding (f : Fin 4 ↪o T) :
    IntervalAlgebra ↪o SetRel (NonemptyInterval T) (NonemptyInterval T) :=
  .ofMapLEIff toSetRel fun _ _ ↦ toSetRel_subset_toSetRel_iff f

@[simp] theorem coe_toSetRelEmbedding (f : Fin 4 ↪o T) : ⇑(toSetRelEmbedding f) = toSetRel :=
  rfl

theorem toSetRel_injective (f : Fin 4 ↪o T) :
    Function.Injective (toSetRel : IntervalAlgebra → SetRel (NonemptyInterval T) _) :=
  fun _ _ h ↦ le_antisymm ((toSetRel_subset_toSetRel_iff f).1 h.subset)
    ((toSetRel_subset_toSetRel_iff f).1 h.superset)

end LinearOrder

/-! ### The partition scheme of intervals -/

/-- The partition scheme of the intervals of a linear order: two intervals stand in one of the
relations of Allen. -/
def scheme (T : Type*) [LinearOrder T] : PartitionScheme (NonemptyInterval T) Relation where
  index p := relation p.snd p.fst
  inv := Relation.inv
  index_swap _ := (inv_relation _ _).symm

/-- The relation of an element is the relation of its Allen relations in the scheme. -/
theorem toSetRel_eq_rel {T : Type*} [LinearOrder T] (C : IntervalAlgebra) :
    (toSetRel C : SetRel (NonemptyInterval T) _) = (scheme T).rel {r | r ∈ C} := rfl

/-! ### Converse -/

/-- The converse reads each relation from the second interval to the first. -/
instance : Inv IntervalAlgebra :=
  ⟨fun C ↦ Finset.map (Function.Involutive.toPerm _ Relation.inv_inv).toEmbedding C⟩

@[simp] theorem mem_inv : r ∈ C⁻¹ ↔ r.inv ∈ C := Finset.mem_map_equiv

instance : InvolutiveInv IntervalAlgebra where
  inv_inv C := by
    ext r
    simp

theorem toSetRel_inv {T : Type*} [LinearOrder T] (C : IntervalAlgebra) :
    (toSetRel C⁻¹ : SetRel (NonemptyInterval T) _) = (toSetRel C).inv := by
  ext ⟨i, j⟩
  simp

/-! ### Reversed time -/

/-- The element on reversed time. -/
def dual (C : IntervalAlgebra) : IntervalAlgebra :=
  Finset.map (Function.Involutive.toPerm _ Relation.dual_dual).toEmbedding C

@[simp] theorem mem_dual {C : IntervalAlgebra} {r : Relation} : r ∈ dual C ↔ r.dual ∈ C :=
  Finset.mem_map_equiv

@[simp] theorem dual_dual (C : IntervalAlgebra) : dual (dual C) = C := by
  ext r; simp

/-- Two intervals stand in an element on reversed time exactly when they stand in its dual. -/
theorem mem_toSetRel_dual {T : Type*} [LinearOrder T] {i j : NonemptyInterval T} :
    (j.dual, i.dual) ∈ toSetRel C ↔ (j, i) ∈ toSetRel (dual C) := by
  simp

/-! ### Named elements -/

/-- The first interval ends before the second starts. -/
@[irreducible]
def precedes : IntervalAlgebra := ofPred (·.sndFst = .lt)

/-- The first interval ends no later than the second starts. -/
@[irreducible]
def isBefore : IntervalAlgebra := ofPred (·.sndFst ≠ .gt)

/-- The first interval lies within the second. -/
@[irreducible]
def le : IntervalAlgebra := ofPred fun r ↦ r.fstFst ≠ .lt ∧ r.sndSnd ≠ .gt

/-- The first interval lies within the second and is not the whole of it. -/
@[irreducible]
def lt : IntervalAlgebra := le ⊓ ofPred fun r ↦ r.fstFst = .gt ∨ r.sndSnd = .lt

/-- The two intervals overlap. -/
@[irreducible]
def overlaps : IntervalAlgebra := ofPred fun r ↦ r.fstSnd ≠ .gt ∧ r.sndFst ≠ .lt

/-- The first interval starts within the second. -/
@[irreducible]
def startsWithin : IntervalAlgebra := ofPred fun r ↦ r.fstFst ≠ .lt ∧ r.fstSnd ≠ .gt

/-- The first interval lies within the second and ends with it. -/
@[irreducible]
def finalSubinterval : IntervalAlgebra := ofPred fun r ↦ r.fstFst ≠ .lt ∧ r.sndSnd = .eq

/-- The first interval lies within the second and ends before it. -/
@[irreducible]
def nonfinalSubinterval : IntervalAlgebra :=
  ofPred fun r ↦ r.fstFst ≠ .lt ∧ r.sndSnd = .lt

/-- The first interval starts no earlier than the second: no part of it precedes the second. -/
@[irreducible]
def startsNoEarlier : IntervalAlgebra := ofPred (·.fstFst ≠ .lt)

/-- The first interval ends no later than the second: no part of it follows the second. -/
@[irreducible]
def endsNoLater : IntervalAlgebra := ofPred (·.sndSnd ≠ .gt)

/-- Containment is starting no earlier and ending no later. -/
theorem le_eq_startsNoEarlier_inf_endsNoLater : le = startsNoEarlier ⊓ endsNoLater := by
  ext r; simp [le, startsNoEarlier, endsNoLater]

/-- Ending no later is starting no earlier on reversed time. -/
theorem dual_startsNoEarlier : dual startsNoEarlier = endsNoLater := by
  ext r; simp [startsNoEarlier, endsNoLater, Relation.dual, Comparisons.dual]

theorem dual_endsNoLater : dual endsNoLater = startsNoEarlier := by
  ext r; simp [startsNoEarlier, endsNoLater, Relation.dual, Comparisons.dual]

/-- Containment is the same on reversed time. -/
theorem dual_le : dual le = le := by
  ext r; simp [le, Relation.dual, Comparisons.dual, and_comm]

/-- Precedence on reversed time is its converse. -/
theorem dual_precedes : dual precedes = precedes⁻¹ := by
  ext r; simp [precedes, Relation.dual, Comparisons.dual, Relation.inv, Comparisons.swap]

theorem finalSubinterval_le_endsNoLater : finalSubinterval ≤ endsNoLater := fun r hr ↦ by
  rw [finalSubinterval, mem_ofPred] at hr
  rw [endsNoLater, mem_ofPred, hr.2]
  exact nofun

/-- The relations whose position is one of `C`. -/
@[irreducible]
def ofPosition (C : PointAlgebra) : IntervalAlgebra := ofPred (·.position ∈ C)

theorem ofPosition_one : ofPosition 1 = overlaps := by
  ext r; simp only [ofPosition, overlaps, mem_ofPred, Relation.position]
  split_ifs <;> simp_all [PointAlgebra.mem_one]

theorem ofPosition_lt : ofPosition {.lt} = precedes := by
  ext r; simp only [ofPosition, precedes, mem_ofPred, Relation.position]
  split_ifs <;> simp_all

section LinearOrder

variable {T : Type*} [LinearOrder T] {i j : NonemptyInterval T}

@[simp] theorem relation_mem_precedes : relation i j ∈ precedes ↔ i.Precedes j := by
  rw [precedes, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.Precedes, compare_lt_iff_lt]

@[simp] theorem relation_mem_isBefore : relation i j ∈ isBefore ↔ i.snd ≤ j.fst := by
  rw [isBefore, mem_ofPred]
  simp [relation, ofEndpoints, compare_le_iff_le]

@[simp] theorem relation_mem_le : relation i j ∈ le ↔ i ≤ j := by
  rw [le, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.le_def, compare_le_iff_le, compare_ge_iff_ge]

@[simp] theorem relation_mem_lt : relation i j ∈ lt ↔ i < j := by
  rw [NonemptyInterval.lt_def, ← relation_mem_le, lt, mem_inf, mem_ofPred]
  simp [relation, ofEndpoints, compare_gt_iff_gt, compare_lt_iff_lt]

@[simp] theorem relation_mem_startsNoEarlier :
    relation i j ∈ startsNoEarlier ↔ j.fst ≤ i.fst := by
  rw [startsNoEarlier, mem_ofPred]
  simp [relation, ofEndpoints, compare_ge_iff_ge]

@[simp] theorem relation_mem_endsNoLater : relation i j ∈ endsNoLater ↔ i.snd ≤ j.snd := by
  rw [endsNoLater, mem_ofPred]
  simp [relation, ofEndpoints, compare_le_iff_le]

@[simp] theorem relation_mem_overlaps : relation i j ∈ overlaps ↔ i.Overlaps j := by
  rw [overlaps, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.Overlaps, compare_le_iff_le, compare_ge_iff_ge]

@[simp] theorem relation_mem_startsWithin : relation i j ∈ startsWithin ↔ i.fst ∈ j := by
  rw [startsWithin, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.mem_def, compare_le_iff_le, compare_ge_iff_ge]

@[simp] theorem relation_mem_finalSubinterval :
    relation i j ∈ finalSubinterval ↔ i.FinalSubinterval j := by
  rw [finalSubinterval, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.FinalSubinterval, compare_lt_iff_lt]

@[simp] theorem relation_mem_nonfinalSubinterval :
    relation i j ∈ nonfinalSubinterval ↔ i.NonfinalSubinterval j := by
  rw [nonfinalSubinterval, mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.NonfinalSubinterval, compare_lt_iff_lt]

@[simp] theorem relation_mem_ofPosition {C : PointAlgebra} :
    relation i j ∈ ofPosition C ↔ i.position j ∈ C := by
  rw [ofPosition, mem_ofPred, position_relation]

theorem mem_toSetRel_precedes : (j, i) ∈ toSetRel precedes ↔ i.Precedes j :=
  relation_mem_precedes

theorem mem_toSetRel_overlaps : (j, i) ∈ toSetRel overlaps ↔ i.Overlaps j :=
  relation_mem_overlaps

theorem mem_toSetRel_le : (j, i) ∈ toSetRel le ↔ i ≤ j := relation_mem_le

/-- The relation of containment is the order of intervals. -/
theorem toSetRel_le :
    (toSetRel le : SetRel (NonemptyInterval T) _) = {x | x.snd ≤ x.fst} :=
  Set.ext fun _ ↦ mem_toSetRel_le

/-- The relation of the converse of containment is the converse order of intervals. -/
theorem toSetRel_inv_le :
    (toSetRel le⁻¹ : SetRel (NonemptyInterval T) _) = {x | x.fst ≤ x.snd} := by
  rw [toSetRel_inv, toSetRel_le]
  rfl

theorem mem_toSetRel_ofPosition {C : PointAlgebra} :
    (j, i) ∈ toSetRel (ofPosition C) ↔ i.position j ∈ C :=
  relation_mem_ofPosition

instance : (toSetRel precedes : SetRel (NonemptyInterval T) _).IsTrans :=
  ⟨fun _ _ _ h₁ h₂ ↦ relation_mem_precedes.2
    (NonemptyInterval.precedes_trans (relation_mem_precedes.1 h₂) (relation_mem_precedes.1 h₁))⟩

/-- Precedence relates two intervals through a third exactly when time is dense. -/
theorem toSetRel_precedes_subset_comp_self_iff :
    (toSetRel precedes : SetRel (NonemptyInterval T) _) ⊆ toSetRel precedes ○ toSetRel precedes ↔
      DenselyOrdered T where
  mp h := ⟨fun a b hab ↦
    let ⟨c, h₁, h₂⟩ := @h (.pure b, .pure a) (relation_mem_precedes.2 hab)
    ⟨c.fst, relation_mem_precedes.1 h₂, c.fst_le_snd.trans_lt (relation_mem_precedes.1 h₁)⟩⟩
  mpr _ := fun _ h ↦ let ⟨u, hu, hu'⟩ := exists_between (relation_mem_precedes.1 h)
    ⟨.pure u, relation_mem_precedes.2 hu', relation_mem_precedes.2 hu⟩

/-- On dense time the composite of precedence with itself is precedence. -/
theorem toSetRel_precedes_comp_self [DenselyOrdered T] :
    (toSetRel precedes ○ toSetRel precedes : SetRel (NonemptyInterval T) _) =
      toSetRel precedes :=
  subset_antisymm SetRel.comp_subset_self (toSetRel_precedes_subset_comp_self_iff.2 ‹_›)

end LinearOrder

/-! ### Points

The point algebra embeds as the relations between point intervals. -/

/-- The relations between point intervals whose points compare as `C` allows. -/
@[irreducible]
def pure (C : PointAlgebra) : IntervalAlgebra :=
  ofPred fun r ↦ r.firstShape = .eq ∧ r.secondShape = .eq ∧ r.fstFst ∈ C

theorem mem_pure {C : PointAlgebra} :
    r ∈ pure C ↔ r.firstShape = .eq ∧ r.secondShape = .eq ∧ r.fstFst ∈ C := by
  rw [pure, mem_ofPred]

section LinearOrder

variable {T : Type*} [LinearOrder T] {i j : NonemptyInterval T}

@[simp] theorem relation_mem_pure {C : PointAlgebra} :
    relation i j ∈ pure C ↔ i.IsPoint ∧ j.IsPoint ∧ compare i.fst j.fst ∈ C := by
  simp [mem_pure, relation, ofEndpoints, NonemptyInterval.IsPoint]

end LinearOrder

end IntervalAlgebra
