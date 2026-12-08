module

public import Linglib.Logic.Temporal.IntervalAlgebra.Basic
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sort

/-!
# Composition in the interval algebra

The product `C * D` of two elements of the interval algebra relates an interval to a third when
the third stands to some second interval in `D` and the second stands to the first in `C`. It is
read off the intervals among six points, where it is the weak composition of Ligozat and Renz in
the partition scheme of those intervals. Its unit is equality, and with the join as sum the
elements form an idempotent semiring.

On any linear order the composite of the relations of two elements lies in the relation of their
product, and the two are equal for all elements exactly when the order is dense without
endpoints, where the middle interval of a configuration of endpoints can be placed between any two
intervals that stand as its outer ones do. Reading elements as relations on the rationals is then
faithful and exact, so each law of composition is a law of relations: the product is associative
and distributes over joins, the converse reverses it, containment is transitive, and precedence
and the relation of a nonfinal subinterval are closed under shrinking an interval. The embedding
of the point algebra preserves products. The product of a list of elements holds between two
intervals when a path of intervals realizes the list, each standing to the one before it as the
next element says, and on dense time without endpoints only then.

## Main definitions

* `IntervalAlgebra.mul`: the product, read off the intervals of six points.
* `IntervalAlgebra.pureHom`: the embedding of the point algebra, preserving sums and products.
* `IntervalAlgebra.HoldsAlong`: a path of intervals realizing a list of elements.

## Main results

* `IntervalAlgebra.mul_eq_weakComp`: the product is weak composition among the intervals of six
  points.
* `IntervalAlgebra.toSetRel_comp_subset`: the composite of the relations of two elements lies in
  the relation of their product.
* `IntervalAlgebra.toSetRel_mul`: on dense time without endpoints the relation of a product is the
  composite of the relations.
* `IntervalAlgebra.toSetRel_mul_iff`: the relation of every product is the composite of the
  relations exactly on dense time without endpoints.
* `IntervalAlgebra.pure_mul`: the embedding of the point algebra preserves products.
* `IntervalAlgebra.mem_toSetRel_prod_iff`: on dense time without endpoints the product of a list
  holds of two intervals exactly when a path realizes it.

## Implementation notes

The sum of the semiring is the join. The product is read off the intervals among six points,
placing a second interval only beside first intervals that stand to it in the second element,
which keeps it small enough for `decide +kernel`. Each law of the semiring is proved on the
relations of the rationals, where reading is faithful and exact, as Ligozat and Renz observe that
a partition scheme whose weak composition is composition gives a relation algebra.

## References

* [allen-1983]
* [vilain-kautz-1986]
* [ligozat-renz-2004]
-/

@[expose] public section

namespace IntervalAlgebra

open SetRel
open NonemptyInterval (Relation relation exists_relation_eq inv_relation
  relation_eq_of_mem_partialIso exists_partialIso_of_relation_eq)
open NonemptyInterval.Comparisons (ofEndpoints ofEndpoints_map)

variable {C D : IntervalAlgebra} {r : Relation}

/-! ### Composition -/

/-- The unit is equality of intervals. -/
instance : One IntervalAlgebra :=
  ⟨ofPred fun r ↦ r.fstFst = .eq ∧ r.sndSnd = .eq⟩

/-- The product of two elements: the relations of an interval to a third compatible with its
standing in `D` to a second that stands in `C` to the third, read off the intervals among six
points. -/
@[irreducible] protected def mul (C D : IntervalAlgebra) : IntervalAlgebra :=
  ((Finset.univ : Finset (NonemptyInterval (Fin 6) × NonemptyInterval (Fin 6))).filter
      fun x ↦ relation x.fst x.snd ∈ D).biUnion fun x ↦
    ((Finset.univ : Finset (NonemptyInterval (Fin 6))).filter fun y ↦ relation x.snd y ∈ C).image
      (relation x.fst)

/-- `C * D` holds of an interval and a third when the third stands to some second in `D` and the
second to the interval in `C`. -/
instance : Mul IntervalAlgebra := ⟨IntervalAlgebra.mul⟩

theorem mem_mul : r ∈ C * D ↔ ∃ i j k : NonemptyInterval (Fin 6),
    relation i j ∈ D ∧ relation j k ∈ C ∧ relation i k = r := by
  rw [show C * D = IntervalAlgebra.mul C D from rfl, IntervalAlgebra.mul]
  change r ∈ Finset.biUnion _ _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, hC, k, hD, h⟩ ↦ ⟨i, j, k, hC, hD, h⟩,
    fun ⟨i, j, k, hC, hD, h⟩ ↦ ⟨i, j, hC, k, hD, h⟩⟩

/-- The product of two elements is their weak composition among the intervals of six points, in
the partition scheme of [ligozat-renz-2004]. -/
theorem mul_eq_weakComp (C D : IntervalAlgebra) :
    {r | r ∈ C * D} = (scheme (Fin 6)).weakComp {r | r ∈ C} {r | r ∈ D} := by
  ext r
  rw [Set.mem_ofPred_eq, mem_mul, PartitionScheme.mem_weakComp]
  exact ⟨fun ⟨i, j, k, hD, hC, h⟩ ↦ ⟨k, j, i, hC, hD, h⟩,
    fun ⟨k, j, i, hC, hD, h⟩ ↦ ⟨i, j, k, hD, hC, h⟩⟩

section LinearOrder

variable {T : Type*} [LinearOrder T]

@[simp] theorem relation_mem_one {i j : NonemptyInterval T} :
    relation i j ∈ (1 : IntervalAlgebra) ↔ i = j := by
  change relation i j ∈ ofPred _ ↔ _
  rw [mem_ofPred]
  simp [relation, ofEndpoints, NonemptyInterval.ext_iff, Prod.ext_iff]

theorem toSetRel_comp_subset (C D : IntervalAlgebra) :
    (toSetRel C ○ toSetRel D : SetRel (NonemptyInterval T) _) ⊆ toSetRel (C * D) := by
  classical
  rintro ⟨k, i⟩ ⟨j, hkj, hji⟩
  let s : Finset T := {i.fst, i.snd, j.fst, j.snd, k.fst, k.snd}
  let e : s ↪o Fin 6 :=
    (s.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb Finset.card_le_six)
  let g (I : NonemptyInterval T) (h₁ : I.fst ∈ s) (h₂ : I.snd ∈ s) : NonemptyInterval (Fin 6) :=
    ⟨(e ⟨_, h₁⟩, e ⟨_, h₂⟩), e.monotone I.fst_le_snd⟩
  have hr {I J : NonemptyInterval T} (h₁ h₂ h₃ h₄) :
      relation (g I h₁ h₂) (g J h₃ h₄) = relation I J :=
    Relation.ext <| (ofEndpoints_map e.strictMono ..).trans
      (ofEndpoints_map (Subtype.strictMono_coe _) ..)
  refine mem_toSetRel.2 <| mem_mul.2 ⟨g i (by simp [s]) (by simp [s]),
    g j (by simp [s]) (by simp [s]), g k (by simp [s]) (by simp [s]), ?_, ?_, hr ..⟩
  · rw [hr]; exact mem_toSetRel.1 hji
  · rw [hr]; exact mem_toSetRel.1 hkj

theorem relation_mem_mul {i j k : NonemptyInterval T} (h₁ : relation i j ∈ D)
    (h₂ : relation j k ∈ C) : relation i k ∈ C * D :=
  mem_toSetRel.1 <| toSetRel_comp_subset C D ⟨j, mem_toSetRel.2 h₂, mem_toSetRel.2 h₁⟩

/-- On dense time without endpoints the relation of a product is the composite of the relations:
the middle interval of a configuration of endpoints can be placed between any two intervals that
stand as its outer ones do. -/
theorem toSetRel_mul [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] (C D : IntervalAlgebra) :
    (toSetRel (C * D) : SetRel (NonemptyInterval T) _) = toSetRel C ○ toSetRel D := by
  refine le_antisymm (fun ⟨k, i⟩ h ↦ ?_) (toSetRel_comp_subset C D)
  have : Nonempty T := ⟨i.fst⟩
  obtain ⟨I, J, K, hD, hC, hik⟩ := mem_mul.1 (mem_toSetRel.1 h)
  -- pair the endpoints of `I` and `K` with those of `i` and `k`, then extend to those of `J`
  obtain ⟨f, h₁, h₂, h₃, h₄⟩ := exists_partialIso_of_relation_eq hik
  obtain ⟨f₁, ⟨a, ha⟩, hf₁⟩ := (Order.PartialIso.definedAtLeft T J.fst).isCofinal f
  obtain ⟨f₂, ⟨b, hb⟩, hf₂⟩ := (Order.PartialIso.definedAtLeft T J.snd).isCofinal f₁
  have hab : a ≤ b := (le_iff_le_of_cmp_eq_cmp (f₂.prop _ (hf₂ ha) _ hb)).1 J.fst_le_snd
  refine ⟨⟨(a, b), hab⟩, mem_toSetRel.2 ?_, mem_toSetRel.2 ?_⟩
  · exact relation_eq_of_mem_partialIso f₂ (i := ⟨(a, b), hab⟩) (hf₂ ha) hb (hf₂ (hf₁ h₃))
      (hf₂ (hf₁ h₄)) ▸ hC
  · exact relation_eq_of_mem_partialIso f₂ (j := ⟨(a, b), hab⟩) (hf₂ (hf₁ h₁)) (hf₂ (hf₁ h₂))
      (hf₂ ha) hb ▸ hD

theorem relation_mem_mul_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    {i k : NonemptyInterval T} :
    relation i k ∈ C * D ↔ ∃ j, relation i j ∈ D ∧ relation j k ∈ C := by
  rw [← mem_toSetRel, toSetRel_mul]
  exact ⟨fun ⟨j, h₂, h₁⟩ ↦ ⟨j, h₁, h₂⟩, fun ⟨j, h₁, h₂⟩ ↦ ⟨j, h₂, h₁⟩⟩

/-- The image under one element of the image under another lies in the image under their
product, so a complex aspect relates its outer interval to the run time as the product says. -/
theorem image_toSetRel_subset_mul (s : Set (NonemptyInterval T)) :
    (toSetRel C).image ((toSetRel D).image s) ⊆ (toSetRel (D * C)).image s := by
  rw [← SetRel.image_comp]
  exact fun _ ⟨k, hk, hik⟩ ↦ ⟨k, hk, toSetRel_comp_subset D C hik⟩

theorem image_toSetRel_mul [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    (s : Set (NonemptyInterval T)) :
    (toSetRel C).image ((toSetRel D).image s) = (toSetRel (D * C)).image s := by
  rw [← SetRel.image_comp, toSetRel_mul]

end LinearOrder

private theorem toComparisons_eq_of_shapes (t : Relation) (h₁ : t.firstShape = .eq)
    (h₂ : t.secondShape = .eq) :
    t.toComparisons = ⟨t.fstFst, t.fstFst, t.fstFst, t.fstFst, .eq, .eq⟩ := by
  obtain ⟨i, j, rfl⟩ := exists_relation_eq t
  have hi : i.fst = i.snd := compare_eq_iff_eq.1 h₁
  have hj : j.fst = j.snd := compare_eq_iff_eq.1 h₂
  simp [ofEndpoints, ← hi, ← hj]

/-- The embedding of the point algebra preserves products. -/
theorem pure_mul (R S : PointAlgebra) : pure (R * S) = pure R * pure S := by
  symm
  ext t
  simp only [mem_mul, mem_pure]
  constructor
  · rintro ⟨i, j, k, ⟨h1, -, hS⟩, ⟨-, h2, hR⟩, rfl⟩
    exact ⟨h1, h2, PointAlgebra.compare_mem_mul hS hR⟩
  · rintro ⟨h1, h2, hc⟩
    obtain ⟨x, y, z, hS, hR, hxz⟩ := PointAlgebra.mem_mul.1 hc
    let e := Fin.castLEOrderEmb (show 3 ≤ 6 by omega)
    have he (a b : Fin 3) : compare (e a) (e b) = compare a b := by
      simpa only [cmp_eq_compare] using e.strictMono.cmp_map_eq a b
    have hself (a : Fin 6) : compare a a = .eq := compare_eq_iff_eq.2 rfl
    refine ⟨.pure (e x), .pure (e y), .pure (e z),
      ⟨hself _, hself _, show compare (e x) (e y) ∈ S from (he x y).symm ▸ hS⟩,
      ⟨hself _, hself _, show compare (e y) (e z) ∈ R from (he y z).symm ▸ hR⟩, Relation.ext ?_⟩
    rw [toComparisons_eq_of_shapes t h1 h2]
    simp [ofEndpoints, he, hxz]

/-! ### The laws of composition

The relations of the elements on the rationals are faithful and exact, so each law of composition
is the law of relations it names. -/

@[simp] theorem toSetRel_one {T : Type*} [LinearOrder T] :
    (toSetRel 1 : SetRel (NonemptyInterval T) _) = SetRel.id := by
  ext ⟨j, i⟩
  rw [mem_toSetRel, relation_mem_one]
  exact eq_comm

/-- Two elements are equal when they relate the same intervals of the rationals. -/
theorem eq_of_toSetRel_rat
    (h : (toSetRel C : SetRel (NonemptyInterval ℚ) _) = toSetRel D) : C = D :=
  (toSetRelEmbedding ((Fin.valOrderEmb 4).trans Nat.castOrderEmbedding)).injective h

/-- One element lies in another when its relation on the rationals lies in the other's. -/
theorem le_of_toSetRel_rat
    (h : (toSetRel C : SetRel (NonemptyInterval ℚ) _) ⊆ toSetRel D) : C ≤ D :=
  (toSetRelEmbedding ((Fin.valOrderEmb 4).trans Nat.castOrderEmbedding)).le_iff_le.1 h

instance : Add IntervalAlgebra := ⟨(· ⊔ ·)⟩

instance : Zero IntervalAlgebra := ⟨⊥⟩

theorem add_eq_sup (C D : IntervalAlgebra) : C + D = C ⊔ D := rfl

theorem zero_eq_bot : (0 : IntervalAlgebra) = ⊥ := rfl

instance : IdemSemiring IntervalAlgebra where
  __ := (inferInstance : SemilatticeSup IntervalAlgebra)
  __ := (inferInstance : OrderBot IntervalAlgebra)
  nsmul := nsmulRec
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  add_comm := sup_comm
  mul_assoc _ _ _ := by
    apply eq_of_toSetRel_rat
    simp only [toSetRel_mul, SetRel.comp_assoc]
  one_mul _ := by
    apply eq_of_toSetRel_rat
    rw [toSetRel_mul, toSetRel_one, SetRel.id_comp]
  mul_one _ := by
    apply eq_of_toSetRel_rat
    rw [toSetRel_mul, toSetRel_one, SetRel.comp_id]
  left_distrib _ _ _ := by
    apply eq_of_toSetRel_rat
    simp only [add_eq_sup, toSetRel_mul, toSetRel_sup, comp_union]
  right_distrib _ _ _ := by
    apply eq_of_toSetRel_rat
    simp only [add_eq_sup, toSetRel_mul, toSetRel_sup, union_comp]
  zero_mul _ := by
    apply eq_of_toSetRel_rat
    rw [zero_eq_bot, toSetRel_mul, toSetRel_bot, SetRel.empty_comp]
  mul_zero _ := by
    apply eq_of_toSetRel_rat
    rw [zero_eq_bot, toSetRel_mul, toSetRel_bot, SetRel.comp_empty]

theorem mul_inv_rev (C D : IntervalAlgebra) : (C * D)⁻¹ = D⁻¹ * C⁻¹ := by
  apply eq_of_toSetRel_rat
  simp only [toSetRel_inv, toSetRel_mul, SetRel.inv_comp]

/-- The embedding of the point algebra, as a map preserving sums and products. -/
def pureHom : PointAlgebra →ₙ+* IntervalAlgebra where
  toFun := pure
  map_zero' := by
    ext t
    simp [mem_pure, PointAlgebra.zero_eq_bot, zero_eq_bot, notMem_bot]
  map_add' R S := by
    ext t
    simp [mem_pure, PointAlgebra.add_eq_sup, add_eq_sup, and_or_left]
  map_mul' := pure_mul

@[simp] theorem coe_pureHom : ⇑pureHom = pure := rfl

/-- Precedence composed with itself is precedence, as on dense time. -/
theorem precedes_mul_precedes : precedes * precedes = precedes :=
  eq_of_toSetRel_rat (by rw [toSetRel_mul, toSetRel_precedes_comp_self])

/-- Any two intervals precede a third. -/
theorem precedes_inv_mul_precedes : precedes⁻¹ * precedes = ⊤ :=
  top_le_iff.1 <| le_of_toSetRel_rat fun ⟨k, i⟩ _ ↦ mem_toSetRel.2 <| relation_mem_mul_iff.2
    ⟨.pure (max i.snd k.snd + 1),
      relation_mem_precedes.2 ((le_max_left _ _).trans_lt (lt_add_one _)), by
        rw [mem_inv, inv_relation, relation_mem_precedes]
        exact (le_max_right _ _).trans_lt (lt_add_one _)⟩

/-- Any two intervals follow a third. -/
theorem precedes_mul_precedes_inv : precedes * precedes⁻¹ = ⊤ :=
  top_le_iff.1 <| le_of_toSetRel_rat fun ⟨k, i⟩ _ ↦ mem_toSetRel.2 <| relation_mem_mul_iff.2
    ⟨.pure (min i.fst k.fst - 1), by
        rw [mem_inv, inv_relation, relation_mem_precedes]
        exact (sub_one_lt _).trans_le (min_le_left _ _),
      relation_mem_precedes.2 ((sub_one_lt _).trans_le (min_le_right _ _))⟩

/-- The relation of a product is the composite of the relations for all elements exactly when
the order is dense and has no least or greatest point: density comes from precedence composed
with itself, and an interval before and after each point from the products of precedence with
its converse, which are `⊤`. -/
theorem toSetRel_mul_iff {T : Type*} [LinearOrder T] :
    (∀ C D : IntervalAlgebra,
        (toSetRel (C * D) : SetRel (NonemptyInterval T) _) = toSetRel C ○ toSetRel D) ↔
      DenselyOrdered T ∧ NoMinOrder T ∧ NoMaxOrder T := by
  refine ⟨fun h ↦ ⟨?_, ⟨fun t ↦ ?_⟩, ⟨fun t ↦ ?_⟩⟩, fun ⟨_, _, _⟩ ↦ toSetRel_mul⟩
  · exact toSetRel_precedes_subset_comp_self_iff.1 (precedes_mul_precedes ▸ h _ _).subset
  · obtain ⟨j, h₁, -⟩ := (h precedes precedes⁻¹).subset <| show (_, _) ∈ _ by
      rw [precedes_mul_precedes_inv, toSetRel_top]
      exact Set.mem_univ (NonemptyInterval.pure t, NonemptyInterval.pure t)
    exact ⟨j.fst, j.fst_le_snd.trans_lt (mem_toSetRel_precedes.1 h₁)⟩
  · obtain ⟨j, -, h₂⟩ := (h precedes⁻¹ precedes).subset <| show (_, _) ∈ _ by
      rw [precedes_inv_mul_precedes, toSetRel_top]
      exact Set.mem_univ (NonemptyInterval.pure t, NonemptyInterval.pure t)
    exact ⟨j.fst, mem_toSetRel_precedes.1 h₂⟩

theorem one_le_le : 1 ≤ le :=
  le_of_toSetRel_rat <| by
    rw [toSetRel_one]
    rintro ⟨_, _⟩ rfl
    exact mem_toSetRel_le.2 le_rfl

theorem one_le_inv_le : 1 ≤ le⁻¹ :=
  le_of_toSetRel_rat <| by
    rw [toSetRel_one, toSetRel_inv]
    rintro ⟨_, _⟩ rfl
    exact mem_toSetRel_le.2 le_rfl

/-- An interval that contains a second overlaps it. -/
theorem le_inv_le_overlaps : le⁻¹ ≤ overlaps :=
  le_of_toSetRel_rat <| by
    rw [toSetRel_inv]
    rintro ⟨_, _⟩ h
    exact mem_toSetRel_overlaps.2 (NonemptyInterval.overlaps_symm
      (NonemptyInterval.overlaps_of_le (mem_toSetRel_le.1 h)))

/-- Any two intervals lie within a third. -/
theorem le_inv_mul_le : le⁻¹ * le = ⊤ :=
  top_le_iff.1 <| le_of_toSetRel_rat <| by
    rw [toSetRel_mul, toSetRel_inv]
    rintro ⟨k, i⟩ -
    exact ⟨k ⊔ i, mem_toSetRel_le.2 le_sup_left, mem_toSetRel_le.2 le_sup_right⟩

/-- Containment is transitive. -/
theorem le_mul_le : le * le = le := by
  refine le_antisymm (le_of_toSetRel_rat ?_) (le_mul_of_one_le_right' one_le_le)
  rw [toSetRel_mul]
  rintro ⟨_, _⟩ ⟨_, hkj, hji⟩
  exact mem_toSetRel_le.2 ((mem_toSetRel_le.1 hji).trans (mem_toSetRel_le.1 hkj))

/-- What lies within an interval that precedes a second precedes the second. -/
theorem precedes_mul_le : precedes * le = precedes := by
  refine le_antisymm (le_of_toSetRel_rat ?_) (le_mul_of_one_le_right' one_le_le)
  rw [toSetRel_mul]
  rintro ⟨_, _⟩ ⟨_, hkj, hji⟩
  exact mem_toSetRel_precedes.2 <| NonemptyInterval.precedes_of_le_of_precedes
    (mem_toSetRel_le.1 hji) (mem_toSetRel_precedes.1 hkj)

/-- An interval that precedes a second precedes what lies within the second. -/
theorem le_inv_mul_precedes : le⁻¹ * precedes = precedes := by
  refine le_antisymm (le_of_toSetRel_rat ?_) (le_mul_of_one_le_left' one_le_inv_le)
  rw [toSetRel_mul, toSetRel_inv]
  rintro ⟨_, _⟩ ⟨_, hkj, hji⟩
  exact mem_toSetRel_precedes.2 <| (mem_toSetRel_precedes.1 hji).trans_le
    (NonemptyInterval.le_def.1 (mem_toSetRel_le.1 hkj)).1

/-- What lies within a nonfinal subinterval of a second is a nonfinal subinterval of it. -/
theorem nonfinalSubinterval_mul_le : nonfinalSubinterval * le = nonfinalSubinterval := by
  refine le_antisymm (le_of_toSetRel_rat ?_) (le_mul_of_one_le_right' one_le_le)
  rw [toSetRel_mul]
  rintro ⟨_, _⟩ ⟨_, hkj, hji⟩
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.1 (mem_toSetRel_le.1 hji)
  obtain ⟨h₃, h₄⟩ := relation_mem_nonfinalSubinterval.1 (mem_toSetRel.1 hkj)
  exact mem_toSetRel.2 (relation_mem_nonfinalSubinterval.2 ⟨h₃.trans h₁, h₂.trans_lt h₄⟩)


/-! ### Paths

A path realizes a list of elements from an interval: its first interval stands to the given one
as the first element says, and each later one to the one before it as the next element says. -/

section LinearOrder

variable {T : Type*} [LinearOrder T]

/-- The intervals `tos` stand along the elements `cs` from `b`: the first stands to `b` as the
first element says, and each later one to the one before it as the next element says. -/
def HoldsAlong : List (IntervalAlgebra) → NonemptyInterval T → List (NonemptyInterval T) → Prop
  | [], _, [] => True
  | C :: cs, y, x :: xs => (y, x) ∈ toSetRel C ∧ HoldsAlong cs x xs
  | _, _, _ => False

instance instDecidableHoldsAlong :
    ∀ (cs : List (IntervalAlgebra)) (b : NonemptyInterval T) tos,
      Decidable (HoldsAlong cs b tos)
  | [], _, [] => isTrue trivial
  | [], _, _ :: _ => isFalse id
  | _ :: _, _, [] => isFalse id
  | C :: cs, y, x :: xs =>
    have := instDecidableHoldsAlong cs x xs
    inferInstanceAs (Decidable ((y, x) ∈ toSetRel C ∧ HoldsAlong cs x xs))


theorem HoldsAlong.mem_toSetRel_prod :
    ∀ {cs : List (IntervalAlgebra)} {b : NonemptyInterval T} {tos : List (NonemptyInterval T)},
      HoldsAlong cs b tos →
        (b, (b :: tos).getLast (List.cons_ne_nil _ _)) ∈ toSetRel cs.prod
  | [], b, [], _ => by simp
  | C :: cs, b, x :: xs, ⟨hx, h⟩ => by
    rw [List.prod_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    exact toSetRel_comp_subset _ _ (SetRel.mem_comp.2 ⟨x, hx, h.mem_toSetRel_prod⟩)

/-- On dense time without endpoints, two times stand in a chain's composite exactly when the chain
can be realized from the first to the second. -/
theorem mem_toSetRel_prod_iff [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T] :
    ∀ {cs : List (IntervalAlgebra)} {b x : NonemptyInterval T},
      (b, x) ∈ toSetRel cs.prod ↔
        ∃ tos, HoldsAlong cs b tos ∧ (b :: tos).getLast (List.cons_ne_nil _ _) = x
  | [], b, x => by
    rw [List.prod_nil, mem_toSetRel, relation_mem_one]
    refine ⟨fun h ↦ ⟨[], trivial, h.symm⟩, ?_⟩
    rintro ⟨_ | _, h, rfl⟩
    · rfl
    · exact absurd h id
  | C :: cs, b, x => by
    refine ⟨fun h ↦ ?_, fun ⟨tos, h, hx⟩ ↦ hx ▸ h.mem_toSetRel_prod⟩
    rw [List.prod_cons, toSetRel_mul] at h
    obtain ⟨j, hbj, hjx⟩ := h
    obtain ⟨tos, htos, rfl⟩ := mem_toSetRel_prod_iff.1 hjx
    exact ⟨j :: tos, ⟨hbj, htos⟩, by simp⟩

end LinearOrder

end IntervalAlgebra
