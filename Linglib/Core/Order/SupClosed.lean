module

public import Mathlib.Order.SupClosed
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure

/-!
# The sup-closure of an indexed family

[UPSTREAM] candidate for `Mathlib/Order/SupClosed.lean`.

The sup-closure of the image of a set of indices is the set of sups of the family over the
nonempty finite sets of those indices, and dually for the inf-closure. For a family of sets
these are the unions and the intersections of its members over nonempty finite sets of indices.
Closing a set under sups does not change its infimum, its upper closure or its minimal elements,
nor closing it under infs its supremum, its lower closure or its maximal elements. A
finite lower set has a greatest element exactly when it is nonempty and sup-closed, so the values
in an upper set of an order-reversing embedding of a finite semilattice have a least element
exactly when the points sent there are sup-closed.

## Main results

* `supClosure_induction`: induction on the sup-closure of a set.
* `mem_supClosure_image`, `mem_infClosure_image`: membership in the closure of an image.
* `Set.mem_supClosure_image`, `Set.mem_infClosure_image`: the same for a family of sets.
* `sInf_supClosure`, `sSup_infClosure`: the closures keep the infimum and the supremum.
* `upperClosure_supClosure`, `lowerClosure_infClosure`: the closures keep the upper and the lower
  closure.
* `minimal_mem_supClosure_iff`, `maximal_mem_infClosure_iff`: the closures keep the minimal and
  the maximal elements.
* `infClosure_union`: the inf-closure of a union.
* `IsLowerSet.exists_isGreatest_iff`: a finite lower set has a greatest element iff it is
  nonempty and sup-closed.
* `exists_isLeast_range_inter_iff`: the same for the least value of an order-reversing embedding.
-/

public section

variable {ι α : Type*}

section SemilatticeSup

variable [SemilatticeSup α] {f : ι → α} {s : Set ι} {a : α}

/-- An induction principle for the sup-closure: a property that holds of the members of a set and
is preserved by joins holds throughout its sup-closure. -/
@[elab_as_elim]
theorem supClosure_induction {s : Set α} {p : (a : α) → a ∈ supClosure s → Prop}
    (mem : ∀ a (ha : a ∈ s), p a (subset_supClosure ha))
    (sup : ∀ a b (ha : a ∈ supClosure s) (hb : b ∈ supClosure s), p a ha → p b hb →
      p (a ⊔ b) (supClosed_supClosure ha hb))
    {a : α} (ha : a ∈ supClosure s) : p a ha :=
  (supClosure_min (t := {a | ∃ h : a ∈ supClosure s, p a h}) (fun a ha ↦ ⟨_, mem a ha⟩)
    (fun a ⟨ha, hpa⟩ b ⟨hb, hpb⟩ ↦ ⟨_, sup a b ha hb hpa hpb⟩) ha).2

@[to_dual]
theorem mem_supClosure_image :
    a ∈ supClosure (f '' s) ↔ ∃ (t : Finset ι) (ht : t.Nonempty), ↑t ⊆ s ∧ t.sup' ht f = a := by
  classical
  constructor
  · rintro ⟨T, hT, hTs, rfl⟩
    obtain ⟨t, hts, rfl⟩ := Finset.subset_set_image_iff.1 hTs
    exact ⟨t, Finset.image_nonempty.1 hT, hts, by simp [Finset.sup'_image]⟩
  · rintro ⟨t, ht, hts, rfl⟩
    exact finsetSup'_mem_supClosure ht fun i hi ↦ Set.mem_image_of_mem f (hts hi)

/-- A member of the sup-closure of a set is a join of members of the set that lie below it. -/
theorem mem_supClosure_inter_Iic {s : Set α} :
    a ∈ supClosure (s ∩ Set.Iic a) ↔ a ∈ supClosure s := by
  refine ⟨fun h ↦ supClosure_mono Set.inter_subset_left h, ?_⟩
  rintro ⟨t, ht, hts, rfl⟩
  exact finsetSup'_mem_supClosure (f := id) ht fun i hi ↦ ⟨hts hi, Finset.le_sup' id hi⟩

end SemilatticeSup

@[to_dual]
theorem sInf_supClosure [CompleteLattice α] (s : Set α) : sInf (supClosure s) = sInf s :=
  le_antisymm (sInf_le_sInf subset_supClosure) <| le_sInf fun _ hb ↦
    supClosure_min (t := {b | sInf s ≤ b}) (fun _ ↦ sInf_le)
      (fun _ ha _ _ ↦ le_sup_of_le_left ha) hb

/-! ### Upper closures and minimal elements -/

section UpperClosure

variable [SemilatticeSup α] {s : Set α} {a : α}

@[to_dual]
theorem supClosure_subset_upperClosure (s : Set α) : supClosure s ⊆ upperClosure s :=
  supClosure_min subset_upperClosure (upperClosure s).upper.supClosed

@[to_dual (attr := simp)]
theorem upperClosure_supClosure (s : Set α) : upperClosure (supClosure s) = upperClosure s := by
  refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨b, hb, hbx⟩ := mem_upperClosure.1 hx
    obtain ⟨c, hc, hcb⟩ := mem_upperClosure.1 (supClosure_subset_upperClosure s hb)
    exact mem_upperClosure.2 ⟨c, hc, hcb.trans hbx⟩
  · obtain ⟨b, hb, hbx⟩ := mem_upperClosure.1 hx
    exact mem_upperClosure.2 ⟨b, subset_supClosure hb, hbx⟩

@[to_dual (attr := simp)]
theorem minimal_mem_supClosure_iff : Minimal (· ∈ supClosure s) a ↔ Minimal (· ∈ s) a :=
  minimal_iff_minimal_of_imp_of_forall (fun _ h ↦ subset_supClosure h) fun _ h ↦
    let ⟨b, hb, hba⟩ := supClosure_subset_upperClosure s h; ⟨b, hba, hb⟩

end UpperClosure

/-! ### Greatest elements of lower sets -/

section Greatest

/-- A lower set avoiding every element of `t` lies below `a` when each element not below `a` lies
above some element of `t`. -/
theorem IsLowerSet.isGreatest_of_forall_not_le [Preorder α] {s : Set α} (hs : IsLowerSet s)
    {a : α} (ha : a ∈ s) {t : Finset α} (ht : ∀ b, ¬ b ≤ a → ∃ c ∈ t, c ≤ b)
    (hst : ∀ c ∈ t, c ∉ s) : IsGreatest s a :=
  ⟨ha, fun b hb ↦ by_contra fun hn ↦ let ⟨c, hc, hcb⟩ := ht b hn; hst c hc (hs hcb hb)⟩

variable [SemilatticeSup α] {s : Set α}

/-- A finite nonempty sup-closed set has a greatest element, the sup of its members. -/
theorem SupClosed.exists_isGreatest (hs : SupClosed s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsGreatest s a :=
  ⟨hfin.toFinset.sup' (hfin.toFinset_nonempty.2 hne) id,
    hs.finsetSup'_mem _ fun _ h ↦ hfin.mem_toFinset.1 h,
    fun _ h ↦ Finset.le_sup' id (hfin.mem_toFinset.2 h)⟩

/-- The greatest element of the sup-closure of a set is the least upper bound of the set, where
the sup-closure contains it. -/
theorem isGreatest_supClosure_iff {a : α} :
    IsGreatest (supClosure s) a ↔ IsLUB s a ∧ a ∈ supClosure s :=
  ⟨fun h ↦ ⟨isLUB_supClosure.1 h.isLUB, h.1⟩, fun h ↦ ⟨h.2, (isLUB_supClosure.2 h.1).1⟩⟩

/-- A finite lower set has a greatest element exactly when it is nonempty and sup-closed. -/
theorem IsLowerSet.exists_isGreatest_iff (hs : IsLowerSet s) (hfin : s.Finite) :
    (∃ a, IsGreatest s a) ↔ s.Nonempty ∧ SupClosed s :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, ha.1⟩, fun _ hx _ hy ↦ hs (sup_le (ha.2 hx) (ha.2 hy)) ha.1⟩,
    fun ⟨hne, hsc⟩ ↦ hsc.exists_isGreatest hfin hne⟩

variable {β : Type*} [Preorder β] {f : α → β} {U : Set β} {a : α}

/-- The value of an antitone map at the greatest point it sends into `U` is least among its
values in `U`. -/
theorem IsGreatest.isLeast_range_inter (h : IsGreatest (f ⁻¹' U) a) (hf : Antitone f) :
    IsLeast (Set.range f ∩ U) (f a) := by
  simpa only [Set.image_preimage_eq_range_inter] using hf.map_isGreatest h

/-- The value of a monotone map at the least point it sends into `U` is least among its values
in `U`. -/
theorem IsLeast.isLeast_range_inter (h : IsLeast (f ⁻¹' U) a) (hf : Monotone f) :
    IsLeast (Set.range f ∩ U) (f a) := by
  simpa only [Set.image_preimage_eq_range_inter] using hf.map_isLeast h

/-- For an order-reversing embedding `f`, the value at `a` is least among the values of `f` in
`U` exactly when `a` is greatest among the points that `f` sends into `U`. -/
theorem isLeast_range_inter_iff (hf : ∀ a b, f a ≤ f b ↔ b ≤ a) :
    IsLeast (Set.range f ∩ U) (f a) ↔ IsGreatest (f ⁻¹' U) a :=
  ⟨fun h ↦ ⟨h.1.2, fun b hb ↦ (hf a b).1 (h.2 ⟨⟨b, rfl⟩, hb⟩)⟩,
    fun h ↦ h.isLeast_range_inter fun _ _ hba ↦ (hf _ _).2 hba⟩

/-- For an order-reversing embedding `f` of a finite semilattice and an upper set `U`, the values
of `f` in `U` have a least element exactly when the points that `f` sends into `U` are nonempty
and sup-closed. -/
theorem exists_isLeast_range_inter_iff [Finite α] (hf : ∀ a b, f a ≤ f b ↔ b ≤ a)
    (hU : IsUpperSet U) :
    (∃ b, IsLeast (Set.range f ∩ U) b) ↔ (f ⁻¹' U).Nonempty ∧ SupClosed (f ⁻¹' U) := by
  have hl : IsLowerSet (f ⁻¹' U) := fun a b hba ha ↦ hU ((hf a b).2 hba) ha
  rw [← hl.exists_isGreatest_iff (Set.toFinite _)]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨f a, (isLeast_range_inter_iff hf).2 ha⟩⟩
  obtain ⟨⟨a, rfl⟩, -⟩ := h.1
  exact ⟨a, (isLeast_range_inter_iff hf).1 h⟩

end Greatest

section Lattice

variable [Lattice α]

/-- The inf-closure of a union consists of the two inf-closures and the meets across them. -/
theorem infClosure_union (s t : Set α) :
    infClosure (s ∪ t) =
      infClosure s ∪ infClosure t ∪ Set.image2 (· ⊓ ·) (infClosure s) (infClosure t) := by
  refine (infClosure_min ?_ ?_).antisymm (Set.union_subset (Set.union_subset
    (infClosure_mono Set.subset_union_left) (infClosure_mono Set.subset_union_right)) ?_)
  · exact Set.union_subset (fun a ha ↦ .inl (.inl (subset_infClosure ha)))
      fun a ha ↦ .inl (.inr (subset_infClosure ha))
  · have hs := infClosed_infClosure (s := s)
    have ht := infClosed_infClosure (s := t)
    rintro _ ((ha | hb) | ⟨a, ha, b, hb, rfl⟩) _ ((ha' | hb') | ⟨a', ha', b', hb', rfl⟩)
    · exact .inl (.inl (hs ha ha'))
    · exact .inr ⟨_, ha, _, hb', rfl⟩
    · exact .inr ⟨_, hs ha ha', _, hb', inf_assoc ..⟩
    · exact .inr ⟨_, ha', _, hb, inf_comm ..⟩
    · exact .inl (.inr (ht hb hb'))
    · exact .inr ⟨_, ha', _, ht hb hb', inf_left_comm ..⟩
    · exact .inr ⟨_, hs ha ha', _, hb, inf_right_comm ..⟩
    · exact .inr ⟨_, ha, _, ht hb hb', (inf_assoc ..).symm⟩
    · exact .inr ⟨_, hs ha ha', _, ht hb hb', inf_inf_inf_comm ..⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact infClosed_infClosure (infClosure_mono Set.subset_union_left ha)
      (infClosure_mono Set.subset_union_right hb)

end Lattice

namespace Set

variable {W : Type*} {f : ι → Set W} {s : Set ι} {q : Set W}

theorem mem_supClosure_image :
    q ∈ supClosure (f '' s) ↔ ∃ t : Finset ι, t.Nonempty ∧ ↑t ⊆ s ∧ ⋃ i ∈ t, f i = q := by
  simp only [_root_.mem_supClosure_image, Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩⟩

theorem mem_infClosure_image :
    q ∈ infClosure (f '' s) ↔ ∃ t : Finset ι, t.Nonempty ∧ ↑t ⊆ s ∧ ⋂ i ∈ t, f i = q := by
  simp only [_root_.mem_infClosure_image, Finset.inf'_eq_inf, Finset.inf_set_eq_iInter]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h⟩⟩

theorem mem_supClosure_range :
    q ∈ supClosure (Set.range f) ↔ ∃ t : Finset ι, t.Nonempty ∧ ⋃ i ∈ t, f i = q := by
  simp [← Set.image_univ, Set.mem_supClosure_image]

theorem mem_infClosure_range :
    q ∈ infClosure (Set.range f) ↔ ∃ t : Finset ι, t.Nonempty ∧ ⋂ i ∈ t, f i = q := by
  simp [← Set.image_univ, Set.mem_infClosure_image]

theorem supClosure_range_eq_image :
    supClosure (Set.range f) = (fun t : Finset ι ↦ ⋃ i ∈ t, f i) '' {t | t.Nonempty} := by
  ext q
  simp only [Set.mem_supClosure_range, Set.mem_image, Set.mem_ofPred_eq]

theorem infClosure_range_eq_image :
    infClosure (Set.range f) = (fun t : Finset ι ↦ ⋂ i ∈ t, f i) '' {t | t.Nonempty} := by
  ext q
  simp only [Set.mem_infClosure_range, Set.mem_image, Set.mem_ofPred_eq]

theorem sInter_supClosure (S : Set (Set W)) : ⋂₀ supClosure S = ⋂₀ S :=
  _root_.sInf_supClosure S

end Set
