module

public import Linglib.Logic.Inquisitive.MinimalCovering
public import Studies.Simons2005

/-!
# Booth (2022): Independent alternatives: Ross's puzzle and free choice

[booth-2022a] gives a semantics on which a necessity modal `□φ` is true at `w` when the
alternatives of `φ` minimally cover the relevant worlds `R w`, and a possibility modal `◇φ` when
they minimally cover a nonempty part of them. Over a disjunction of atoms `p ∨ q` neither of which
entails the other, the alternatives are the two truth sets. So `□(p ∨ q)` says that every relevant
world is a `p`-world or a `q`-world, that some relevant world is a `p`-world and no `q`-world, and
that some is a `q`-world and no `p`-world. The last two are what `◇(p ∨ q)` says.

Both modals over the disjunction therefore entail `◇(p ∧ ¬q)` and `◇(q ∧ ¬p)`, the Independence
inferences, and the conditionals `¬p → □q` and `¬p → ◇q`. A possibility modal over the disjunction
entails the possibility of each disjunct, free choice. Where `□p` is true, `□(p ∨ q)` is not,
which is Ross's puzzle, also when `◇q` is true as well. Negated, the modals distribute over the
disjunction as the orthodox ones do.

The necessity modal is compared with that of [simons-2005], on which the disjuncts need only
super cover the relevant worlds. The modal here is that one together with the two Independence
inferences. Where `□q` and `◇p` are true, the premises of the extended form of Ross's puzzle, the
super cover modal over the disjunction is true and the modal here is not.

## Implementation notes

The results are stated at a world of an arbitrary model, for two atoms whose truth sets are
incomparable: the admissible models are those in which this holds of every two atoms, and the
results use it only of the two atoms of the disjunction.

## TODO

* Judgments for the sentences of Ross's puzzle and free choice as `Data/Examples` rows.

## References

* [booth-2022a]
* [simons-2005]
-/

@[expose] public section

namespace Booth2022a

open Set Inquisitive.MinimalCovering Inquisitive.MinimalCovering.Formula Inquisitive.Proposition

variable {At W : Type*} {V : At → Set W} {R : W → Set W} {p q : At} {w : W}

/-! ### Truth conditions -/

theorem mem_truth_box_atom_iff :
    w ∈ truth (eval V R (□(.atom p))) ↔ (R w).Nonempty ∧ R w ⊆ V p := by
  simp [eval, isMinCover_singleton_iff]

theorem mem_truth_diamond_atom_iff :
    w ∈ truth (eval V R (◇(.atom p))) ↔ (R w ∩ V p).Nonempty := by
  simp [eval, truth_possibility_of_alt_eq_singleton R _ (alt_atom_pro _)]

theorem mem_truth_diamond_conj_neg_iff :
    w ∈ truth (eval V R (◇(.atom p ⋏ ∼(.atom q)))) ↔ (R w ∩ (V p \ V q)).Nonempty := by
  simp [eval, truth_possibility_of_alt_eq_singleton R _ (alt_inf_compl_atom _ _), Set.sdiff_eq]

variable (h : IncompRel (· ⊆ ·) (V p) (V q))
include h

/-- A necessity modal over a disjunction of independent atoms is true where every relevant world
verifies a disjunct and each disjunct has a relevant world to itself. -/
theorem mem_truth_box_disj_iff :
    w ∈ truth (eval V R (□(.atom p ⋎ .atom q))) ↔
      R w ⊆ V p ∪ V q ∧ (R w ∩ (V p \ V q)).Nonempty ∧ (R w ∩ (V q \ V p)).Nonempty := by
  simp [eval, alt_ofSet_sup_ofSet h.1 h.2, isMinCover_pair_iff_inter_sdiff h.ne]

theorem mem_truth_diamond_disj_iff :
    w ∈ truth (eval V R (◇(.atom p ⋎ .atom q))) ↔
      (R w ∩ (V p \ V q)).Nonempty ∧ (R w ∩ (V q \ V p)).Nonempty := by
  simp [eval, alt_ofSet_sup_ofSet h.1 h.2, exists_isMinCover_pair_iff h.ne]

/-! ### Independence, free choice and Ross's puzzle -/

-- Fact 1
theorem box_disj_entails_diamond_conj_neg :
    □(.atom p ⋎ .atom q) ⊨[V, R] ◇(.atom p ⋏ ∼(.atom q)) :=
  fun _ hw ↦ mem_truth_diamond_conj_neg_iff.2 ((mem_truth_box_disj_iff h).1 hw).2.1

-- Fact 1
theorem diamond_disj_entails_diamond_conj_neg :
    ◇(.atom p ⋎ .atom q) ⊨[V, R] ◇(.atom p ⋏ ∼(.atom q)) :=
  fun _ hw ↦ mem_truth_diamond_conj_neg_iff.2 ((mem_truth_diamond_disj_iff h).1 hw).1

-- Fact 1
theorem box_disj_entails_diamond_conj_neg' :
    □(.atom p ⋎ .atom q) ⊨[V, R] ◇(.atom q ⋏ ∼(.atom p)) :=
  fun _ hw ↦ mem_truth_diamond_conj_neg_iff.2 ((mem_truth_box_disj_iff h).1 hw).2.2

-- Fact 1
theorem diamond_disj_entails_diamond_conj_neg' :
    ◇(.atom p ⋎ .atom q) ⊨[V, R] ◇(.atom q ⋏ ∼(.atom p)) :=
  fun _ hw ↦ mem_truth_diamond_conj_neg_iff.2 ((mem_truth_diamond_disj_iff h).1 hw).2

-- Fact 2
theorem box_disj_entails_cond_box :
    □(.atom p ⋎ .atom q) ⊨[V, R] ∼(.atom p) ⇒ □(.atom q) := by
  intro w hw
  obtain ⟨hcov, -, v, hvR, hvq, hvp⟩ := (mem_truth_box_disj_iff h).1 hw
  refine mem_truth_box_atom_iff.2 ⟨⟨v, hvR, by simpa [eval] using hvp⟩, fun u hu ↦ ?_⟩
  exact (hcov hu.1).resolve_left (by simpa [eval] using hu.2)

-- Fact 2
theorem diamond_disj_entails_cond_diamond :
    ◇(.atom p ⋎ .atom q) ⊨[V, R] ∼(.atom p) ⇒ ◇(.atom q) := by
  intro w hw
  obtain ⟨-, v, hvR, hvq, hvp⟩ := (mem_truth_diamond_disj_iff h).1 hw
  exact mem_truth_diamond_atom_iff.2 ⟨v, ⟨hvR, by simpa [eval] using hvp⟩, hvq⟩

/-- Free choice, Fact 4: a possibility modal over a disjunction of independent atoms entails the
possibility of the first disjunct. -/
theorem diamond_disj_entails_diamond :
    ◇(.atom p ⋎ .atom q) ⊨[V, R] ◇(.atom p) :=
  fun _ hw ↦ mem_truth_diamond_atom_iff.2
    (((mem_truth_diamond_disj_iff h).1 hw).1.mono (Set.inter_subset_inter_right _ Set.sdiff_subset))

/-- Ross's puzzle, Fact 3: where `□p` is true, `□(p ∨ q)` is not. -/
theorem notMem_truth_box_disj (hp : w ∈ truth (eval V R (□(.atom p)))) :
    w ∉ truth (eval V R (□(.atom p ⋎ .atom q))) := fun hw ↦
  let ⟨_, hvR, _, hvp⟩ := ((mem_truth_box_disj_iff h).1 hw).2.2
  hvp ((mem_truth_box_atom_iff.1 hp).2 hvR)

omit h in
-- Fact 3: the premise is true in an admissible model
theorem exists_mem_truth_box_atom :
    ∃ (V : Bool → Set Bool) (R : Bool → Set Bool), IncompRel (· ⊆ ·) (V true) (V false) ∧
      true ∈ truth (eval V R (□(.atom true))) :=
  ⟨fun b ↦ {b}, fun _ ↦ {true}, ⟨by simp, by simp⟩, mem_truth_box_atom_iff.2 (by simp)⟩

/-! ### Negated modals -/

omit h in
-- Fact 5
theorem eval_diamond (φ : Formula At) : eval V R (◇φ) = eval V R (∼(□(∼φ))) := rfl

omit h in
-- Fact 5
theorem eval_box (φ : Formula At) : eval V R (□φ) = eval V R (∼(◇(∼φ))) := rfl

omit h in
-- Fact 6
theorem neg_diamond_disj_entails_neg_diamond :
    ∼(◇(.atom p ⋎ .atom q)) ⊨[V, R] ∼(◇(.atom p)) := by
  intro w hw
  simp only [eval, truth_compl, falsity_possibility, alt_sup_atom_con, alt_atom_con,
    Set.mem_ofPred_eq, isMinCover_singleton_iff] at hw ⊢
  exact ⟨hw.1, hw.2.trans Set.inter_subset_left⟩

omit h in
-- Fact 7
theorem neg_box_disj_entails_neg_box :
    ∼(□(.atom p ⋎ .atom q)) ⊨[V, R] ∼(□(.atom p)) := by
  intro w hw
  simp only [eval, truth_compl, falsity_necessity_of_alt_eq_singleton R _ (alt_sup_atom_con _ _),
    falsity_necessity_of_alt_eq_singleton R _ (alt_atom_con _), Set.mem_ofPred_eq] at hw ⊢
  exact hw.mono (Set.inter_subset_inter_right _ Set.inter_subset_left)

/-! ### Super covers -/

-- p. 1254
omit h in
theorem isSuperCover_of_isMinCover {C : Set (Set W)} {S : Set W} (h : IsMinCover C S)
    (hS : S.Nonempty) : Simons2005.IsSuperCover C S := by
  obtain ⟨v, hv⟩ := hS
  obtain ⟨c, hc, -⟩ := h.subset_sUnion hv
  exact ⟨⟨c, hc⟩, fun c hc ↦
    let ⟨v, hvS, hvc, _⟩ := (isMinCover_iff_inter_sdiff.1 h).2 c hc
    ⟨v, hvc, hvS⟩, h.subset_sUnion⟩

/-- The necessity modal over a disjunction of independent atoms is the super cover modal of
[simons-2005] together with the two Independence inferences. -/
theorem mem_truth_box_disj_iff_mem_must :
    w ∈ truth (eval V R (□(.atom p ⋎ .atom q))) ↔
      w ∈ Simons2005.must R {V p, V q} ∧ w ∈ truth (eval V R (◇(.atom p ⋏ ∼(.atom q)))) ∧
        w ∈ truth (eval V R (◇(.atom q ⋏ ∼(.atom p)))) := by
  rw [mem_truth_box_disj_iff h, mem_truth_diamond_conj_neg_iff, mem_truth_diamond_conj_neg_iff,
    Simons2005.must, Set.mem_ofPred_eq, Simons2005.isSuperCover_pair_iff]
  exact ⟨fun ⟨hc, hp, hq⟩ ↦ ⟨⟨hp.imp fun _ hv ↦ ⟨hv.2.1, hv.1⟩, hq.imp fun _ hv ↦ ⟨hv.2.1, hv.1⟩,
    hc⟩, hp, hq⟩, fun ⟨hc, hp, hq⟩ ↦ ⟨hc.2.2, hp, hq⟩⟩

/-- On the premises of the extended form of Ross's puzzle, `□q` and `◇p`, the super cover modal
over the disjunction is true and the minimal cover modal is not. -/
theorem mem_must_and_notMem_truth_box_disj (hq : w ∈ truth (eval V R (□(.atom q))))
    (hp : w ∈ truth (eval V R (◇(.atom p)))) :
    w ∈ Simons2005.must R {V p, V q} ∧ w ∉ truth (eval V R (□(.atom p ⋎ .atom q))) := by
  have hp' := mem_truth_diamond_atom_iff.1 hp
  rw [Set.inter_comm] at hp'
  refine ⟨(Simons2005.mem_must_and_not_isMinCover h.ne hp' (mem_truth_box_atom_iff.1 hq).2).1,
    fun hw ↦ ?_⟩
  obtain ⟨_, hvR, _, hvq⟩ := ((mem_truth_box_disj_iff h).1 hw).2.1
  exact hvq ((mem_truth_box_atom_iff.1 hq).2 hvR)

end Booth2022a
