module

public import Linglib.Semantics.Questions.Partition.Basic
public import Mathlib.Order.Closure

/-!
# Information and the answers to a partition question

Let `Q` be a partition question and let `J` be a set of worlds, the information that someone has.

A cell of `Q` is compatible with `J` when some world of `J` lies in it, so that `J` does not rule
that answer out. We write `Q.compatible J` for the set of compatible cells.

Information `J` is closer to an answer than weaker information `K` when `J` rules out a cell that
`K` leaves open. This is `Q.CloserToAnswer J K`, and it is how [groenendijk-stokhof-1984] define a
partial answer. A proposition that `Q` determines, a union of cells, brings any information that
does not entail it closer to an answer.

We also define the saturation `Q.saturation s` of a set of worlds, the union of the cells that it
meets. Saturation is a closure operator, and the sets it fixes are those that `Q` determines.

## References

* [groenendijk-stokhof-1984]
-/

@[expose] public section

namespace Setoid

variable {W : Type*} {Q : Setoid W} {p q : Set W} {w v : W}

/-! ### Saturation -/

/-- The saturation of a set of worlds is the union of the cells it meets. -/
def saturation (Q : Setoid W) (s : Set W) : Set W := {v | ∃ w ∈ s, Q w v}

@[simp] theorem mem_saturation {s : Set W} : v ∈ Q.saturation s ↔ ∃ w ∈ s, Q w v := Iff.rfl

instance [Fintype W] [DecidableRel Q] {s : Set W} [DecidablePred (· ∈ s)] :
    DecidablePred (· ∈ Q.saturation s) :=
  fun v ↦ inferInstanceAs (Decidable (∃ w, w ∈ s ∧ Q w v))

theorem subset_saturation (Q : Setoid W) (s : Set W) : s ⊆ Q.saturation s :=
  fun w hw ↦ ⟨w, hw, Q.refl' w⟩

@[simp] theorem saturation_bot (s : Set W) : (⊥ : Setoid W).saturation s = s := by
  ext w
  simp [saturation]

theorem determines_saturation (Q : Setoid W) (s : Set W) : Q.Determines (Q.saturation s) :=
  determines_iff.2 fun _ _ h ↦ ⟨fun ⟨w, hw, hwu⟩ ↦ ⟨w, hw, Q.trans' hwu h⟩,
    fun ⟨w, hw, hwv⟩ ↦ ⟨w, hw, Q.trans' hwv (Q.symm' h)⟩⟩

theorem Determines.saturation_subset {s : Set W} (hp : Q.Determines p) (h : s ⊆ p) :
    Q.saturation s ⊆ p :=
  fun _ ⟨_, hw, hwv⟩ ↦ (hp.iff hwv).1 (h hw)

/-- A coarser question saturates a set to a larger one. -/
theorem saturation_mono_left {Q' : Setoid W} (h : Q' ≤ Q) (s : Set W) :
    Q'.saturation s ⊆ Q.saturation s :=
  fun _ ⟨w, hw, hwv⟩ ↦ ⟨w, hw, h hwv⟩

/-- Saturation as a closure operator on sets of worlds, whose closed sets are those the question
determines. -/
def saturationClosure (Q : Setoid W) : ClosureOperator (Set W) :=
  .ofPred Q.saturation Q.Determines Q.subset_saturation Q.determines_saturation
    fun _ _ h hp ↦ hp.saturation_subset h

@[simp] theorem saturationClosure_apply (s : Set W) : Q.saturationClosure s = Q.saturation s := rfl

@[simp] theorem isClosed_saturationClosure : Q.saturationClosure.IsClosed p ↔ Q.Determines p :=
  Iff.rfl

@[gcongr] theorem saturation_mono {s t : Set W} (h : s ⊆ t) : Q.saturation s ⊆ Q.saturation t :=
  Q.saturationClosure.monotone h

theorem Determines.saturation_eq (hp : Q.Determines p) : Q.saturation p = p :=
  (isClosed_saturationClosure.2 hp).closure_eq

theorem Determines.saturation_subset_iff {s : Set W} (hp : Q.Determines p) :
    Q.saturation s ⊆ p ↔ s ⊆ p :=
  (isClosed_saturationClosure.2 hp).closure_le_iff

/-- Two sets have disjoint saturations exactly when the saturation of one misses the other. -/
theorem disjoint_saturation_right {s t : Set W} :
    Disjoint (Q.saturation s) (Q.saturation t) ↔ Disjoint (Q.saturation s) t := by
  refine ⟨fun h ↦ h.mono_right (Q.subset_saturation t), fun h ↦ ?_⟩
  rw [← Set.subset_compl_iff_disjoint_left] at h ⊢
  exact (Q.determines_saturation s).compl.saturation_subset h

/-! ### Answers compatible with information -/

variable {J K : Set W}

/-- The cells of `Q` compatible with the information `J`, those that `J` does not rule out
([groenendijk-stokhof-1984]). -/
def compatible (Q : Setoid W) (J : Set W) : Set (Set W) := {X ∈ Q.classes | (X ∩ J).Nonempty}

theorem compatible_mono (Q : Setoid W) (h : J ⊆ K) : Q.compatible J ⊆ Q.compatible K :=
  fun _ hX ↦ ⟨hX.1, hX.2.mono (Set.inter_subset_inter_right _ h)⟩

/-- `J` is closer to an answer to `Q` than `K` when it lies within `K` and rules out a cell that
`K` leaves open. Information `K` updated with a proposition `p` receives a partial answer when
`K ∩ p` is closer to an answer than `K` ([groenendijk-stokhof-1984]). -/
def CloserToAnswer (Q : Setoid W) (J K : Set W) : Prop := J ⊆ K ∧ Q.compatible J ⊂ Q.compatible K

/-- `J` gives access to the true answer at `w` when the cell of `w` is compatible with it. -/
def GivesAccess (Q : Setoid W) (J : Set W) (w : W) : Prop := Q.cell w ∈ Q.compatible J

theorem givesAccess_iff : Q.GivesAccess J w ↔ (Q.cell w ∩ J).Nonempty :=
  and_iff_right (Q.mem_classes w)

theorem closerToAnswer_iff :
    Q.CloserToAnswer J K ↔ J ⊆ K ∧ ∃ w, (Q.cell w ∩ K).Nonempty ∧ ¬ (Q.cell w ∩ J).Nonempty := by
  refine and_congr_right fun hJK ↦ ?_
  rw [Set.ssubset_iff_of_subset (Q.compatible_mono hJK)]
  exact ⟨fun ⟨_, ⟨⟨w, rfl⟩, hK⟩, hJ⟩ ↦ ⟨w, hK, fun h ↦ hJ ⟨Q.mem_classes w, h⟩⟩,
    fun ⟨w, hK, hJ⟩ ↦ ⟨_, ⟨Q.mem_classes w, hK⟩, fun h ↦ hJ h.2⟩⟩

/-- Information updated with a proposition that the question determines and that the information
does not entail is closer to an answer. -/
theorem Determines.closerToAnswer_inter (hp : Q.Determines p) (hK : ¬ K ⊆ p) :
    Q.CloserToAnswer (K ∩ p) K :=
  let ⟨w, hwK, hwp⟩ := Set.not_subset.1 hK
  closerToAnswer_iff.2 ⟨Set.inter_subset_left, w, ⟨w, Q.mem_cell_self w, hwK⟩,
    fun ⟨_, hv, _, hvp⟩ ↦ hwp ((hp.iff hv).1 hvp)⟩

end Setoid
