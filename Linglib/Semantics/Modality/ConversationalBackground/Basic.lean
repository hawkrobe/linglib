module

public import Linglib.Core.Order.Minimals
public import Linglib.Core.Order.OfLowerSets.Lattice
public import Linglib.Core.Order.OfLowerSets.Minimals
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# Conversational backgrounds

A premise set is a set of propositions `A : Set (Set W)`. Its intersection `⋂₀ A` is the set of
worlds verifying every premise, so `p` follows from `A` when `⋂₀ A ⊆ p`, and `A` is consistent
when `⋂₀ A` is nonempty. A premise set also ranks worlds:
`w` is at least as good as `z` when `w` verifies every premise `z` does, a preorder that is in
general not total, whose minimal elements in a domain are its best worlds.

A conversational background assigns each world a premise set. Kratzer's modal base and ordering
source are both conversational backgrounds, told apart only by their role: the premises of a
modal base at `w` fix the worlds accessible from `w`, and those of an ordering source rank them.

## Main definitions

* `ConversationalBackground W`: the backgrounds over `W`, a complete lattice pointwise, with `⊥` the
  empty background.
* `ConversationalBackground.accessibleWorlds f w`: the worlds verifying every premise of `f w`.
* `ConversationalBackground.IsRealistic`, `ConversationalBackground.IsTotallyRealistic`,
  `ConversationalBackground.IsConsistent`.
* `ConversationalBackground.restrict f α`: `f` with the premise `α` added at every world.
* `f.bestWorlds g w`: the minimal worlds accessible under `f` ranked by `g`.

## Implementation notes

* The ordering a premise set induces is written `≤[A]`, notation of the scope `PremiseOrdering`.
  A `DecidableRel` instance on that order would be keyed on every `≤`-goal downstream, so a study
  that decides a premise ordering supplies a local instance for its own ordering source.

## References

* [kratzer-1977]
* [kratzer-1981]
* [kratzer-2012]
-/

@[expose] public section

open scoped PremiseOrdering

variable {W : Type*}

/-- A conversational background assigns each world a premise set. -/
abbrev ConversationalBackground (W : Type*) := W → Set (Set W)

namespace ConversationalBackground

variable {f f' : ConversationalBackground W} {w v : W}

/-- The worlds accessible from `w` under `f` are those verifying every premise of `f w`,
Kratzer's `⋂f(w)`. -/
def accessibleWorlds (f : ConversationalBackground W) (w : W) : Set W := ⋂₀ f w

@[simp] theorem mem_accessibleWorlds : v ∈ f.accessibleWorlds w ↔ ∀ p ∈ f w, v ∈ p :=
  Set.mem_sInter

theorem accessibleWorlds_anti (h : f w ⊆ f' w) : f'.accessibleWorlds w ⊆ f.accessibleWorlds w :=
  Set.sInter_subset_sInter h

@[simp] theorem accessibleWorlds_bot (w : W) : (⊥ : ConversationalBackground W).accessibleWorlds w =
    .univ :=
  Set.sInter_empty

theorem accessibleWorlds_sup (f g : ConversationalBackground W) (w : W) :
    (f ⊔ g).accessibleWorlds w = f.accessibleWorlds w ∩ g.accessibleWorlds w :=
  Set.sInter_union (f w) (g w)

/-- A background is realistic when every world is accessible from itself, verifying its own
premises. -/
def IsRealistic (f : ConversationalBackground W) : Prop := ∀ w, w ∈ f.accessibleWorlds w

/-- A background is totally realistic when its premises at a world single out that world. -/
def IsTotallyRealistic (f : ConversationalBackground W) : Prop := ∀ w, f.accessibleWorlds w = {w}

/-- A background is consistent when its premises at every world are jointly satisfiable, some
world verifying them all. -/
def IsConsistent (f : ConversationalBackground W) : Prop := ∀ w, (f.accessibleWorlds w).Nonempty

theorem IsRealistic.isConsistent (h : f.IsRealistic) : f.IsConsistent := fun w ↦ ⟨w, h w⟩

/-- The background `f` restricted by `α`, the premise a conditional antecedent adds, so that
*if α, must β* is `must_{f + α} β`. -/
def restrict (f : ConversationalBackground W) (α : Set W) : ConversationalBackground W := fun w ↦
    insert α (f w)

theorem accessibleWorlds_restrict (f : ConversationalBackground W) (α : Set W) (w : W) :
    (f.restrict α).accessibleWorlds w = f.accessibleWorlds w ∩ α :=
  (Set.sInter_insert α (f w)).trans (Set.inter_comm _ _)

@[simp] theorem mem_accessibleWorlds_restrict {α : Set W} :
    v ∈ (f.restrict α).accessibleWorlds w ↔ v ∈ f.accessibleWorlds w ∧ v ∈ α := by
  rw [accessibleWorlds_restrict, Set.mem_inter_iff]

/-- A stronger antecedent leaves fewer accessible worlds. -/
theorem accessibleWorlds_restrict_mono {α₁ α₂ : Set W} (h : α₂ ⊆ α₁) :
    (f.restrict α₂).accessibleWorlds w ⊆ (f.restrict α₁).accessibleWorlds w := by
  rw [accessibleWorlds_restrict, accessibleWorlds_restrict]
  exact Set.inter_subset_inter_right _ h

end ConversationalBackground

/-! ### The ordering -/

section Accessible

variable {g : ConversationalBackground W} {w b v : W}

/-- A world verifying every premise of an ordering source is at least as good as every world. -/
theorem ConversationalBackground.le_of_mem_accessibleWorlds (hb : b ∈ g.accessibleWorlds w) (v : W) : b ≤[g w] v :=
  (Preorder.ofLowerSets_le_iff _ _ _).2 fun _ hr _ ↦ ConversationalBackground.mem_accessibleWorlds.1
      hb _ hr

/-- The worlds verifying every premise of an ordering source are those at least as good as one of
them. -/
theorem ConversationalBackground.mem_accessibleWorlds_iff_le (hb : b ∈ g.accessibleWorlds w) :
    v ∈ g.accessibleWorlds w ↔ (v ≤[g w] b) :=
  ⟨fun hv ↦ le_of_mem_accessibleWorlds hv b, fun hvb ↦
      ConversationalBackground.mem_accessibleWorlds.2
    fun _ hr ↦ (Preorder.ofLowerSets_le_iff _ _ _).1 hvb _ hr
      (ConversationalBackground.mem_accessibleWorlds.1 hb _ hr)⟩

end Accessible

/-! ### Best worlds -/

/-- The best accessible worlds from `w` are the minimal accessible worlds under the ordering source
at `w`, the members that no other member strictly betters. The dominance form, at least as good as
every member, is empty on an ordering that is not total, such as Kratzer's practical-inference
example, so minimality is the faithful reading. Kratzer's official necessity is the limit-free
`ConversationalBackground.necessity`, the principal filter of this set exactly under the Limit
Assumption (`ConversationalBackground.necessity_eq_principal`). -/
def ConversationalBackground.bestWorlds (f g : ConversationalBackground W) (w : W) : Set W :=
  (≤[g w]).minimals (f.accessibleWorlds w)

theorem ConversationalBackground.mem_bestWorlds {f g : ConversationalBackground W} {w u : W} :
    u ∈ f.bestWorlds g w ↔
      u ∈ f.accessibleWorlds w ∧ ∀ v ∈ f.accessibleWorlds w, (v ≤[g w] u) → (u ≤[g w] v) :=
  Iff.rfl

@[simp] theorem ConversationalBackground.bestWorlds_bot (f : ConversationalBackground W) (w : W) :
    f.bestWorlds ⊥ w = f.accessibleWorlds w := by
  simp [ConversationalBackground.bestWorlds]

theorem ConversationalBackground.bestWorlds_eq_accessibleWorlds_sup {f g : ConversationalBackground
    W} {w : W}
    (h : ((f ⊔ g).accessibleWorlds w).Nonempty) :
    f.bestWorlds g w = (f ⊔ g).accessibleWorlds w := by
  rw [ConversationalBackground.accessibleWorlds_sup] at h ⊢
  obtain ⟨b, hbf, hbg⟩ := h
  rw [ConversationalBackground.bestWorlds, Preorder.minimals_ofLowerSets_eq ⟨b, hbf,
    ConversationalBackground.mem_accessibleWorlds.1 hbg⟩]
  exact Set.ext fun _ ↦ and_congr_right' ConversationalBackground.mem_accessibleWorlds.symm

theorem ConversationalBackground.mem_bestWorlds_insert {f g : ConversationalBackground W} {p q : Set
    W} {w u : W}
    (hq : q ∈ g w) (hpq : ∀ v ∈ q, v ∉ p) (hu : u ∈ f.bestWorlds g w) (huq : u ∈ q) :
    u ∈ f.bestWorlds (fun v ↦ insert p (g v)) w := by
  refine ⟨hu.1, fun v hv hvu ↦ ?_⟩
  rw [Preorder.ofLowerSets_le_iff] at hvu ⊢
  have hvq : v ∈ q := hvu q (Set.mem_insert_of_mem p hq) huq
  intro r hr
  rcases hr with rfl | hr
  · exact fun hrv ↦ absurd hrv (hpq v hvq)
  · exact (Preorder.ofLowerSets_le_iff _ _ _).1 (hu.2 hv
      ((Preorder.ofLowerSets_le_iff _ _ _).2 fun r' hr' ↦ hvu r' (Set.mem_insert_of_mem p hr')))
      r hr

theorem ConversationalBackground.mem_bestWorlds_of_subset {f f' g : ConversationalBackground W} {w u
    : W}
    (h : f'.accessibleWorlds w ⊆ f.accessibleWorlds w) (hu : u ∈ f.bestWorlds g w)
    (hu' : u ∈ f'.accessibleWorlds w) : u ∈ f'.bestWorlds g w :=
  Preorder.mem_minimals_of_subset h hu hu'
