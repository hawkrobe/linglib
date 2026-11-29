module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WellFoundedSet

/-!
# The blocking step

For a relation `r` of preference on a type, a set `S` blocks an element `p` when some member of
`S` is preferred to `p`. The blocking step sends `S` to the members of a given set `G` that `S`
does not block. It is antitone in `S`.

Whether an element of `G` is unblocked by a set depends only on the elements preferred to it.
When the relation is well-founded on `G` this settles membership from the bottom up, so the step
cannot exchange two different sets. Every uniqueness statement about the pairs that survive
blocking is an instance.

## Main definitions

* `BidirectionalOT.Blocks`: a member of a set is preferred to the given element.
* `BidirectionalOT.unblockedSet`: the members of `G` that a set does not block.
* `BidirectionalOT.unblockedHom`: the step as a monotone map into the dual order.

## Main results

* `BidirectionalOT.eq_of_unblockedSet_eq`: on a generator where the relation is well-founded, two
  sets each of which is the set the other leaves unblocked are equal.

## References

* [blutner-2000]
* [jaeger-2002]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

/-! ### Blocking -/

section Blocks

variable (r : X → X → Prop) (G : Set X) {S T : Set X} {p : X}

/-- `Blocks r S p` holds when some member of `S` is preferred to `p`. -/
def Blocks (S : Set X) (p : X) : Prop := ∃ q ∈ S, r q p

variable {r} in
theorem Blocks.mono (hST : S ⊆ T) : Blocks r S p → Blocks r T p :=
  fun ⟨q, hq, h⟩ ↦ ⟨q, hST hq, h⟩

variable {r} in
/-- Whether `S` blocks `p` depends only on the pairs preferred to `p`. -/
theorem blocks_congr (h : ∀ q, r q p → (q ∈ S ↔ q ∈ T)) : Blocks r S p ↔ Blocks r T p :=
  exists_congr fun q ↦ ⟨fun ⟨a, b⟩ ↦ ⟨(h q b).1 a, b⟩, fun ⟨a, b⟩ ↦ ⟨(h q b).2 a, b⟩⟩

variable {r} in
theorem blocks_union : Blocks r (S ∪ T) p ↔ Blocks r S p ∨ Blocks r T p := by
  simp only [Blocks, Set.mem_union, or_and_right, exists_or]

instance [DecidableRel r] (S : Finset X) : Decidable (Blocks r ↑S p) :=
  decidable_of_iff (∃ q ∈ S, r q p) Iff.rfl

/-- The members of `G` that `S` does not block. Antitone in `S`. -/
def unblockedSet (S : Set X) : Set X := {p ∈ G | ¬ Blocks r S p}

@[simp] theorem mem_unblockedSet : p ∈ unblockedSet r G S ↔ p ∈ G ∧ ¬ Blocks r S p := Iff.rfl

theorem unblockedSet_subset : unblockedSet r G S ⊆ G := fun _ hp ↦ hp.1

theorem unblockedSet_antitone : Antitone (unblockedSet r G) :=
  fun _ _ hST _ hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono hST)⟩

/-- The blocking step as a monotone map into the dual order. -/
def unblockedHom : Set X →o (Set X)ᵒᵈ :=
  ⟨toDual ∘ unblockedSet r G, fun _ _ h ↦ unblockedSet_antitone r G h⟩

@[simp] theorem unblockedHom_apply (S : Set X) :
    unblockedHom r G S = toDual (unblockedSet r G S) := rfl

variable {r G} in
/-- On a generator where the relation is well-founded, two sets each of which is the set the
other leaves unblocked are equal. Whether an element is unblocked is settled by the elements
below it, so the blocking step has at most one fixed point, and its square has exactly one. -/
theorem eq_of_unblockedSet_eq (h : G.WellFoundedOn r) (hST : unblockedSet r G S = T)
    (hTS : unblockedSet r G T = S) : S = T := by
  have hS : S ⊆ G := hTS ▸ unblockedSet_subset r G
  have hT : T ⊆ G := hST ▸ unblockedSet_subset r G
  have key : ∀ p ∈ G, (p ∈ S ↔ p ∈ T) := fun p hp ↦ by
    refine h.induction (P := fun p ↦ p ∈ S ↔ p ∈ T) hp fun p hp ih ↦ ?_
    have h1 : p ∈ S ↔ ¬ Blocks r T p := by rw [← hTS]; exact and_iff_right hp
    have h2 : p ∈ T ↔ ¬ Blocks r S p := by rw [← hST]; exact and_iff_right hp
    rw [h1, h2, not_iff_not]
    refine blocks_congr fun q hq ↦ ?_
    by_cases hqG : q ∈ G
    · exact (ih q hqG hq).symm
    · exact ⟨fun hq ↦ absurd (hT hq) hqG, fun hq ↦ absurd (hS hq) hqG⟩
  ext p
  by_cases hp : p ∈ G
  · exact key p hp
  · exact ⟨fun h ↦ absurd (hS h) hp, fun h ↦ absurd (hT h) hp⟩

end Blocks

end BidirectionalOT
