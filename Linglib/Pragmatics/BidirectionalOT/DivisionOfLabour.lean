module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Mathlib.Order.Hom.Basic

/-!
# The division of pragmatic labour

With an order on the forms and an order on the meanings, weak bidirection pairs the forms with
the meanings along an isomorphism of the two orders: the unmarked form with the unmarked meaning
and the marked form with the marked one, the division of pragmatic labour of [horn-1984].

## Main results

* `BidirectionalOT.superoptimalSet_ofOrders_eq_graphOn`: on a generator containing the graph of an
  isomorphism of the two orders, the super-optimal pairs are that graph.
* `BidirectionalOT.superoptimalSet_eq_graphOn`: the same under every harmony strictly monotone in
  the two orders.

## References

* [blutner-2000]
* [horn-1984]
* [atlas-levinson-1981]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual Relation
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Markedness and the division of labour -/

section Markedness

open Set (univ mem_graphOn)

variable [LinearOrder F] [LinearOrder M] (pairs : Set (F × M))

/-- On a generator well-founded in the two orders and containing the graph of an isomorphism `e`
between them, the super-optimal pairs are exactly that graph. This is the division of pragmatic
labour. -/
theorem superoptimalSet_ofOrders_eq_graphOn (e : F ≃o M) (h : pairs.IsWF)
    (he : univ.graphOn e ⊆ pairs) : superoptimalSet pairs ofOrders = univ.graphOn e := by
  refine (eq_superoptimalSet_of_isStableSet pairs _ (wellFoundedOn_ofOrders h) ?_).symm
  ext ⟨a, b⟩
  change (a, b) ∈ pairs ∧ ¬ Dominates ofOrders.any (univ.graphOn e) (a, b) ↔ (a, b) ∈ univ.graphOn e
  refine ⟨fun ⟨_, hb⟩ ↦ mem_graphOn.2 ⟨trivial, ?_⟩, fun hab ↦ ⟨he hab, ?_⟩⟩
  · refine not_not.1 fun hne ↦ (lt_or_gt_of_ne hne).elim (fun hlt ↦ ?_) fun hlt ↦ ?_
    · exact hb ⟨(a, e a), ⟨a, trivial, rfl⟩, .inr ⟨rfl, hlt⟩⟩
    · exact hb ⟨(e.symm b, b), ⟨e.symm b, trivial, by simp⟩, .inl ⟨rfl, e.symm_apply_lt.2 hlt⟩⟩
  · obtain ⟨-, rfl⟩ : a ∈ univ ∧ e a = b := mem_graphOn.1 hab
    rintro ⟨_, ⟨c, -, rfl⟩, ⟨hc, hlt⟩ | ⟨hc, hlt⟩⟩
    · obtain rfl : c = a := e.injective hc
      exact lt_irrefl _ hlt
    · obtain rfl : c = a := hc
      exact lt_irrefl _ hlt

/-- The division of pragmatic labour under every harmony strictly monotone in the two orders. -/
theorem superoptimalSet_eq_graphOn [Preorder α] {f : F × M → α} (e : F ≃o M) (hf : StrictMono f)
    (h : pairs.IsWF) (he : univ.graphOn e ⊆ pairs) :
    superoptimalSet pairs (ofHarmony f) = univ.graphOn e := by
  rw [ofHarmony_eq_ofOrders hf, superoptimalSet_ofOrders_eq_graphOn pairs e h he]

end Markedness

end BidirectionalOT
