module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Hom.Set

/-!
# The asymmetric part of a relation  `[UPSTREAM]`

The asymmetric part of a relation `r` holds of `a` and `b` when `r a b` holds and `r b a` does
not. It is the strict counterpart of mathlib's `AntisymmRel`, the symmetric part, and on a preorder
it is `<`. Social choice reads it as strict preference when `r` is weak preference.

Upstream home: `Mathlib/Order/Antisymmetrization.lean`, beside `AntisymmRel`.

A map `f` from a preorder into a partial order with `f a ≤ f b ↔ a ≤ b` is constant on the classes
of the antisymmetrization, which it embeds. The antisymmetrization is then the range of `f` in its
order, the order counterpart of `Setoid.quotientKerEquivRange`. Two maps on one type therefore
order it alike exactly when the second is the first followed by an order embedding of its range.

## Main definitions

* `AsymmRel`: the asymmetric part of a relation.
* `Antisymmetrization.orderEmbedding`: the order embedding of the antisymmetrization of a preorder
  by a map whose order is the preorder.
* `Antisymmetrization.orderIsoRange`: the antisymmetrization as the range of such a map.

## Main results

* `forall_le_iff_le_iff_exists_orderEmbedding`: two maps into partial orders order their domain
  alike exactly when the second is the first followed by an order embedding of its range.
-/

@[expose] public section

/-- The asymmetric part of a relation holds of `a` and `b` when `r a b` and not `r b a`. Mathlib's
`AntisymmRel r` is the symmetric part. -/
def AsymmRel {α : Type*} (r : α → α → Prop) (a b : α) : Prop := r a b ∧ ¬ r b a

instance {α : Type*} (r : α → α → Prop) [DecidableRel r] (a b : α) :
    Decidable (AsymmRel r a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem AsymmRel.trans_le {α : Type*} {r : α → α → Prop} [IsTrans α r] {a b c : α}
    (h : AsymmRel r a b) (h' : r b c) : AsymmRel r a c :=
  ⟨IsTrans.trans _ _ _ h.1 h', fun hca ↦ h.2 (IsTrans.trans _ _ _ h' hca)⟩

theorem asymmRel_of_rel_of_asymmRel {α : Type*} {r : α → α → Prop} [IsTrans α r] {a b c : α}
    (h : r a b) (h' : AsymmRel r b c) : AsymmRel r a c :=
  ⟨IsTrans.trans _ _ _ h h'.1, fun hca ↦ h'.2 (IsTrans.trans _ _ _ hca h)⟩

namespace Antisymmetrization

variable {α β : Type*} [Preorder α] [PartialOrder β]

/-- A map into a partial order whose order is the preorder of its domain embeds the
antisymmetrization of the domain. -/
def orderEmbedding (f : α → β) (h : ∀ a b, f a ≤ f b ↔ a ≤ b) :
    Antisymmetrization α (· ≤ ·) ↪o β :=
  .ofMapLEIff (Quotient.lift f fun _ _ hab ↦ le_antisymm ((h _ _).2 hab.1) ((h _ _).2 hab.2)) <|
    Quotient.ind₂ fun _ _ ↦ h _ _

@[simp]
theorem orderEmbedding_toAntisymmetrization (f : α → β) (h : ∀ a b, f a ≤ f b ↔ a ≤ b) (a : α) :
    orderEmbedding f h (toAntisymmetrization (· ≤ ·) a) = f a :=
  rfl

/-- The antisymmetrization of a preorder is the range, in its order, of a map into a partial order
whose order is the preorder. -/
noncomputable def orderIsoRange (f : α → β) (h : ∀ a b, f a ≤ f b ↔ a ≤ b) :
    Antisymmetrization α (· ≤ ·) ≃o Set.range f :=
  (orderEmbedding f h).orderIso.trans (Set.orderIsoOfEq _ _ (Set.range_quot_lift _))

@[simp]
theorem coe_orderIsoRange_toAntisymmetrization (f : α → β) (h : ∀ a b, f a ≤ f b ↔ a ≤ b) (a : α) :
    (orderIsoRange f h (toAntisymmetrization (· ≤ ·) a) : β) = f a :=
  rfl

@[simp]
theorem orderIsoRange_symm_rangeFactorization (f : α → β) (h : ∀ a b, f a ≤ f b ↔ a ≤ b) (a : α) :
    (orderIsoRange f h).symm (Set.rangeFactorization f a) = toAntisymmetrization (· ≤ ·) a :=
  (orderIsoRange f h).symm_apply_apply (toAntisymmetrization (· ≤ ·) a)

end Antisymmetrization

/-- Two maps into partial orders order their domain alike exactly when the second is the first
followed by an order embedding of its range. -/
theorem forall_le_iff_le_iff_exists_orderEmbedding {ι α β : Type*} [PartialOrder α]
    [PartialOrder β] {f : ι → α} {g : ι → β} :
    (∀ a b, g a ≤ g b ↔ f a ≤ f b) ↔ ∃ e : Set.range f ↪o β, g = e ∘ Set.rangeFactorization f := by
  let : Preorder ι := Preorder.lift f
  refine ⟨fun h ↦ ⟨(Antisymmetrization.orderIsoRange f fun _ _ ↦ .rfl).symm.toOrderEmbedding.trans
    (Antisymmetrization.orderEmbedding g h), funext fun a ↦ by simp⟩, ?_⟩
  rintro ⟨e, rfl⟩ a b
  exact e.le_iff_le
