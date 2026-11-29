module

public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Pragmatics.BidirectionalOT.Blocking
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The preferences of speaker and hearer

Bidirectional optimality theory evaluates form-meaning pairs from the speaker's and the hearer's
side at once. Each of the two has a preference among the pairs: the speaker prefers one form to
another for a meaning, and the hearer one meaning to another for a form. The preferences come
from a harmony, a function `f` on the pairs with `f q < f p` when `q` is more harmonic than `p`,
compared between pairs of one meaning by the speaker and between pairs of one form by the hearer;
or from an order on the forms and an order on the meanings. A harmony strictly monotone in the
two orders gives the speaker the order on the forms and the hearer the order on the meanings.

## Main definitions

* `BidirectionalOT.Preferences`: the speaker's and the hearer's preferences among the pairs.
* `BidirectionalOT.Preferences.any`: one of the two prefers a pair to another.
* `BidirectionalOT.Preferences.ofHarmony`: the preferences a harmony gives.
* `BidirectionalOT.Preferences.ofOrders`: the preferences an order on the forms and an order on
  the meanings give.
* `BidirectionalOT.Preferences.ofCosts`: the preferences a cost of the forms and a cost of the
  meanings give.
* `BidirectionalOT.Preferences.comap`: the preferences pulled back along a map of pairs.

## Main results

* `BidirectionalOT.Preferences.ofHarmony_eq_ofOrders`: a harmony strictly monotone in the two
  orders gives the preferences of the orders.
* `BidirectionalOT.Preferences.comap_ofHarmony`: an injective relabelling of forms and meanings
  pulls the preferences of a harmony back to those of the relabelled harmony.

## Implementation notes

The preferences of the speaker and of the hearer are two relations, and a harmony is one way to
give them, following [jaeger-2002], for whom the ranked constraints that induce the ordering are
inessential to optimization. An OT system's harmony is
`OptimalityTheory.ViolationProfile.ofList`, whose order is well-founded on any generator.

## References

* [blutner-2000]
* [jaeger-2002]
* [dekker-van-rooy-2000]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

/-! ### Preferences -/

/-- Two pairs with the same form, which the hearer compares. -/
abbrev SameForm (q p : F × M) : Prop := q.1 = p.1

/-- Two pairs with the same meaning, which the speaker compares. -/
abbrev SameMeaning (q p : F × M) : Prop := q.2 = p.2

/-- Two pairs compete when they share a form or a meaning. -/
abbrev Competes (q p : F × M) : Prop := SameForm q p ∨ SameMeaning q p

theorem competes_comm {p q : F × M} : Competes p q ↔ Competes q p := or_congr eq_comm eq_comm

/-- The preferences of the speaker and of the hearer among form-meaning pairs: `P.speaker q p`
when the speaker prefers `q` to `p`. -/
@[ext] structure Preferences (F : Type u) (M : Type v) where
  /-- The speaker's preference, the Q-principle's. -/
  speaker : F × M → F × M → Prop
  /-- The hearer's preference, the I-principle's. -/
  hearer : F × M → F × M → Prop

namespace Preferences

/-- One of the two prefers `q` to `p`. -/
def any (P : Preferences F M) (q p : F × M) : Prop := P.speaker q p ∨ P.hearer q p

instance (P : Preferences F M) [DecidableRel P.speaker] [DecidableRel P.hearer] :
    DecidableRel P.any :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The preferences a harmony gives: the speaker compares the pairs of a meaning and the hearer
the pairs of a form. -/
def ofHarmony [LT α] (f : F × M → α) : Preferences F M where
  speaker q p := SameMeaning q p ∧ f q < f p
  hearer q p := SameForm q p ∧ f q < f p

/-- The preferences an order on the forms and an order on the meanings give: the speaker prefers
the lesser form for a meaning and the hearer the lesser meaning for a form. -/
def ofOrders [LT F] [LT M] : Preferences F M where
  speaker q p := SameMeaning q p ∧ q.1 < p.1
  hearer q p := SameForm q p ∧ q.2 < p.2

/-- The preferences a cost of the forms and a cost of the meanings give: the speaker prefers the
form of lesser cost for a meaning and the hearer the meaning of lesser cost for a form. -/
def ofCosts {β : Type*} [LT α] [LT β] (c : F → α) (d : M → β) : Preferences F M where
  speaker q p := SameMeaning q p ∧ c q.1 < c p.1
  hearer q p := SameForm q p ∧ d q.2 < d p.2

theorem ofCosts_id [LT F] [LT M] : ofCosts (id : F → F) (id : M → M) = ofOrders := rfl

section Harmony

variable [LT α] {f : F × M → α} {p q : F × M}

theorem any_ofHarmony_iff : (ofHarmony f).any q p ↔ Competes q p ∧ f q < f p := by
  simp only [any, ofHarmony, Competes, or_and_right, or_comm]

instance [DecidableEq F] [DecidableEq M] [DecidableLT α] (f : F × M → α) :
    DecidableRel (ofHarmony f).speaker :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq F] [DecidableEq M] [DecidableLT α] (f : F × M → α) :
    DecidableRel (ofHarmony f).hearer :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [IsTrans α (· < ·)] (f : F × M → α) : IsTrans (F × M) (ofHarmony f).speaker :=
  ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, _root_.trans h.2 h'.2⟩⟩

instance [IsTrans α (· < ·)] (f : F × M → α) : IsTrans (F × M) (ofHarmony f).hearer :=
  ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, _root_.trans h.2 h'.2⟩⟩

/-- Preference is well-founded on a generator whose harmonies are. -/
theorem wellFoundedOn_ofHarmony {pairs : Set (F × M)} (h : (f '' pairs).IsWF) :
    pairs.WellFoundedOn (ofHarmony f).any :=
  (Set.wellFoundedOn_image.1 h).mono (fun _ _ h ↦ h.elim (·.2) (·.2)) subset_rfl

end Harmony

instance [DecidableEq F] [DecidableEq M] [LT F] [LT M] [DecidableLT F] [DecidableLT M] :
    DecidableRel (ofOrders : Preferences F M).speaker :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [DecidableEq F] [DecidableEq M] [LT F] [LT M] [DecidableLT F] [DecidableLT M] :
    DecidableRel (ofOrders : Preferences F M).hearer :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A harmony strictly monotone in an order on the forms and an order on the meanings gives the
speaker the order on the forms and the hearer the order on the meanings. -/
theorem ofHarmony_eq_ofOrders [Preorder α] [LinearOrder F] [LinearOrder M] {f : F × M → α}
    (hf : StrictMono f) : ofHarmony f = ofOrders := by
  ext ⟨a, b⟩ ⟨c, d⟩
  · refine and_congr_right fun (h : b = d) ↦ ?_
    subst h
    exact ⟨fun hlt ↦ lt_of_not_ge fun hle ↦
        hlt.not_ge (hf.monotone (Prod.mk_le_mk.2 ⟨hle, le_rfl⟩)),
      fun h ↦ hf (Prod.mk_lt_mk_iff_left.2 h)⟩
  · refine and_congr_right fun (h : a = c) ↦ ?_
    subst h
    exact ⟨fun hlt ↦ lt_of_not_ge fun hle ↦
        hlt.not_ge (hf.monotone (Prod.mk_le_mk.2 ⟨le_rfl, hle⟩)),
      fun h ↦ hf (Prod.mk_lt_mk_iff_right.2 h)⟩

/-- Preference by the two orders is well-founded on a generator well-founded in their product. -/
theorem wellFoundedOn_ofOrders [Preorder F] [Preorder M] {pairs : Set (F × M)} (h : pairs.IsWF) :
    pairs.WellFoundedOn (ofOrders : Preferences F M).any :=
  Set.WellFoundedOn.mono h (fun _ _ h ↦ h.elim
    (fun h ↦ Prod.lt_iff.2 (.inl ⟨h.2, h.1.le⟩)) fun h ↦ Prod.lt_iff.2 (.inr ⟨h.1.le, h.2⟩))
    subset_rfl

/-! #### Pulling preferences back along a map of pairs -/

section Comap

variable {F' : Type*} {M' : Type*} {F'' : Type*} {M'' : Type*}

/-- The preferences among pairs that a map `g` of pairs induces from preferences among their
images: `q` is preferred to `p` when `g q` is preferred to `g p`. -/
def comap (g : F × M → F' × M') (P : Preferences F' M') : Preferences F M where
  speaker := g ⁻¹'o P.speaker
  hearer := g ⁻¹'o P.hearer

@[simp] theorem comap_id (P : Preferences F M) : P.comap id = P := rfl

theorem comap_comap (g : F × M → F' × M') (g' : F' × M' → F'' × M'') (P : Preferences F'' M'') :
    (P.comap g').comap g = P.comap (g' ∘ g) := rfl

@[simp] theorem any_comap (g : F × M → F' × M') (P : Preferences F' M') :
    (P.comap g).any = g ⁻¹'o P.any := rfl

/-- Relabelling forms and meanings injectively pulls the preferences of a harmony back to those
of the relabelled harmony. -/
theorem comap_ofHarmony [LT α] (f : F' × M' → α) {φ : F → F'} {ψ : M → M'} (hφ : Injective φ)
    (hψ : Injective ψ) : (ofHarmony f).comap (Prod.map φ ψ) = ofHarmony (f ∘ Prod.map φ ψ) := by
  ext q p
  · exact and_congr_left fun _ ↦ hψ.eq_iff
  · exact and_congr_left fun _ ↦ hφ.eq_iff

end Comap

end Preferences

end BidirectionalOT
