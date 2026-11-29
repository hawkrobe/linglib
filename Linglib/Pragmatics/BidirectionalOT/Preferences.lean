module

public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Pragmatics.BidirectionalOT.Blocking
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The preferences of speaker and hearer

Bidirectional optimality theory evaluates form-meaning pairs from the speaker's and the hearer's
side at once. Each of the two has a preference among the pairs: the speaker prefers one form to
another for a meaning, and the hearer one meaning to another for a form. The preferences come
from an ordering of the pairs, compared between pairs of one meaning by the speaker and between
pairs of one form by the hearer; from a harmony, a function `f` on the pairs with `f q < f p` when
`q` is more harmonic than `p`, which orders the pairs by their values; or from an order on the
forms and an order on the meanings. A harmony strictly monotone in the two orders gives the
speaker the order on the forms and the hearer the order on the meanings.

Not every pair of preferences comes from a transitive ordering of the pairs. Those that do are
the ones in which each of the two compares only the pairs it can, and a chain of preferences of
either from one pair to another settles the preference of whoever compares the two. The
transitive closure of the joint preference is then such an ordering.

## Main definitions

* `BidirectionalOT.Preferences`: the speaker's and the hearer's preferences among the pairs.
* `BidirectionalOT.Preferences.any`: one of the two prefers a pair to another.
* `BidirectionalOT.Preferences.ofRel`: the preferences an ordering of the pairs gives.
* `BidirectionalOT.Preferences.ofHarmony`: the preferences a harmony gives.
* `BidirectionalOT.Preferences.ofOrders`: the preferences an order on the forms and an order on
  the meanings give.

## Main results

* `BidirectionalOT.Preferences.exists_isTrans_ofRel_eq_iff`: preferences come from a transitive
  ordering of the pairs exactly when they come from the transitive closure of their joint
  preference.
* `BidirectionalOT.Preferences.ofRel_transGen_any_eq_iff`: the condition on the two preferences
  under which they do.
* `BidirectionalOT.Preferences.ofHarmony_eq_ofOrders`: a harmony strictly monotone in the two
  orders gives the preferences of the orders.

## Implementation notes

The preferences of the speaker and of the hearer are two relations, and an ordering of the pairs
is one way to give them, following [jaeger-2002], for whom the ranked constraints that induce the
ordering are inessential to optimization. An OT system's harmony is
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

/-- The preferences an ordering of the pairs gives: the speaker compares the pairs of a meaning
and the hearer the pairs of a form. -/
def ofRel (r : F × M → F × M → Prop) : Preferences F M where
  speaker q p := SameMeaning q p ∧ r q p
  hearer q p := SameForm q p ∧ r q p

/-- The preferences a harmony gives, those of the ordering of the pairs by their harmonies. -/
def ofHarmony [LT α] (f : F × M → α) : Preferences F M := ofRel fun q p ↦ f q < f p

/-- The preferences an order on the forms and an order on the meanings give: the speaker prefers
the lesser form for a meaning and the hearer the lesser meaning for a form. -/
def ofOrders [LT F] [LT M] : Preferences F M where
  speaker q p := SameMeaning q p ∧ q.1 < p.1
  hearer q p := SameForm q p ∧ q.2 < p.2

/-! ### Preferences given by an ordering of the pairs -/

section Rel

variable {r : F × M → F × M → Prop} {P : Preferences F M} {p q : F × M}

theorem any_ofRel_iff : (ofRel r).any q p ↔ Competes q p ∧ r q p := by
  simp only [any, ofRel, Competes, or_and_right, or_comm]

/-- The preferences a transitive ordering of the pairs gives are those the transitive closure of
their own joint preference gives. -/
theorem ofRel_transGen_any [IsTrans (F × M) r] :
    ofRel (Relation.TransGen (ofRel r).any) = ofRel r := by
  have h : ∀ {q p}, Relation.TransGen (ofRel r).any q p → r q p := fun {q p} ↦
    Relation.transGen_minimal (fun _ _ h ↦ h.elim (·.2) (·.2)) q p
  ext q p
  · exact ⟨fun ⟨hm, ht⟩ ↦ ⟨hm, h ht⟩, fun hs ↦ ⟨hs.1, .single (.inl hs)⟩⟩
  · exact ⟨fun ⟨hm, ht⟩ ↦ ⟨hm, h ht⟩, fun hs ↦ ⟨hs.1, .single (.inr hs)⟩⟩

/-- Preferences are given by the transitive closure of their joint preference exactly when each
of the two compares only pairs it can, and prefers a pair to another whenever a chain of
preferences of either leads from the one to the other. -/
theorem ofRel_transGen_any_eq_iff :
    ofRel (Relation.TransGen P.any) = P ↔
      (∀ q p, P.speaker q p → SameMeaning q p) ∧ (∀ q p, P.hearer q p → SameForm q p) ∧
        ∀ q p, Relation.TransGen P.any q p →
          (SameMeaning q p → P.speaker q p) ∧ (SameForm q p → P.hearer q p) := by
  constructor
  · intro h
    refine ⟨fun q p hs ↦ ?_, fun q p hh ↦ ?_, fun q p ht ↦ ⟨fun hm ↦ ?_, fun hf ↦ ?_⟩⟩
    · rw [← h] at hs; exact hs.1
    · rw [← h] at hh; exact hh.1
    · rw [← h]; exact ⟨hm, ht⟩
    · rw [← h]; exact ⟨hf, ht⟩
  · rintro ⟨hs, hh, ht⟩
    ext q p
    · exact ⟨fun h ↦ (ht q p h.2).1 h.1, fun h ↦ ⟨hs q p h, .single (.inl h)⟩⟩
    · exact ⟨fun h ↦ (ht q p h.2).2 h.1, fun h ↦ ⟨hh q p h, .single (.inr h)⟩⟩

/-- Preferences are given by some transitive ordering of the pairs exactly when they are given by
the transitive closure of their joint preference. -/
theorem exists_isTrans_ofRel_eq_iff :
    (∃ r : F × M → F × M → Prop, IsTrans (F × M) r ∧ ofRel r = P) ↔
      ofRel (Relation.TransGen P.any) = P :=
  ⟨fun ⟨_, _, h⟩ ↦ h ▸ ofRel_transGen_any, fun h ↦ ⟨_, inferInstance, h⟩⟩

end Rel

section Harmony

variable [LT α] {f : F × M → α} {p q : F × M}

theorem any_ofHarmony_iff : (ofHarmony f).any q p ↔ Competes q p ∧ f q < f p :=
  any_ofRel_iff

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

end Preferences

end BidirectionalOT
