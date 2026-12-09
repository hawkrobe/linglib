module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Comparable
public import Mathlib.Order.Concept
public import Linglib.Core.Order.PreorderLattice

/-!
# The trace of a relation

The trace of a relation `φ` on `E`, with `φ a b` read as *`a` exceeds `b`*, is the preorder in which
`a` is at most `b` when `b` exceeds whatever `a` exceeds and whatever exceeds `b` exceeds `a`,
`(∀ c, φ a c → φ b c) ∧ ∀ c, φ c b → φ c a`. It is the coarsest preorder for which `φ` is monotone.
It is total exactly when `φ` is Ferrers and semitransitive. When `φ` is a strict weak order the
trace is *does not exceed*, and when `φ` is read off a map into an order the trace is the order of
the map.

## Main definitions

* `Preorder.trace φ`: the trace of the relation `φ`.

## Main results

* `Preorder.trace_eq_lift`: the trace is the pullback of inclusion along the two polars of a
  point, what it exceeds and what exceeds it.
* `Preorder.le_trace_iff`: a preorder refines the trace exactly when the relation is monotone for
  it.
* `Preorder.total_trace_iff`: the trace is total exactly when the relation is Ferrers and
  semitransitive.
* `Preorder.trace_le_iff_not`, `Preorder.trace_lt_iff`: on a strict weak order the trace is *does
  not exceed*, and its strict part is the converse of the relation.
* `Preorder.trace_le_iff_of_lt`, `Preorder.trace_le_iff_of_le`: the trace of a relation read off a
  map into an order, strictly or not, is the order of the map.
* `Preorder.trace_le_iff_of_isPreorder`: the trace of a preorder is the preorder.
* `asymm_and_isOrderConnected_iff_exists_forall_iff_lt`: a relation is a strict weak order exactly
  when it is read off a map into a linear order.

## Implementation notes

The trace is the intersection of the left and the right trace of a relation on a set, written
here with the lower thing on the left. It is a term and not an instance,
since `E` may carry an order of its own, and it is defined by its unfolded condition and not as
`Preorder.lift` along the polars, so that its proofs take the two conjuncts apart; the two agree
by `Preorder.trace_eq_lift`.

## References

* [bouyssou-marchant-2011]
-/

@[expose] public section

open Function

variable {E D : Type*} {φ : E → E → Prop} {a b : E}

namespace Preorder

/-- The trace of a relation `φ` ranks `a` at most `b` when `b` exceeds whatever `a` exceeds and
whatever exceeds `b` exceeds `a`. -/
@[reducible] def trace (φ : E → E → Prop) : Preorder E where
  le a b := (∀ c, φ a c → φ b c) ∧ ∀ c, φ c b → φ c a
  le_refl _ := ⟨fun _ ↦ id, fun _ ↦ id⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun c h ↦ h₂.1 c (h₁.1 c h), fun c h ↦ h₁.2 c (h₂.2 c h)⟩

instance : IsPreorder E (trace φ).le := @instIsPreorderLe E (trace φ)

theorem trace_le_iff : (trace φ).le a b ↔ (∀ c, φ a c → φ b c) ∧ ∀ c, φ c b → φ c a :=
  Iff.rfl

/-- The trace is the pullback of inclusion along the two polars of a point, what it exceeds and,
in the reverse order, what exceeds it. -/
theorem trace_eq_lift (φ : E → E → Prop) :
    trace φ = Preorder.lift fun a ↦ (upperPolar φ {a}, OrderDual.toDual (lowerPolar φ {a})) :=
  Preorder.ext fun a b ↦
    ⟨fun h ↦ ⟨fun c hc ↦ by rintro _ rfl; exact h.1 c (hc (Set.mem_singleton a)),
        fun c hc ↦ by rintro _ rfl; exact h.2 c (hc (Set.mem_singleton b))⟩,
      fun h ↦ ⟨fun c hc ↦ h.1 (by rintro _ rfl; exact hc) (Set.mem_singleton b),
        fun c hc ↦ h.2 (by rintro _ rfl; exact hc) (Set.mem_singleton a)⟩⟩

/-- A preorder refines the trace of a relation exactly when the relation is monotone for it:
raising the thing that exceeds, or lowering the thing exceeded, preserves the relation. -/
theorem le_trace_iff {p : Preorder E} :
    p ≤ trace φ ↔ ∀ ⦃a a' b b'⦄, p.le a a' → p.le b' b → φ a b → φ a' b' :=
  ⟨fun h _ a' b _ ha hb hab ↦ (h hb).2 a' ((h ha).1 b hab),
    fun h _ _ hab ↦ ⟨fun c ↦ h hab (p.le_refl c), fun c ↦ h (p.le_refl c) hab⟩⟩

/-- The trace of a relation is total exactly when the relation is Ferrers and semitransitive:
whenever `a` exceeds `b` and `c` exceeds `d`, `a` exceeds `d` or `c` exceeds `b`, and whenever `a`
exceeds `b` and `b` exceeds `c`, anything is exceeded by `a` or exceeds `c`. -/
theorem total_trace_iff :
    Std.Total (trace φ).le ↔
      (∀ ⦃a b c d⦄, φ a b → φ c d → φ a d ∨ φ c b) ∧
        ∀ ⦃a b c⦄, φ a b → φ b c → ∀ d, φ a d ∨ φ d c := by
  refine ⟨fun h ↦ ⟨fun a b c d hab hcd ↦ ?_, fun a b c hab hbc d ↦ ?_⟩,
    fun ⟨hF, hS⟩ ↦ ⟨fun a b ↦ ?_⟩⟩
  · exact (h.total a c).symm.imp (fun hca ↦ hca.1 d hcd) fun hac ↦ hac.1 b hab
  · exact (h.total d b).imp (fun hdb ↦ hdb.2 a hab) fun hbd ↦ hbd.1 c hbc
  · by_contra hn
    obtain ⟨h₁, h₂⟩ := not_or.1 hn
    rw [trace_le_iff, not_and_or] at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨c, hac, hbc⟩ | ⟨c, hcb, hca⟩ := h₁ <;>
      obtain ⟨d, hbd, had⟩ | ⟨d, hda, hdb⟩ := h₂
    · exact (hF hac hbd).elim had hbc
    · exact (hS hda hac b).elim hdb hbc
    · exact (hS hcb hbd a).elim hca had
    · exact (hF hcb hda).elim hca hdb

/-- The trace of the converse relation is the dual of the trace. -/
theorem trace_swap_le_iff : (trace (swap φ)).le a b ↔ (trace φ).le b a :=
  and_comm

/-- The trace of a preorder, read as *at least*, is the preorder. -/
theorem trace_le_iff_of_isPreorder (r : E → E → Prop) [IsPreorder E r] :
    (trace r).le a b ↔ r b a :=
  ⟨fun h ↦ h.1 a (refl a), fun h ↦ ⟨fun _ ↦ _root_.trans h, fun _ ↦ (_root_.trans · h)⟩⟩

section StrictWeakOrder

variable [IsOrderConnected E φ]

/-- On a strict weak order, one thing is at most another exactly when it does not exceed it. -/
theorem trace_le_iff_not [Std.Irrefl φ] : (trace φ).le a b ↔ ¬ φ a b :=
  ⟨fun h hab ↦ irrefl b (h.1 b hab), fun h ↦
    ⟨fun c hac ↦ (IsOrderConnected.conn a b c hac).resolve_left h,
      fun c hcb ↦ (IsOrderConnected.conn c a b hcb).resolve_right h⟩⟩

/-- A strict weak order is the strict part of its trace. -/
theorem trace_lt_iff [Std.Asymm φ] : (trace φ).lt a b ↔ φ b a := by
  rw [(trace φ).lt_iff_le_not_ge, trace_le_iff_not, trace_le_iff_not, not_not]
  exact ⟨And.right, fun h ↦ ⟨asymm h, h⟩⟩

/-- The trace of a strict weak order is total. -/
theorem total_trace [Std.Asymm φ] : Std.Total (trace φ).le :=
  ⟨fun a b ↦ (em (φ a b)).symm.imp trace_le_iff_not.2 fun h ↦ trace_le_iff_not.2 (asymm h)⟩

end StrictWeakOrder

section Map

variable [LinearOrder D] {μ : E → D}

/-- The trace of the strict relation read off a map into a linear order is the order of the
map. -/
theorem trace_le_iff_of_lt (h : ∀ a b, φ a b ↔ μ b < μ a) : (trace φ).le a b ↔ μ a ≤ μ b :=
  ⟨fun h' ↦ not_lt.1 fun hlt ↦ lt_irrefl _ ((h b b).1 (h'.1 b ((h a b).2 hlt))), fun hle ↦
    ⟨fun c hac ↦ (h b c).2 (((h a c).1 hac).trans_le hle),
      fun c hcb ↦ (h c a).2 (hle.trans_lt ((h c b).1 hcb))⟩⟩

end Map

/-- The trace of the non-strict relation read off a map into a preorder is the order of the map. -/
theorem trace_le_iff_of_le [Preorder D] {μ : E → D} (h : ∀ a b, φ a b ↔ μ b ≤ μ a) :
    (trace φ).le a b ↔ μ a ≤ μ b :=
  ⟨fun h' ↦ (h b a).1 (h'.1 a ((h a a).2 le_rfl)), fun hle ↦
    ⟨fun c hac ↦ (h b c).2 (((h a c).1 hac).trans hle),
      fun c hcb ↦ (h c a).2 (hle.trans ((h c b).1 hcb))⟩⟩

end Preorder

/-- A relation is a strict weak order exactly when it is read off a map into a linear order, and
the quotient map to the antisymmetrization of its trace is then such a map. -/
theorem asymm_and_isOrderConnected_iff_exists_forall_iff_lt.{u} {E : Type u} {φ : E → E → Prop} :
    Std.Asymm φ ∧ IsOrderConnected E φ ↔
      ∃ (D : Type u) (_ : LinearOrder D) (μ : E → D), ∀ a b, φ a b ↔ μ b < μ a := by
  classical
  refine ⟨fun ⟨_, _⟩ ↦ ?_, ?_⟩
  · let : Preorder E := Preorder.trace φ
    have : Std.Total (α := E) (· ≤ ·) := Preorder.total_trace
    exact ⟨Antisymmetrization E (· ≤ ·), inferInstance, toAntisymmetrization (· ≤ ·),
      fun _ _ ↦ Preorder.trace_lt_iff.symm⟩
  · rintro ⟨D, _, μ, h⟩
    exact ⟨⟨fun a b hab hba ↦ lt_asymm ((h a b).1 hab) ((h b a).1 hba)⟩,
      ⟨fun a b c hac ↦ (lt_or_ge (μ b) (μ a)).imp (h a b).2 fun hle ↦
        (h b c).2 (((h a c).1 hac).trans_le hle)⟩⟩
