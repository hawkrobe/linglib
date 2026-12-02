module

public import Linglib.Semantics.Degree.Quantifier
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Presupposition.Strawson

/-!
# Superlatives

Heim's absolute superlative holds of `x` when it is in the comparison class and measures above every
other member. Von Fintel makes membership a presupposition: `trivalentSuperlative` is a trivalent
proposition, so that the presupposition rather than the assertion fails when the class shrinks below
`x`, and at a world it is [true exactly of the absolute
superlative](##trivalentSuperlative_eq_true_iff_absoluteSuperlative). The assertion is [the
set-standard comparative over the other members](##trivalentSuperlative_assertion_iff), so [it is
anti-additive in the class](##trivalentSuperlative_assertion_sup), by Hoeksema's
anti-additivity of the set comparative.

## Implementation notes

The comparison class is given at each world, `C : W → Set α`, the transpose of von Fintel's
world-dependent predicate. The degree measure `μ` does not vary with the world; von Fintel's
`ιd P(x)(d)` measures at the world of evaluation.

## References

* [von-fintel-1999]
* [heim-1999]
* [hoeksema-1983]
* [bobaljik-2012]
-/

@[expose] public section

open Set

variable {α D W : Type*}

/-! ### The absolute superlative

*-est* universally quantifies the comparative over a comparison class ([heim-1999]), the
semantic reflex of [bobaljik-2012]'s containment `[[[ADJ] CMPR] SPRL]`. -/

section Absolute
variable {μ : α → D} {C : Set α} {x y : α}

/-- The absolute superlative holds of `x` when `x` is in the comparison class `C` and beats every
other member on the comparative. -/
def AbsoluteSuperlative [LT D] (μ : α → D) (C : Set α) (x : α) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, y ≠ x → μ y < μ x

variable [Preorder D]

theorem absoluteSuperlative_unique (hx : AbsoluteSuperlative μ C x)
    (hy : AbsoluteSuperlative μ C y) : x = y :=
  by_contra fun hne ↦ lt_asymm (hx.2 y hy.1 (Ne.symm hne)) (hy.2 x hx.1 hne)

theorem absoluteSuperlative_isGreatest (h : AbsoluteSuperlative μ C x) :
    IsGreatest (μ '' C) (μ x) :=
  ⟨mem_image_of_mem μ h.1, forall_mem_image.2 fun y hy ↦
    (eq_or_ne y x).elim (fun e ↦ e ▸ le_rfl) fun hne ↦ (h.2 y hy hne).le⟩

end Absolute

/-! ### The presuppositional superlative -/

section Preorder

variable [Preorder D]

open Classical in
/-- *x is the μ-est of C* presupposes that `x` is in the comparison class and asserts that it
measures above every other member of the class ([von-fintel-1999]'s (79)). -/
noncomputable def trivalentSuperlative (μ : α → D) (C : W → Set α) (x : α) : W → Trivalent :=
  Trivalent.condEvent (fun w ↦ x ∈ C w) (fun w ↦ ∀ y ∈ C w, y ≠ x → μ y < μ x)

variable {μ : α → D} {C : W → Set α} {x : α} {w : W}

@[simp] theorem trivalentSuperlative_eq_undefined_iff :
    trivalentSuperlative μ C x w = .undefined ↔ x ∉ C w := by
  simp [trivalentSuperlative]

@[simp] theorem trivalentSuperlative_eq_true_iff :
    trivalentSuperlative μ C x w = .true ↔ x ∈ C w ∧ ∀ y ∈ C w, y ≠ x → μ y < μ x := by
  simp [trivalentSuperlative]

/-- The assertion is the set-standard comparative of `x` against the degrees of the other
members of the class. -/
theorem trivalentSuperlative_assertion_iff {s : Set α} :
    (∀ y ∈ s, y ≠ x → μ y < μ x) ↔ x ∈ μ ⁻¹' strictUpperBounds (μ '' (s \ {x})) := by
  simp only [mem_gtOverSet_iff_subset_Iio, subset_def, mem_Iio, forall_mem_image, mem_sdiff,
    mem_singleton_iff, and_imp]

/-- The assertion is anti-additive in the comparison class, by the anti-additivity of the
set-standard comparative ([hoeksema-1983]). -/
theorem trivalentSuperlative_assertion_sup (μ : α → D) (x : α) (C C' : W → Set α) :
    (fun w ↦ ∀ y ∈ (C ⊔ C') w, y ≠ x → μ y < μ x) =
      (fun w ↦ ∀ y ∈ C w, y ≠ x → μ y < μ x) ⊓ fun w ↦ ∀ y ∈ C' w, y ≠ x → μ y < μ x :=
  funext fun w ↦ propext <| by
    simp only [Pi.inf_apply, inf_Prop_eq, trivalentSuperlative_assertion_iff, Pi.sup_apply,
      union_sdiff_distrib, image_union]
    rw [gtOverSet_union μ (μ '' (C w \ {x})) (μ '' (C' w \ {x}))]
    exact Iff.rfl

end Preorder

/-- At a world the superlative is true exactly when `x` is the absolute superlative of the class
there ([heim-1999]). -/
theorem trivalentSuperlative_eq_true_iff_absoluteSuperlative [LinearOrder D] {μ : α → D}
    {C : W → Set α}
    {x : α} {w : W} : trivalentSuperlative μ C x w = .true ↔ AbsoluteSuperlative μ (C w) x :=
  trivalentSuperlative_eq_true_iff

open Presupposition Trivalent

variable [Preorder D] (μ : α → D) (x : α)

open Classical in
/-- The superlative is Strawson anti-additive in its comparison class. -/
theorem isStrawsonAntiAdditive_trivalentSuperlative :
    IsStrawsonAntiAdditive (trivalentSuperlative (W := W) μ · x) :=
  .of_map_sup (trivalentSuperlative_assertion_sup μ x) fun _ _ ↦ condEvent_kLE

variable {μ x}

/-- *Emma is the tallest girl in her class* does not classically entail its restriction to girls who
have learned the alphabet ([von-fintel-1999]'s (76)). -/
theorem not_antitone_posExt_trivalentSuperlative [Nonempty W] :
    ¬ Antitone fun C : W → Set α ↦ Trivalent.posExt (trivalentSuperlative μ C x) :=
  let ⟨w⟩ := ‹Nonempty W›
  not_antitone_posExt (p := ⊥) (q := fun _ ↦ {x}) (w := w) bot_le (by simp) (by simp)

/-- *Emma is the tallest girl to have learned the alphabet* does not Strawson-entail *Emma is the
tallest girl*, defined and false when a taller girl has not learned it. -/
theorem not_isStrawsonUE_trivalentSuperlative [Nonempty W] {y : α} (hy : y ≠ x)
    (h : ¬ μ y < μ x) : ¬ IsStrawsonUE (trivalentSuperlative (W := W) μ · x) :=
  let ⟨w⟩ := ‹Nonempty W›
  not_isStrawsonUE (p := fun _ ↦ {x}) (q := fun _ ↦ {x, y}) (w := w) (fun _ ↦ by simp) (by simp)
    (by simp [trivalentSuperlative, hy, h])

/-- The superlative is Strawson upward entailing in its comparison class only when `x` measures
above every other individual, whatever the class. -/
theorem isStrawsonUE_trivalentSuperlative_iff [Nonempty W] :
    IsStrawsonUE (trivalentSuperlative (W := W) μ · x) ↔ ∀ y, y ≠ x → μ y < μ x :=
  ⟨fun h _ hy ↦ by_contra fun hlt ↦ not_isStrawsonUE_trivalentSuperlative hy hlt h,
    fun h _ _ hCC' w hC _ ↦ trivalentSuperlative_eq_true_iff.2
      ⟨hCC' w (trivalentSuperlative_eq_true_iff.1 hC).1, fun y _ hy ↦ h y hy⟩⟩
