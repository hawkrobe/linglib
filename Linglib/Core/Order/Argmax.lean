module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The argmax set of a function on a finset

`Finset.argmax s f` is the finset of elements of `s` at which `f` attains its
maximum over `s`. Mathlib has only the tie-breaking `List.argmax : List α →
Option α`; the set-valued form is the natural companion of `Finset.max'` and
`Finset.exists_max_image`, and the carrier for argmax *correspondences*
(set-valued best responses) in game-theoretic consumers.

[UPSTREAM] candidate: `Mathlib.Data.Finset.Max`.

## Main definitions

* `Finset.argmax s f` — the score-maximal elements of `s`.
* `Finset.argmin s f` — the score-minimal elements of `s`.

## Main statements

* `mem_argmax` — membership characterization (simp normal form).
* `argmax_eq_singleton_iff` — a sole maximizer strictly beats every other element.
* `StrictAntiOn.argmin_eq_singleton` — a strictly antitone score is minimized at the greatest
  element.
* `argmax_nonempty` — nonempty on nonempty input, in a total preorder.
* `argmax_subset_argmax_comp` — a monotone rescaling keeps every maximizer.
* `argmax_comp_strictMono` — invariance under strictly monotone rescaling.
* `argmin_argmin` — minimizing `g` over the minimizers of `f` minimizes `(f, g)`
  lexicographically.

## Implementation notes

As for `List.argmax`, the definition asks only for a preorder with decidable `≤`, not a linear
order, and the existence and uniqueness lemmas ask for totality on top. A score type whose
`LinearOrder` decides `≤` classically, such as `Lex (Fin n → ℕ)`, can then be scored under a
computable `DecidableLE` instance and evaluated by `decide`. In a preorder that is not total,
`argmax` is the set of elements at which `f` is greatest, which can be empty, not the set of
`MaximalFor` elements. The lemmas stated for linear orders take the order's own decidability, so
they do not apply under such a separate instance.
-/

@[expose] public section

namespace Finset

variable {α β γ : Type*} {s : Finset α} {f : α → β} {a : α}

section Preorder

variable [Preorder β] [DecidableLE β]

/-- The elements of `s` at which `f` attains its maximum over `s`. -/
@[to_dual /-- The elements of `s` at which `f` attains its minimum over `s`. -/]
def argmax (s : Finset α) (f : α → β) : Finset α :=
  s.filter fun a ↦ ∀ b ∈ s, f b ≤ f a

@[to_dual (attr := simp)]
theorem mem_argmax : a ∈ s.argmax f ↔ a ∈ s ∧ ∀ b ∈ s, f b ≤ f a :=
  mem_filter

@[to_dual]
theorem argmax_subset : s.argmax f ⊆ s :=
  filter_subset _ _

@[to_dual (attr := simp)]
theorem argmax_empty : (∅ : Finset α).argmax f = ∅ :=
  filter_empty _

@[to_dual /-- A score that is constant on `s` has all of `s` as argmin. -/]
theorem argmax_eq_self_of_forall_le (h : ∀ a ∈ s, ∀ b ∈ s, f b ≤ f a) : s.argmax f = s :=
  filter_true_of_mem h

@[to_dual (attr := simp)]
theorem argmax_const (c : β) : s.argmax (fun _ ↦ c) = s :=
  argmax_eq_self_of_forall_le fun _ _ _ _ ↦ le_rfl

/-- A monotone rescaling of the score keeps every maximizer. -/
@[to_dual /-- A monotone rescaling of the score keeps every minimizer. -/]
theorem argmax_subset_argmax_comp [Preorder γ] [DecidableLE γ] {g : β → γ} (hg : Monotone g) :
    s.argmax f ⊆ s.argmax (g ∘ f) := fun _ ha ↦
  mem_argmax.2 ⟨(mem_argmax.1 ha).1, fun b hb ↦ hg ((mem_argmax.1 ha).2 b hb)⟩

theorem argmin_eq_argmax_of_le_iff [Preorder γ] [DecidableLE γ] {f' : α → γ}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a ≤ f b ↔ f' b ≤ f' a) : s.argmin f = s.argmax f' := by
  ext a; simp only [mem_argmin, mem_argmax]
  exact and_congr_right fun ha ↦ forall₂_congr fun b hb ↦ h a ha b hb

theorem mem_argmax_comp_surjective {α' : Type*} [Fintype α] [Fintype α']
    {e : α → α'} (he : Function.Surjective e) (φ : α' → β) {a : α} :
    a ∈ Finset.univ.argmax (φ ∘ e) ↔ e a ∈ Finset.univ.argmax φ := by
  simp only [mem_argmax, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h b ↦ (he b).elim fun a' hb ↦ hb ▸ h a',
    fun h a' ↦ h (e a')⟩

/-- The argmax is the singleton `{a}` iff `a ∈ s` beats every other element of `s`. -/
@[to_dual /-- The argmin is the singleton `{a}` iff `a ∈ s` beats every other element of `s`. -/]
theorem argmax_eq_singleton_iff : s.argmax f = {a} ↔ a ∈ s ∧ ∀ b ∈ s, b ≠ a → f b < f a := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, h⟩ ↦ ?_⟩
  · have ha := mem_argmax.1 (h ▸ mem_singleton_self a)
    refine ⟨ha.1, fun b hb hba ↦ lt_of_le_not_ge (ha.2 b hb) fun hle ↦ hba ?_⟩
    simpa [h] using mem_argmax.2 ⟨hb, fun c hc ↦ (ha.2 c hc).trans hle⟩
  · ext b
    simp only [mem_argmax, mem_singleton]
    refine ⟨fun ⟨hb, hmax⟩ ↦ by_contra fun hba ↦ (h b hb hba).not_ge (hmax a ha), ?_⟩
    rintro rfl
    exact ⟨ha, fun c hc ↦ (eq_or_ne c b).elim (fun h ↦ h ▸ le_rfl) fun hcb ↦ (h c hc hcb).le⟩

/-- A score strictly antitone on `s` is minimized exactly at the greatest element of `s`. -/
theorem _root_.StrictAntiOn.argmin_eq_singleton [PartialOrder α] (hf : StrictAntiOn f s)
    (ha : IsGreatest (s : Set α) a) : s.argmin f = {a} :=
  argmin_eq_singleton_iff.2 ⟨ha.1, fun _ hb hba ↦ hf hb ha.1 ((ha.2 hb).lt_of_ne hba)⟩

section Total

variable [Std.Total (α := β) (· ≤ ·)]

/-- In a total preorder, a nonempty finset has a maximizer. -/
@[to_dual /-- In a total preorder, a nonempty finset has a minimizer. -/]
theorem argmax_nonempty (hs : s.Nonempty) : (s.argmax f).Nonempty := by
  obtain ⟨a, ha, h⟩ := s.exists_maximalFor f hs
  exact ⟨a, mem_argmax.2 ⟨ha, fun b hb ↦ (total_of (· ≤ ·) (f b) (f a)).elim id (h hb)⟩⟩

@[to_dual]
theorem argmax_eq_empty : s.argmax f = ∅ ↔ s = ∅ :=
  ⟨fun h ↦ by_contra fun hs ↦
    (argmax_nonempty (f := f) (nonempty_iff_ne_empty.2 hs)).ne_empty h, fun h ↦ h ▸ argmax_empty⟩

/-- In a total preorder, the argmax is the set of maximal elements. -/
@[to_dual /-- In a total preorder, the argmin is the set of minimal elements. -/]
theorem mem_argmax_iff_maximalFor : a ∈ s.argmax f ↔ MaximalFor (· ∈ s) f a := by
  simp only [mem_argmax, MaximalFor]
  exact and_congr_right fun _ ↦ forall₂_congr fun b _ ↦
    ⟨fun h _ ↦ h, fun h ↦ (total_of (· ≤ ·) (f b) (f a)).elim id h⟩

end Total

end Preorder

section Lex

variable [PartialOrder β] [DecidableLE β] [Preorder γ] [DecidableLE γ] [DecidableLE (β ×ₗ γ)]

/-- Minimizing `g` over the minimizers of `f` is minimizing the pair `(f, g)`
lexicographically. -/
theorem argmin_argmin (s : Finset α) (f : α → β) (g : α → γ) :
    (s.argmin f).argmin g = s.argmin fun a ↦ toLex (f a, g a) := by
  ext a
  simp only [mem_argmin, Prod.Lex.toLex_le_toLex]
  refine ⟨fun ⟨⟨ha, hf⟩, hg⟩ ↦ ⟨ha, fun b hb ↦ ?_⟩, fun ⟨ha, h⟩ ↦ ?_⟩
  · exact (hf b hb).lt_or_eq.imp_right fun he ↦ ⟨he, hg b ⟨hb, fun c hc ↦ he ▸ hf c hc⟩⟩
  · have hf : ∀ b ∈ s, f a ≤ f b := fun b hb ↦ (h b hb).elim le_of_lt fun h ↦ h.1.le
    exact ⟨⟨ha, hf⟩, fun b hb ↦ (h b hb.1).elim (fun hlt ↦ absurd (hb.2 a ha) hlt.not_ge) (·.2)⟩

end Lex

section OrderedCancelAddCommMonoid

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} {K : Type*} [AddCommMonoid K]
  [PartialOrder K] [IsOrderedCancelAddMonoid K] [DecidableLE K] (s : ∀ i, Finset (κ i))
  (φ : ∀ i, κ i → K) {g : ∀ i, κ i}

theorem mem_argmax_piFinset_sum :
    g ∈ (Fintype.piFinset s).argmax (fun g' ↦ ∑ i, φ i (g' i)) ↔
      ∀ i, g i ∈ (s i).argmax (φ i) := by
  simp only [mem_argmax, Fintype.mem_piFinset]
  refine ⟨fun ⟨hg, h⟩ i ↦ ⟨hg i, fun b hb ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1,
    fun g' hg' ↦ sum_le_sum fun i _ ↦ (h i).2 _ (hg' i)⟩⟩
  have key := h (Function.update g i b) fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hb
    · simpa [hj] using hg j
  simp only [Function.apply_update (fun k y ↦ φ k y)] at key
  rw [sum_update_of_mem (mem_univ i), ← erase_eq,
    ← add_sum_erase _ (fun k ↦ φ k (g k)) (mem_univ i)] at key
  exact le_of_add_le_add_right key

theorem mem_argmin_piFinset_sum :
    g ∈ (Fintype.piFinset s).argmin (fun g' ↦ ∑ i, φ i (g' i)) ↔
      ∀ i, g i ∈ (s i).argmin (φ i) := by
  simp only [mem_argmin, Fintype.mem_piFinset]
  refine ⟨fun ⟨hg, h⟩ i ↦ ⟨hg i, fun b hb ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1,
    fun g' hg' ↦ sum_le_sum fun i _ ↦ (h i).2 _ (hg' i)⟩⟩
  have key := h (Function.update g i b) fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hb
    · simpa [hj] using hg j
  simp only [Function.apply_update (fun k y ↦ φ k y)] at key
  rw [sum_update_of_mem (mem_univ i), ← erase_eq,
    ← add_sum_erase _ (fun k ↦ φ k (g k)) (mem_univ i)] at key
  exact le_of_add_le_add_right key

end OrderedCancelAddCommMonoid

section LinearOrder

variable [LinearOrder β] [LinearOrder γ]

theorem argmax_eq_argmax_of_support [Zero β] {t : Finset α} (hts : t ⊆ s) (hne : t.Nonempty)
    (hpos : ∀ a ∈ t, 0 < f a) (hzero : ∀ a ∈ s, a ∉ t → f a = 0) : s.argmax f = t.argmax f := by
  obtain ⟨a₀, ha₀⟩ := hne
  ext a; simp only [mem_argmax]
  constructor
  · rintro ⟨ha, hmax⟩
    have hat : a ∈ t := by
      by_contra hat
      exact absurd (hmax a₀ (hts ha₀)) (not_le.mpr ((hzero a ha hat).symm ▸ hpos a₀ ha₀))
    exact ⟨hat, fun b hb ↦ hmax b (hts hb)⟩
  · rintro ⟨hat, hmax⟩
    refine ⟨hts hat, fun b hb ↦ ?_⟩
    by_cases hbt : b ∈ t
    · exact hmax b hbt
    · exact (hzero b hb hbt).symm ▸ (hpos a hat).le

/-- The argmax set is invariant under strictly monotone rescaling of the
score — inverse-temperature changes do not move the argmax. -/
theorem argmax_comp_strictMono {g : β → γ} (hg : StrictMono g) :
    s.argmax (g ∘ f) = s.argmax f := by
  ext a
  simp only [mem_argmax, Function.comp_apply, hg.le_iff_le]

theorem mem_argmax_pi_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, Fintype (Y i)] {K : Type*} [AddCommMonoid K]
    [LinearOrder K] [IsOrderedCancelAddMonoid K]
    (φ : ∀ i, Y i → K) {g : ∀ i, Y i} :
    g ∈ Finset.univ.argmax (fun g' : (∀ i, Y i) ↦ ∑ i, φ i (g' i)) ↔
      ∀ i, g i ∈ Finset.univ.argmax (φ i) := by
  simpa [Fintype.piFinset_univ] using mem_argmax_piFinset_sum (fun i ↦ (univ : Finset (Y i))) φ

end LinearOrder

end Finset
