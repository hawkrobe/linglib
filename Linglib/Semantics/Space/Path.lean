module

public import Linglib.Core.Order.Crossing
public import Linglib.Semantics.Space.Defs

/-!
# The paths of a shape

A *path* is a map `γ : ι → α` from a bounded linear order of positions, and a *region* is a set
`R : Set α`. A shape denotes the set of paths of that shape relative to a region. The
goal-oriented paths are built on the region: a cofinal path enters it, a terminative path enters it
and is inside at its last position only, and an approximative path stays outside and comes nearer
at each position, by a measure `d` of distance. The source-oriented paths are the goal-oriented
paths reversed, and the two route shapes are the paths that cross the region and the paths that
stay in it.

This file defines `Locative.Shape.paths R d s`, the paths of shape `s` relative to `R`. We prove
that a path keeps its shape when it is reparametrized, and we determine the shape of a reversed
path and of a concatenation.

## Main definitions

* `Locative.Shape.paths`: the paths of a shape relative to a region.

## Main results

* `Locative.Shape.exists_mem_paths_iff`: a path that meets a region has some shape if and only
  if the positions it sends into the region form an order-connected set.
* `Locative.Shape.comp_ofDual_mem_paths`: a path traversed the other way has a shape if and
  only if the path has the reversed shape.
* `Locative.Shape.comp_mem_paths_left`: the shape of a path carried along a map of grounds is
  its shape relative to the preimage of the region.
* `Locative.Shape.mem_paths_preimage_bot`: where the region is the locations at no distance
  from the ground, the shape of a path is the shape of the distances along it.
* `Locative.Shape.smash_mem_paths`: if a shape is not bounded, the concatenation of two series
  of that shape has that shape.
* `Locative.Shape.smash_notMem_paths`: if a shape is bounded, the concatenation of two series
  of that shape does not have it.

## Implementation notes

Pantcheva derives a delimited or a non-transitional path from a transitional one by picking an
interval of its positions. Here the three goal-oriented shapes are defined by what such an
interval is: a delimited path enters the region and is inside at one position only, and a
non-transitional one is outside throughout. A route path is a goal path followed by a source
path.

The sources define the approximative shape differently. Pantcheva's path is never at the ground
and is nearer to it at each later position, which is the definition here. Zwarts asks only that
the path end nearer than it starts, which follows, and
Kracht that the distance not increase and not be constant, with no condition on being outside.
Kracht's cofinal mode likewise asks only that the path end inside the region and not be inside
throughout, where the cofinal shape here stays inside once in, as Zwarts's and Pantcheva's do.

## References

* [pantcheva-2011]
* [zwarts-2005]
* [kracht-2002]
-/

@[expose] public section

namespace Locative

open Order OrderDual Set
open scoped SetRel

section Paths

variable {ι κ α β : Type*} [LinearOrder ι] [BoundedOrder ι] [LinearOrder κ] [BoundedOrder κ]
  [Preorder β] (R : Set α) (d : α → β)

/-- The goal-oriented paths with a given transition, relative to `R`: the paths that enter `R`,
those that enter it and are inside at one position only, and those that are outside throughout
and nearer by `d` at each later position, of which they have more than one. -/
def Transition.goalPaths : Transition → Set (ι → α)
  | .transitional => {γ | Enters γ R}
  | .delimited => {γ | Enters γ R ∧ (γ ⁻¹' R).Subsingleton}
  | .nonTransitional => {γ | (∀ i, γ i ∉ R) ∧ StrictAnti (d ∘ γ) ∧ Nontrivial ι}

/-- The paths of a shape relative to the region `R`, `d` measuring distance from it. A source path
is a goal path traversed the other way. -/
def Shape.paths : Shape → Set (ι → α)
  | .goal t => t.goalPaths R d
  | .source t => {γ | γ ∘ ofDual ∈ t.goalPaths R d}
  | .transitive => {γ | Crosses γ R}
  | .prolative => {γ | ∀ i, γ i ∈ R}

namespace Shape

variable {R d} {γ : ι → α} {s t : Shape}

@[simp] theorem mem_paths_cofinal : γ ∈ cofinal.paths R d ↔ Enters γ R := .rfl

@[simp] theorem mem_paths_terminative :
    γ ∈ terminative.paths R d ↔ Enters γ R ∧ (γ ⁻¹' R).Subsingleton := .rfl

@[simp] theorem mem_paths_approximative :
    γ ∈ approximative.paths R d ↔ (∀ i, γ i ∉ R) ∧ StrictAnti (d ∘ γ) ∧ Nontrivial ι := .rfl

@[simp] theorem mem_paths_transitive : γ ∈ transitive.paths R d ↔ Crosses γ R := .rfl
@[simp] theorem mem_paths_prolative : γ ∈ prolative.paths R d ↔ ∀ i, γ i ∈ R := .rfl

omit [LinearOrder ι] [BoundedOrder ι] in
private theorem subsingleton_preimage_comp_ofDual :
    ((γ ∘ ofDual) ⁻¹' R).Subsingleton ↔ (γ ⁻¹' R).Subsingleton :=
  ⟨fun h a ha b hb ↦ toDual.injective (h (x := toDual a) ha (y := toDual b) hb),
    fun h _ ha _ hb ↦ ofDual.injective (h ha hb)⟩

/-- A coinitial path leaves the region. -/
@[simp] theorem mem_paths_coinitial : γ ∈ coinitial.paths R d ↔ Leaves γ R :=
  enters_comp_ofDual

/-- An egressive path leaves the region and is inside it at one position only. -/
@[simp] theorem mem_paths_egressive :
    γ ∈ egressive.paths R d ↔ Leaves γ R ∧ (γ ⁻¹' R).Subsingleton :=
  and_congr enters_comp_ofDual subsingleton_preimage_comp_ofDual

/-- A recessive path is outside the region throughout and farther from it at each later
position. -/
@[simp] theorem mem_paths_recessive :
    γ ∈ recessive.paths R d ↔ (∀ i, γ i ∉ R) ∧ StrictMono (d ∘ γ) ∧ Nontrivial ι :=
  and_congr OrderDual.forall (and_congr (strictAnti_comp_ofDual_iff (f := d ∘ γ)) Iff.rfl)

/-- The condition on a path of each shape, by cases. -/
private def Holds (R : Set α) (d : α → β) (γ : ι → α) : Shape → Prop
  | .goal .transitional => Enters γ R
  | .goal .delimited => Enters γ R ∧ (γ ⁻¹' R).Subsingleton
  | .goal .nonTransitional => (∀ i, γ i ∉ R) ∧ StrictAnti (d ∘ γ) ∧ Nontrivial ι
  | .source .transitional => Leaves γ R
  | .source .delimited => Leaves γ R ∧ (γ ⁻¹' R).Subsingleton
  | .source .nonTransitional => (∀ i, γ i ∉ R) ∧ StrictMono (d ∘ γ) ∧ Nontrivial ι
  | .transitive => Crosses γ R
  | .prolative => ∀ i, γ i ∈ R

private theorem mem_paths_iff : γ ∈ s.paths R d ↔ Holds R d γ s := by
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  exacts [.rfl, .rfl, .rfl, mem_paths_coinitial, mem_paths_egressive, mem_paths_recessive, .rfl,
    .rfl]

theorem ordConnected_of_mem_paths (h : γ ∈ s.paths R d) : (γ ⁻¹' R).OrdConnected := by
  rw [mem_paths_iff] at h
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · exact h.1.ordConnected
  · exact h.1.1.ordConnected
  · rw [show γ ⁻¹' R = ∅ from eq_empty_of_forall_notMem h.1]; exact ordConnected_empty
  · exact h.1.ordConnected
  · exact h.1.1.ordConnected
  · rw [show γ ⁻¹' R = ∅ from eq_empty_of_forall_notMem h.1]; exact ordConnected_empty
  · exact h.1
  · rw [show γ ⁻¹' R = univ from eq_univ_of_forall h]; exact ordConnected_univ

/-- A path that meets `R` has a shape exactly when its positions inside `R` are one stretch. -/
theorem exists_mem_paths_iff (hne : (γ ⁻¹' R).Nonempty) :
    (∃ s : Shape, γ ∈ s.paths R d) ↔ (γ ⁻¹' R).OrdConnected := by
  refine ⟨fun ⟨_, h⟩ ↦ ordConnected_of_mem_paths h, fun h ↦ ?_⟩
  by_cases h₀ : γ ⊥ ∈ R <;> by_cases h₁ : γ ⊤ ∈ R
  · exact ⟨prolative, fun _ ↦ h.out h₀ h₁ ⟨bot_le, le_top⟩⟩
  · exact ⟨coinitial, mem_paths_coinitial.2 (leaves_iff_ordConnected.2 ⟨h, h₀, h₁⟩)⟩
  · exact ⟨cofinal, enters_iff_ordConnected.2 ⟨h, h₀, h₁⟩⟩
  · exact ⟨transitive, h, hne, h₀, h₁⟩

/-- A monotone path that meets an order-connected region has a shape relative to it. -/
theorem exists_mem_paths_of_monotone [Preorder α] (hγ : Monotone γ) (hR : R.OrdConnected)
    (hne : (γ ⁻¹' R).Nonempty) : ∃ s : Shape, γ ∈ s.paths R d :=
  (exists_mem_paths_iff hne).2 (hR.preimage_mono hγ)

/-- The shape of a path carried along a map of grounds is its shape relative to the preimage of
the region. -/
theorem comp_mem_paths_left {α' : Type*} (g : α → α') {R : Set α'} {d : α' → β} :
    g ∘ γ ∈ s.paths R d ↔ γ ∈ s.paths (g ⁻¹' R) (d ∘ g) := by
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _ <;> exact Iff.rfl

/-- Where the region is the locations at no distance from the ground, the shape of a path is the
shape of the distances along it relative to the least distance. -/
theorem mem_paths_preimage_bot [OrderBot β] :
    γ ∈ s.paths (d ⁻¹' {⊥}) d ↔ d ∘ γ ∈ s.paths {⊥} id := by
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _ <;> exact Iff.rfl

private theorem Holds.ends (h : Holds R d γ s) :
    (γ ⊥ ∈ R ↔ s ∈ [coinitial, egressive, prolative]) ∧
      (γ ⊤ ∈ R ↔ s ∈ [cofinal, terminative, prolative]) := by
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · simp [h.2.1, h.2.2]
  · simp [h.1.2.1, h.1.2.2]
  · simp [h.1 ⊥, h.1 ⊤]
  · simp [h.2.1, h.2.2]
  · simp [h.1.2.1, h.1.2.2]
  · simp [h.1 ⊥, h.1 ⊤]
  · simp [h.2.2.1, h.2.2.2]
  · simp [h ⊥, h ⊤]

/-- Two shapes of one path agree in direction and in being bounded, so they differ at most in
delimitation. -/
theorem direction_eq_of_mem_paths (hs : γ ∈ s.paths R d) (ht : γ ∈ t.paths R d) :
    s.direction = t.direction ∧ (s.IsBounded ↔ t.IsBounded) := by
  rw [mem_paths_iff] at hs ht
  have h₀ := hs.ends.1.symm.trans ht.ends.1
  have h₁ := hs.ends.2.symm.trans ht.ends.2
  have outside (hs : Crosses γ R) (ht : ∀ i, γ i ∉ R) : False :=
    hs.2.1.elim fun i hi ↦ ht i hi
  have opposite (ha : StrictAnti (d ∘ γ) ∧ Nontrivial ι) (hr : StrictMono (d ∘ γ)) : False :=
    have := ha.2
    lt_asymm (ha.1 (bot_lt_top (α := ι))) (hr bot_lt_top)
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _ <;>
    rcases t with (_ | _ | _) | (_ | _ | _) | _ | _ <;> first
    | decide
    | (exfalso; revert h₀ h₁; decide)
    | exact (outside hs ht.1).elim
    | exact (outside ht hs.1).elim
    | exact (opposite hs.2 ht.2.1).elim
    | exact (opposite ht.2 hs.2.1).elim

private theorem Holds.comp (h : Holds R d γ s) (e : κ ≃o ι) : Holds R d (γ ∘ e) s := by
  have hpre : (γ ∘ e) ⁻¹' R = e ⁻¹' (γ ⁻¹' R) := rfl
  have enters (h : Enters γ R) : Enters (γ ∘ e) R :=
    ⟨hpre ▸ h.1.preimage e.monotone, by simpa using h.2.1, by simpa using h.2.2⟩
  have leaves (h : Leaves γ R) : Leaves (γ ∘ e) R :=
    ⟨hpre ▸ h.1.preimage e.monotone, by simpa using h.2.1, by simpa using h.2.2⟩
  have single (h : (γ ⁻¹' R).Subsingleton) : ((γ ∘ e) ⁻¹' R).Subsingleton :=
    fun _ ha _ hb ↦ e.injective (h ha hb)
  have nontrivial (h : Nontrivial ι) : Nontrivial κ := e.symm.injective.nontrivial
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · exact enters h
  · exact ⟨enters h.1, single h.2⟩
  · exact ⟨fun k ↦ h.1 (e k), h.2.1.comp_strictMono e.strictMono, nontrivial h.2.2⟩
  · exact leaves h
  · exact ⟨leaves h.1, single h.2⟩
  · exact ⟨fun k ↦ h.1 (e k), h.2.1.comp e.strictMono, nontrivial h.2.2⟩
  · obtain ⟨hc, ⟨i, hi⟩, h₀, h₁⟩ := h
    exact ⟨hpre ▸ hc.preimage_mono e.monotone, ⟨e.symm i, by simpa using hi⟩,
      by simpa using h₀, by simpa using h₁⟩
  · exact fun k ↦ h (e k)

/-- Reparametrizing a path by an order isomorphism keeps its shape. -/
theorem comp_mem_paths (e : κ ≃o ι) : γ ∘ e ∈ s.paths R d ↔ γ ∈ s.paths R d := by
  rw [mem_paths_iff, mem_paths_iff]
  exact ⟨fun h ↦ by simpa [Function.comp_def] using h.comp e.symm, fun h ↦ h.comp e⟩

/-- Traversing a path the other way, on the dual order of positions, reverses its shape. -/
theorem comp_ofDual_mem_paths : γ ∘ ofDual ∈ s.paths R d ↔ γ ∈ s.reverse.paths R d := by
  rw [mem_paths_iff, mem_paths_iff]
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  exacts [enters_comp_ofDual, and_congr enters_comp_ofDual subsingleton_preimage_comp_ofDual,
    and_congr OrderDual.forall (and_congr (strictAnti_comp_ofDual_iff (f := d ∘ γ)) Iff.rfl),
    leaves_comp_ofDual, and_congr leaves_comp_ofDual subsingleton_preimage_comp_ofDual,
    and_congr OrderDual.forall (and_congr (strictMono_comp_ofDual_iff (f := d ∘ γ)) Iff.rfl),
    crosses_comp_ofDual, OrderDual.forall]

end Shape

end Paths

/-! ### The shapes of series -/

namespace Shape

variable {α β : Type*} {r : SetRel α α} {p q : RelSeries r} {R : Set α} [Preorder β]
  {d : α → β} {s : Shape}

/-- Reversing a series reverses its shape. -/
theorem reverse_mem_paths (p : RelSeries r) :
    ⇑p.reverse ∈ s.paths R d ↔ ⇑p ∈ s.reverse.paths R d :=
  (comp_mem_paths (γ := p ∘ OrderDual.ofDual) Fin.revOrderIso.symm).trans comp_ofDual_mem_paths

/-- A path with a shape that starts inside the region never enters it. -/
theorem entries_eq_zero_of_head_mem (h : ⇑p ∈ s.paths R d) (h0 : p.head ∈ R) :
    p.entries R = 0 := by
  rw [mem_paths_iff] at h
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · exact absurd h0 h.2.1
  · exact absurd h0 h.1.2.1
  · exact absurd h0 (h.1 _)
  · exact Leaves.entries_eq h
  · exact h.1.entries_eq
  · exact absurd h0 (h.1 _)
  · exact absurd h0 h.2.2.1
  · exact RelSeries.stepCount_eq_zero_iff.2 fun _ hi ↦ hi.1 (h _)

/-- Concatenation keeps a shape without a transition. -/
theorem smash_mem_paths (hs : ¬ s.IsBounded) (hp : ⇑p ∈ s.paths R d) (hq : ⇑q ∈ s.paths R d)
    (h : p.last = q.head) : ⇑(p.smash q h) ∈ s.paths R d := by
  rw [mem_paths_iff] at hp hq ⊢
  have hne (hne : Nontrivial (Fin (p.length + 1))) : Nontrivial (Fin (p.length + q.length + 1)) :=
    Fin.nontrivial_iff_two_le.2 (by have := Fin.nontrivial_iff_two_le.1 hne; omega)
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · exact absurd (by decide) hs
  · exact absurd (by decide) hs
  · exact ⟨(RelSeries.forall_smash_apply h (P := (· ∉ R))).2 ⟨hp.1, hq.1⟩,
      RelSeries.strictAnti_comp_smash h hp.2.1 hq.2.1, hne hp.2.2⟩
  · exact absurd (by decide) hs
  · exact absurd (by decide) hs
  · exact ⟨(RelSeries.forall_smash_apply h (P := (· ∉ R))).2 ⟨hp.1, hq.1⟩,
      RelSeries.strictMono_comp_smash h hp.2.1 hq.2.1, hne hp.2.2⟩
  · exact absurd (by decide) hs
  · exact (RelSeries.forall_smash_apply h).2 ⟨hp, hq⟩

/-- Concatenation never keeps a shape with a transition: the ends of a cofinal or a coinitial path
lie on opposite sides of `R`, so no two of them concatenate, and a concatenation of two
transitive paths enters `R` twice. -/
theorem smash_notMem_paths (hs : s.IsBounded) (hp : ⇑p ∈ s.paths R d) (hq : ⇑q ∈ s.paths R d)
    (h : p.last = q.head) : ⇑(p.smash q h) ∉ s.paths R d := by
  rw [mem_paths_iff] at hp hq ⊢
  have cofinal (hp : Enters p R) (hq : Enters q R) : False :=
    hq.2.1 (by rw [RelSeries.apply_bot, ← h, ← RelSeries.apply_top]; exact hp.2.2)
  have coinitial (hp : Leaves p R) (hq : Leaves q R) : False :=
    hp.2.2 (by rw [RelSeries.apply_top, h, ← RelSeries.apply_bot]; exact hq.2.1)
  rcases s with (_ | _ | _) | (_ | _ | _) | _ | _
  · exact (cofinal hp hq).elim
  · exact (cofinal hp.1 hq.1).elim
  · exact absurd hs (by decide)
  · exact (coinitial hp hq).elim
  · exact (coinitial hp.1 hq.1).elim
  · exact absurd hs (by decide)
  · intro hr
    have := Crosses.entries_eq hr
    rw [RelSeries.entries_smash, Crosses.entries_eq hp, Crosses.entries_eq hq] at this
    exact absurd this (by decide)
  · exact absurd hs (by decide)

end Shape

end Locative
