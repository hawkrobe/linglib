/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.NAry
public import Linglib.Core.Computability.Edge
public import Linglib.Semantics.Alternatives.WithAlternatives

/-!
# Unalternative semantics

In Büring's unalternative semantics the focal targets of a constituent play the part of its focus
value, so a meaning is a `WithAlternatives` whose alternatives are its focal targets. What a
constituent excludes are its unalternatives. A terminal excludes nothing, so it is `focused`. A
branching node excludes whatever is composed from an unalternative of a daughter (Propagation),
and whatever its own restriction on one daughter excludes: a weak restriction excludes narrow
focus on her, and a strong restriction everything else. Default metrical weights put a weak
restriction on the weak daughter, and prosodic reversal a strong restriction on the daughter it
promotes. Focus Reset leaves a constituent only its literal meaning, as `unfeatured` does.

## Main definitions

* `UnalternativeSemantics.narrow`: the targets of narrow focus on one daughter of a node.
* `UnalternativeSemantics.Restriction`, `UnalternativeSemantics.excluded`: the weak and the
  strong restriction, and what each excludes.
* `UnalternativeSemantics.propagated`: the targets a node excludes by Propagation.
* `WithAlternatives.node`: a branching node of unalternative semantics.
* `WithAlternatives.IsComap`: the targets of a meaning are those of another, pulled back along a
  map that sends only the literal meaning to the literal meaning.

## Main results

* `WithAlternatives.alternatives_node`: under a bijective composition, the targets of a node are
  the alternatives of the Roothian composition `map₂` of its daughters, minus what its
  restriction excludes; `WithAlternatives.alternatives_node_mk` is its form under pairing.
* `WithAlternatives.node_flip`: exchanging the daughters of a node exchanges the edge its
  restriction is on.
* `WithAlternatives.wellFormed_node_iff`: a node allows its literal meaning exactly when its
  restriction is weak and both daughters allow theirs, so a strong restriction anywhere below a
  node is against Rooth's containment constraint.
* `WithAlternatives.alternatives_node_left_strong`: the targets of a strong restriction vary the
  promoted daughter among her targets and hold her sister at her literal meaning.
* `WithAlternatives.alternatives_node_left_strong_eq_empty`: a strong restriction over a sister
  that excludes her own literal meaning leaves no target.
* `WithAlternatives.IsComap.node`: a node of comaps is the comap of the node, so whether a
  meaning is a target depends only on which terminals it changes, and the targets of a tree are
  computed on Boolean terminals.
* `WithAlternatives.given_node_left_iff`: a node allows only its literal meaning exactly when its
  restriction is weak, the restricted daughter allows her literal meaning and her sister allows
  nothing else.

## Implementation notes

Büring restricts the alternatives of a constituent to the natural meanings of its type. Here the
alternatives are all values of the type, so a model chooses types of natural meanings, and a node
composes its daughters by a fixed operation `op`. Büring's pointwise combination `⊗` is
`Set.image2 op`, the alternatives of `WithAlternatives.map₂ op`.

There is no type of trees. A tree is a term built from `focused`, `unfeatured` and `node`, and a
statement about every tree is a statement closed under these three, as `IsComap` is. Membership
in the targets of such a term under pairing is decidable when its terminals have decidable
equality.

## References

* [buring-2015]
-/

@[expose] public section

open Set Function

namespace UnalternativeSemantics

/-! ### Targets -/

section Targets

variable {α β γ : Type*} (op : α → β → γ) (a : α) (b : β)

/-- The targets of narrow focus on daughter `e` of a node whose daughters have ordinary values
`a` and `b` vary that daughter and hold her sister at her ordinary value. -/
def narrow : Edge → Set γ
  | .left => image2 op {a}ᶜ {b}
  | .right => image2 op {a} {b}ᶜ

/-- A restriction on a daughter is weak or strong. -/
inductive Restriction
  | weak
  | strong
  deriving DecidableEq, Repr, Fintype

/-- A weak restriction on daughter `e` excludes narrow focus on her, and a strong restriction
excludes every other target. -/
def excluded (e : Edge) : Restriction → Set γ
  | .weak => narrow op a b e
  | .strong => (narrow op a b e)ᶜ

/-- Propagation excludes every target composed from an unalternative of either daughter. -/
def propagated (u : Set α) (v : Set β) : Set γ := image2 op univ v ∪ image2 op u univ

variable {op a b}

@[simp] theorem narrow_left : narrow op a b .left = image2 op {a}ᶜ {b} := rfl

@[simp] theorem narrow_right : narrow op a b .right = image2 op {a} {b}ᶜ := rfl

@[simp] theorem excluded_weak (e : Edge) : excluded op a b e .weak = narrow op a b e := rfl

@[simp] theorem excluded_strong (e : Edge) : excluded op a b e .strong = (narrow op a b e)ᶜ := rfl

theorem narrow_flip (e : Edge) : narrow (flip op) b a e.swap = narrow op a b e := by
  cases e <;> exact image2_swap ..

theorem excluded_flip (e : Edge) (r : Restriction) :
    excluded (flip op) b a e.swap r = excluded op a b e r := by
  cases r <;> simp only [excluded, narrow_flip]

theorem propagated_flip (u : Set α) (v : Set β) :
    propagated (flip op) v u = propagated op u v := by
  rw [propagated, propagated, union_comm, image2_swap (flip op), image2_swap (flip op)]
  rfl

@[simp] theorem mem_narrow_mk_left {p : α × β} :
    p ∈ narrow Prod.mk a b .left ↔ p.1 ≠ a ∧ p.2 = b := by
  rw [narrow_left, image2_mk_eq_prod]
  rfl

@[simp] theorem mem_narrow_mk_right {p : α × β} :
    p ∈ narrow Prod.mk a b .right ↔ p.1 = a ∧ p.2 ≠ b := by
  rw [narrow_right, image2_mk_eq_prod]
  rfl

instance [DecidableEq α] [DecidableEq β] {e : Edge} (p : α × β) :
    Decidable (p ∈ narrow Prod.mk a b e) :=
  match e with
  | .left => decidable_of_iff _ mem_narrow_mk_left.symm
  | .right => decidable_of_iff _ mem_narrow_mk_right.symm

instance [DecidableEq α] [DecidableEq β] {e : Edge} {r : Restriction} (p : α × β) :
    Decidable (p ∈ excluded Prod.mk a b e r) :=
  match r with
  | .weak => inferInstanceAs (Decidable (p ∈ narrow Prod.mk a b e))
  | .strong => inferInstanceAs (Decidable (p ∉ narrow Prod.mk a b e))

theorem notMem_narrow (hop : Injective2 op) (e : Edge) : op a b ∉ narrow op a b e := by
  cases e <;> rintro ⟨x, hx, y, hy, h⟩ <;> obtain ⟨rfl, rfl⟩ := hop h
  exacts [hx rfl, hy rfl]

theorem disjoint_narrow_left_right (hop : Injective2 op) :
    Disjoint (narrow op a b .left) (narrow op a b .right) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, _, rfl, rfl⟩ ⟨_, rfl, y, hy, h⟩
  exact hx (hop h).1.symm

theorem narrow_swap_subset_excluded_strong (hop : Injective2 op) (e : Edge) :
    narrow op a b e.swap ⊆ excluded op a b e .strong := by
  cases e
  exacts [(disjoint_narrow_left_right hop).subset_compl_left,
    (disjoint_narrow_left_right hop).subset_compl_right]

theorem compl_propagated (hop : Bijective (uncurry op)) (u : Set α) (v : Set β) :
    (propagated op u v)ᶜ = image2 op uᶜ vᶜ := by
  have : univ ×ˢ v ∪ u ×ˢ univ = (uᶜ ×ˢ vᶜ)ᶜ := by
    rw [compl_prod_eq_union, compl_compl, compl_compl, union_comm]
  rw [propagated, ← image_uncurry_prod, ← image_uncurry_prod, ← image_union, this,
    image_compl_eq hop, compl_compl, image_uncurry_prod]

end Targets

end UnalternativeSemantics

/-! ### Nodes -/

namespace WithAlternatives

open UnalternativeSemantics

variable {α β γ : Type*} {op : α → β → γ} {e : Edge} {r : Restriction}
  {d₁ : WithAlternatives α} {d₂ : WithAlternatives β}

/-- A branching node of unalternative semantics composes its daughters by `op`, and its targets
are those that neither Propagation nor its restriction `r` on daughter `e` excludes. -/
def node (op : α → β → γ) (e : Edge) (r : Restriction) (d₁ : WithAlternatives α)
    (d₂ : WithAlternatives β) : WithAlternatives γ where
  ordinary := op d₁.ordinary d₂.ordinary
  alternatives := (propagated op d₁.alternativesᶜ d₂.alternativesᶜ ∪
    excluded op d₁.ordinary d₂.ordinary e r)ᶜ

@[simp] theorem ordinary_node : (node op e r d₁ d₂).ordinary = op d₁.ordinary d₂.ordinary := rfl

/-- Exchanging the daughters of a node exchanges the edge its restriction is on. -/
theorem node_flip : node (flip op) e.swap r d₂ d₁ = node op e r d₁ d₂ := by
  simp only [node, propagated_flip, excluded_flip]
  rfl

theorem compl_alternatives_node :
    (node op e r d₁ d₂).alternativesᶜ = propagated op d₁.alternativesᶜ d₂.alternativesᶜ ∪
      excluded op d₁.ordinary d₂.ordinary e r :=
  compl_compl _

/-- Under a bijective composition, the targets of a node are the alternatives of the Roothian
composition of its daughters, less what the node's restriction excludes. -/
theorem alternatives_node (hop : Bijective (uncurry op)) :
    (node op e r d₁ d₂).alternatives =
      (map₂ op d₁ d₂).alternatives \ excluded op d₁.ordinary d₂.ordinary e r := by
  rw [alternatives_map₂, node, compl_union, compl_propagated hop, compl_compl, compl_compl,
    sdiff_eq]

/-- With pairing as composition, the targets of a node are the pairs of its daughters' targets
that its restriction does not exclude. -/
theorem alternatives_node_mk {d₁ : WithAlternatives α} {d₂ : WithAlternatives β} :
    (node Prod.mk e r d₁ d₂).alternatives =
      d₁.alternatives ×ˢ d₂.alternatives \ excluded Prod.mk d₁.ordinary d₂.ordinary e r := by
  rw [alternatives_node (op := Prod.mk) Function.bijective_id, alternatives_map₂,
    image2_mk_eq_prod]

theorem alternatives_node_weak_union_strong :
    (node op e .weak d₁ d₂).alternatives ∪ (node op e .strong d₁ d₂).alternatives =
      (propagated op d₁.alternativesᶜ d₂.alternativesᶜ)ᶜ := by
  simp only [node, excluded_weak, excluded_strong, compl_union, compl_compl,
    ← inter_union_distrib_left, compl_union_self, inter_univ]

theorem disjoint_alternatives_node_weak_strong :
    Disjoint (node op e .weak d₁ d₂).alternatives (node op e .strong d₁ d₂).alternatives := by
  simp only [node, excluded_weak, excluded_strong, compl_union, compl_compl]
  exact disjoint_compl_left.mono inter_subset_right inter_subset_right

/-- A weak restriction on a daughter excludes narrow focus on her. -/
theorem disjoint_alternatives_node_weak_narrow :
    Disjoint (node op e .weak d₁ d₂).alternatives (narrow op d₁.ordinary d₂.ordinary e) :=
  disjoint_compl_left.mono_left (compl_subset_compl.2 subset_union_right)

theorem WellFormed.node_weak (hop : Injective2 op) (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed) :
    (node op e .weak d₁ d₂).WellFormed := by
  simp only [WellFormed, node, propagated, excluded_weak, mem_compl_iff, mem_union, not_or]
  refine ⟨⟨?_, ?_⟩, notMem_narrow hop e⟩
  · rintro ⟨x, -, y, hy, h⟩
    exact hy (by rwa [(hop h).2])
  · rintro ⟨x, hx, y, -, h⟩
    exact hx (by rwa [(hop h).1])

/-- A strong restriction excludes the literal meaning of its node. -/
theorem not_wellFormed_node_strong (hop : Injective2 op) :
    ¬ (node op e .strong d₁ d₂).WellFormed :=
  fun h ↦ h (.inr (notMem_narrow hop e))

theorem WellFormed.of_node (h : (node op e r d₁ d₂).WellFormed) :
    d₁.WellFormed ∧ d₂.WellFormed := by
  simp only [WellFormed, node, propagated, mem_compl_iff, mem_union, not_or] at h
  exact ⟨of_not_not fun h₁ ↦ h.1.2 (mem_image2_of_mem h₁ (mem_univ _)),
    of_not_not fun h₂ ↦ h.1.1 (mem_image2_of_mem (mem_univ _) h₂)⟩

/-- A node allows its literal meaning exactly when its restriction is weak and both daughters
allow theirs. -/
theorem wellFormed_node_iff (hop : Injective2 op) :
    (node op e r d₁ d₂).WellFormed ↔ r = .weak ∧ d₁.WellFormed ∧ d₂.WellFormed := by
  refine ⟨fun h ↦ ⟨?_, h.of_node⟩, ?_⟩
  · cases r
    exacts [rfl, (not_wellFormed_node_strong hop h).elim]
  · rintro ⟨rfl, h₁, h₂⟩
    exact .node_weak hop h₁ h₂

/-! ### Strong restrictions -/

/-- The targets of a strong restriction on the left daughter vary her among her targets other
than her literal meaning, and hold her sister at her literal meaning if she allows it. -/
theorem alternatives_node_left_strong (hop : Injective2 op) :
    (node op .left .strong d₁ d₂).alternatives =
      image2 op (d₁.alternatives \ {d₁.ordinary}) (d₂.alternatives ∩ {d₂.ordinary}) := by
  ext t
  simp only [node, propagated, excluded_strong, narrow_left, compl_union, compl_compl,
    mem_inter_iff, mem_compl_iff, mem_image2, mem_univ, true_and, mem_singleton_iff, mem_sdiff,
    exists_eq_left]
  constructor
  · rintro ⟨⟨h₂, h₁⟩, x, hx, rfl⟩
    exact ⟨x, ⟨of_not_not fun h ↦ h₁ ⟨x, h, _, rfl⟩, hx⟩, _,
      ⟨of_not_not fun h ↦ h₂ ⟨x, _, h, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxa⟩, y, ⟨hy, rfl⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, x, hxa, rfl⟩
    · rintro ⟨x', y', hy', h⟩
      exact hy' ((hop h).2 ▸ hy)
    · rintro ⟨x', hx', y', h⟩
      exact hx' ((hop h).1 ▸ hx)

theorem alternatives_node_right_strong (hop : Injective2 op) :
    (node op .right .strong d₁ d₂).alternatives =
      image2 op (d₁.alternatives ∩ {d₁.ordinary}) (d₂.alternatives \ {d₂.ordinary}) := by
  rw [← node_flip, Edge.swap_right,
    alternatives_node_left_strong (op := flip op) fun _ _ _ _ h ↦ (hop h).symm]
  exact (image2_swap op _ _).symm

/-- A strong restriction on the left daughter leaves no target when her sister excludes her own
literal meaning. -/
theorem alternatives_node_left_strong_eq_empty (h : ¬ d₂.WellFormed) :
    (node op .left .strong d₁ d₂).alternatives = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht ↦ ?_
  simp only [node, excluded_strong, mem_compl_iff, mem_union, not_or, not_not] at ht
  obtain ⟨hp, x, -, y, rfl, rfl⟩ := ht
  exact hp (.inl (mem_image2_of_mem (mem_univ x) h))

theorem alternatives_node_right_strong_eq_empty (h : ¬ d₁.WellFormed) :
    (node op .right .strong d₁ d₂).alternatives = ∅ := by
  rw [← node_flip]
  exact alternatives_node_left_strong_eq_empty h

/-! ### Nodes with only their literal meaning -/

/-- A node with a restriction on its left daughter allows only its literal meaning exactly when
the restriction is weak, the left daughter allows her literal meaning and her sister allows
nothing else. -/
theorem given_node_left_iff (hop : Bijective (uncurry op)) :
    (node op .left r d₁ d₂).Given (op d₁.ordinary d₂.ordinary) ↔
      r = .weak ∧ d₁.WellFormed ∧ d₂.Given d₂.ordinary := by
  have hinj : Injective2 op := fun _ _ _ _ h ↦ Prod.mk.inj (hop.1 h)
  constructor
  · intro h
    obtain ⟨rfl, h₁, h₂⟩ := (wellFormed_node_iff hinj).1 ((Set.ext_iff.1 h _).2 rfl)
    refine ⟨rfl, h₁, Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 h₂)⟩
    have : op d₁.ordinary y ∈ (node op .left .weak d₁ d₂).alternatives := by
      rw [alternatives_node hop, alternatives_map₂]
      refine ⟨mem_image2_of_mem h₁ hy, ?_⟩
      rintro ⟨x, hx, _, rfl, h'⟩
      exact hx (hinj h').1
    rw [h] at this
    exact (hinj this).2
  · rintro ⟨rfl, h₁, h₂⟩
    rw [Given, alternatives_node hop, alternatives_map₂, h₂]
    ext t
    simp only [mem_sdiff, mem_image2, mem_singleton_iff, exists_eq_left, excluded_weak,
      narrow_left, mem_compl_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      by_contra hne
      exact h ⟨x, fun hxa ↦ hne (hxa ▸ rfl), rfl⟩
    · rintro rfl
      exact ⟨⟨_, h₁, rfl⟩, fun ⟨x, hx, h'⟩ ↦ hx (hinj h').1⟩

theorem given_node_right_iff (hop : Bijective (uncurry op)) :
    (node op .right r d₁ d₂).Given (op d₁.ordinary d₂.ordinary) ↔
      r = .weak ∧ d₁.Given d₁.ordinary ∧ d₂.WellFormed := by
  rw [← node_flip, and_comm (a := d₁.Given _)]
  exact given_node_left_iff (op := flip op) (hop.comp Prod.swap_bijective)

/-! ### Comaps -/

section IsComap

variable {α' β' : Type*} {f : α → α'} {g : β → β'} {a : α} {d : WithAlternatives α}
  {d' : WithAlternatives α'} {d₁' : WithAlternatives α'} {d₂' : WithAlternatives β'}

/-- A meaning `d` is the comap of `d'` along `f` when `f` sends the literal meaning of `d`, and
nothing else, to that of `d'`, and the targets of `d` are the values `f` sends to targets of
`d'`. -/
structure IsComap (f : α → α') (d : WithAlternatives α) (d' : WithAlternatives α') : Prop where
  /-- Only the literal meaning is sent to the literal meaning. -/
  apply_eq_ordinary_iff (x : α) : f x = d'.ordinary ↔ x = d.ordinary
  /-- The targets are the values sent to targets. -/
  alternatives_eq : d.alternatives = f ⁻¹' d'.alternatives

namespace IsComap

theorem apply_ordinary (h : IsComap f d d') : f d.ordinary = d'.ordinary :=
  (h.apply_eq_ordinary_iff _).2 rfl

theorem mem_alternatives_iff (h : IsComap f d d') {x : α} :
    x ∈ d.alternatives ↔ f x ∈ d'.alternatives := by
  rw [h.alternatives_eq, mem_preimage]

protected theorem focused {b : α'} (hf : ∀ x, f x = b ↔ x = a) :
    IsComap f (focused a) (focused b) :=
  ⟨hf, rfl⟩

protected theorem unfeatured {b : α'} (hf : ∀ x, f x = b ↔ x = a) :
    IsComap f (unfeatured a) (unfeatured b) :=
  ⟨hf, Set.ext fun x ↦ (hf x).symm⟩

/-- A node of comaps is the comap of the node. -/
protected theorem node (h₁ : IsComap f d₁ d₁') (h₂ : IsComap g d₂ d₂') :
    IsComap (Prod.map f g) (node Prod.mk e r d₁ d₂) (node Prod.mk e r d₁' d₂') where
  apply_eq_ordinary_iff := fun ⟨x, y⟩ ↦ by
    simp [h₁.apply_eq_ordinary_iff, h₂.apply_eq_ordinary_iff]
  alternatives_eq := by
    ext ⟨x, y⟩
    cases e <;> cases r <;>
      simp [alternatives_node_mk, h₁.mem_alternatives_iff, h₂.mem_alternatives_iff,
        h₁.apply_eq_ordinary_iff, h₂.apply_eq_ordinary_iff, eq_comm (a := d₁.ordinary),
        eq_comm (a := d₂.ordinary), eq_comm (a := d₁'.ordinary), eq_comm (a := d₂'.ordinary)]

end IsComap

end IsComap

/-! ### Decidability -/

instance {a : α} : DecidablePred (· ∈ (focused a).alternatives) := fun _ ↦ isTrue trivial

instance [DecidableEq α] {a : α} : DecidablePred (· ∈ (unfeatured a).alternatives) :=
  fun x ↦ decidable_of_iff (x = a) Iff.rfl

instance [DecidableEq α] [DecidableEq β] [DecidablePred (· ∈ d₁.alternatives)]
    [DecidablePred (· ∈ d₂.alternatives)] :
    DecidablePred (· ∈ (node Prod.mk e r d₁ d₂).alternatives) := fun p ↦
  decidable_of_iff (p.1 ∈ d₁.alternatives ∧ p.2 ∈ d₂.alternatives ∧
    p ∉ excluded Prod.mk d₁.ordinary d₂.ordinary e r) (by
      simp only [alternatives_node_mk, mem_sdiff, mem_prod, and_assoc])

end WithAlternatives
