module

public import Linglib.Syntax.Projection.Tree
public import Linglib.Core.Data.RoseTree.Context

/-!
# Phrasal locality of conditioning

A trigger may condition the Vocabulary Item of a head only if no phrasal boundary separates
them. In Bobaljik's formulation no maximal projection may intervene, so suppletion of a head by
another is restricted to synthetic formations, in which Merger or head movement has brought the
trigger into the target's complex head. Bobaljik and Harley's refinement lets no phrasal
projection at all intervene, which renders specifiers non-local, so that a head is local only to
the material of its complex head and to its complement; within a complex head the refinement
changes nothing. The boundaries crossed going from the target to the trigger are the nodes that
dominate the target but not the trigger.

A proform stands for a phrase of its category, so it strands one node from another when a phrase
of its category separates them. The refined formulation is the absence of every such phrase: a
trigger may condition a head exactly when no proform strands it from the head.

Embedding a phrase in a larger tree leaves the locality of its heads unchanged when the phrase's
root is phrasal: everything outside the phrase is separated from its heads by that root, and
everything inside is related to them as it was. The embedding is the plugging of the phrase
into a context, which carries its positions along.

## Main definitions

* `DistributedMorphology.MayCondition`, `DistributedMorphology.MayCondition'`: the two
  formulations of locality.
* `DistributedMorphology.Strands`, `DistributedMorphology.Includes`: a proform of a category
  strands one node from another, or includes it.
* `DistributedMorphology.sistersAt`: the sisters of a node.

## Main statements

* `DistributedMorphology.mayCondition'_of_isHeadAt`: within a complex head everything may
  condition everything under the refined formulation.
* `DistributedMorphology.mayCondition'_of_mem_sistersAt`: a sister of a head may condition it.
* `DistributedMorphology.mayCondition'_iff_le`: under the refined formulation a head is conditioned
  from within its lowest phrasal ancestor and from nowhere else.
* `DistributedMorphology.mayCondition_iff_le`: under Bobaljik's formulation a head is conditioned
  from within its lowest maximal projection and from nowhere else.
* `DistributedMorphology.mayCondition'_iff_forall_not_strands`: a trigger may condition a head
  under the refined formulation exactly when no proform strands it from the head.
* `DistributedMorphology.crossed_embed`: the nodes crossed between two nodes of a phrase within a
  context are the nodes crossed in the phrase alone, carried into the context.
* `DistributedMorphology.not_mayCondition'_plug`: nothing outside a phrase may condition a head
  inside it.
* `DistributedMorphology.strands_plug`: a proform strands one node of a phrase from another
  within a context exactly when it does in the phrase alone.

## References

* [bobaljik-2012]
* [bobaljik-harley-2017]
* [harley-2014]
* [van-craenenbroeck-2014]
-/

@[expose] public section

namespace DistributedMorphology

open PhraseStructure PhraseStructure.Tree

variable {C W : Type*}

/-! ### The two formulations -/

/-- The nodes crossed going from `α` to `β`, those that dominate `α` and not `β`. -/
def crossed (α β : GornAddress) : List GornAddress :=
  α.inits.filter fun p ↦ ¬ p ≤ β

theorem mem_crossed {α β p : GornAddress} : p ∈ crossed α β ↔ p ≤ α ∧ ¬ p ≤ β := by
  obtain ⟨p⟩ := p
  simp [crossed, GornAddress.le_def]

/-- The nodes crossed between two nodes below `s` are those crossed between them within the
subtree at `s`. -/
theorem crossed_mul_mul (s α β : GornAddress) :
    crossed (s * α) (s * β) = (crossed α β).map (s * ·) := by
  have h₁ : s.inits.filter (fun p ↦ decide (¬ p ≤ s * β)) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp ↦ by
      simpa using (GornAddress.mem_inits.mp hp).trans (GornAddress.le_mul_right s β)
  have h₂ : (α.inits.filter fun p ↦ decide (¬ p ≤ β)) =
      α.inits.tail.filter fun p ↦ decide (¬ p ≤ β) := by
    rw [GornAddress.inits_eq_cons α]; simp [← bot_eq_one]
  rw [crossed, crossed, GornAddress.inits_mul, List.filter_append, h₁, List.nil_append,
    List.filter_map, h₂]
  congr 2
  funext p
  simp

/-- **Locality, Bobaljik's formulation.** A trigger at `β` may condition the head at `α` when no
maximal projection is crossed going from `α` to `β`. -/
def MayCondition [DecidableEq C] (t : Tree C W) (α β : GornAddress) : Prop :=
  ∀ p ∈ crossed α β, IsHeadAt t p ∨ ¬ IsMaximalCategory (Tree.ProjectsAt t) (Tree.AdjoinsAt t) p

/-- **Locality, the refined formulation.** A trigger at `β` may condition the head at `α` when no
phrasal node at all is crossed going from `α` to `β`. -/
def MayCondition' (t : Tree C W) (α β : GornAddress) : Prop := ∀ p ∈ crossed α β, IsHeadAt t p

instance [DecidableEq C] (t : Tree C W) (α β : GornAddress) : Decidable (MayCondition t α β) :=
  List.decidableBAll _ _

instance (t : Tree C W) (α β : GornAddress) : Decidable (MayCondition' t α β) :=
  List.decidableBAll _ _

theorem MayCondition'.mayCondition [DecidableEq C] {t : Tree C W} {α β : GornAddress}
    (h : MayCondition' t α β) : MayCondition t α β :=
  fun p hp ↦ .inl (h p hp)

theorem mayCondition_iff [DecidableEq C] {t : Tree C W} {α β : GornAddress} :
    MayCondition t α β ↔ ∀ p, p ≤ α → ¬ p ≤ β →
      IsHeadAt t p ∨ ¬ IsMaximalCategory (Tree.ProjectsAt t) (Tree.AdjoinsAt t) p :=
  ⟨fun h p hα hβ ↦ h p (mem_crossed.mpr ⟨hα, hβ⟩),
    fun h p hp ↦ h p (mem_crossed.mp hp).1 (mem_crossed.mp hp).2⟩

theorem mayCondition'_iff {t : Tree C W} {α β : GornAddress} :
    MayCondition' t α β ↔ ∀ p, p ≤ α → ¬ p ≤ β → IsHeadAt t p :=
  ⟨fun h p hα hβ ↦ h p (mem_crossed.mpr ⟨hα, hβ⟩),
    fun h p hp ↦ h p (mem_crossed.mp hp).1 (mem_crossed.mp hp).2⟩

/-- **The refinement changes nothing within a complex head.** Whatever a head-level node
contains may condition anything else it contains. -/
theorem mayCondition'_of_isHeadAt {t : Tree C W} {h α β : GornAddress} (hh : IsHeadAt t h)
    (hα : h ≤ α) (hβ : h ≤ β) : MayCondition' t α β :=
  mayCondition'_iff.mpr fun _ hp hpβ ↦
    (IsForestOrder.le_total_of_le_of_le hp hα).elim (fun hph ↦ absurd (hph.trans hβ) hpβ)
      hh.mono

theorem mayCondition'_parent_of_isHeadAt {t : Tree C W} {h α : GornAddress} (hh : IsHeadAt t h)
    (hα : h ≤ α) : MayCondition' t α h.parent :=
  mayCondition'_iff.mpr fun _ hp hpβ ↦
    (IsForestOrder.le_total_of_le_of_le hp hα).elim
      (fun hph ↦ hph.eq_or_lt.elim (· ▸ hh) fun hlt ↦
        absurd (GornAddress.le_parent_of_lt hlt) hpβ) hh.mono

/-- Under the refined formulation the triggers that may condition a head are the nodes that its
lowest phrasal ancestor dominates. -/
theorem mayCondition'_iff_le {t : Tree C W} {α β m : GornAddress} (hm : m ≤ α)
    (hh : ¬ IsHeadAt t m) (hc : MayCondition' t α m) : MayCondition' t α β ↔ m ≤ β := by
  rw [mayCondition'_iff]
  exact ⟨fun h ↦ by_contra fun hβ ↦ hh (h m hm hβ), fun hmβ p hp hpβ ↦
    hc p (mem_crossed.mpr ⟨hp, fun hpm ↦ hpβ (hpm.trans hmβ)⟩)⟩

/-- Under Bobaljik's formulation the triggers that may condition a head are the nodes that its
lowest maximal projection dominates. -/
theorem mayCondition_iff_le [DecidableEq C] {t : Tree C W} {α β m : GornAddress} (hm : m ≤ α)
    (hh : ¬ IsHeadAt t m) (hx : IsMaximalCategory (Tree.ProjectsAt t) (Tree.AdjoinsAt t) m)
    (hc : MayCondition t α m) : MayCondition t α β ↔ m ≤ β := by
  rw [mayCondition_iff]
  exact ⟨fun h ↦ by_contra fun hβ ↦ (h m hm hβ).elim hh (· hx), fun hmβ p hp hpβ ↦
    hc p (mem_crossed.mpr ⟨hp, fun hpm ↦ hpβ (hpm.trans hmβ)⟩)⟩

/-! ### Pronominal stranding -/

/-- A proform of category `X` may stand for the node at `p` when it is a phrase of category `X`. -/
def Replaceable (X : C) (t : Tree C W) (p : GornAddress) : Prop :=
  ∃ s ∈ t[p]?, ¬ Tree.IsHead s ∧ s.value.cat = X

/-- The sisters of the node at `α`, the other daughters of its mother. A sister is the most local
phrasal trigger: [harley-2014] takes the DP that conditions a suppletive root to be merged as the
root's sister. -/
def sistersAt (t : Tree C W) (α : GornAddress) : Finset GornAddress :=
  if α = ⊥ then ∅ else
    ((Finset.range ((t[α.parent]?.map (·.children.length)).getD 0)).image
      (α.parent * .of ·)).erase α

theorem parent_eq_of_mem_sistersAt {t : Tree C W} {α β : GornAddress} (h : β ∈ sistersAt t α) :
    β.parent = α.parent := by
  unfold sistersAt at h
  split_ifs at h
  · simp at h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase h)
    exact GornAddress.parent_mul_of _ _

/-- A sister of a head may condition it under either formulation: only the head itself dominates
it and not its sister. -/
theorem mayCondition'_of_mem_sistersAt {t : Tree C W} {α β : GornAddress} (hα : IsHeadAt t α)
    (h : β ∈ sistersAt t α) : MayCondition' t α β :=
  mayCondition'_iff.2 fun p hp hpβ ↦ by
    rcases hp.eq_or_lt with rfl | hlt
    · exact hα
    · exact absurd ((GornAddress.le_parent_of_lt hlt).trans
        (parent_eq_of_mem_sistersAt h ▸ β.parent_le)) hpβ

/-- A proform of category `X` strands the node at `β` from the node at `α` when it may stand for a
phrase that contains `α` and not `β`. -/
def Strands (X : C) (t : Tree C W) (α β : GornAddress) : Prop :=
  ∃ p ∈ crossed α β, Replaceable X t p

instance [DecidableEq C] (X : C) (t : Tree C W) (p : GornAddress) : Decidable (Replaceable X t p) :=
  inferInstanceAs (Decidable (∃ s ∈ _, _))

instance [DecidableEq C] (X : C) (t : Tree C W) (α β : GornAddress) :
    Decidable (Strands X t α β) :=
  List.decidableBEx _ _

/-- A proform of category `X` includes the node at `β` with the node at `α` when it may stand for a
phrase that contains both. -/
def Includes (X : C) (t : Tree C W) (α β : GornAddress) : Prop :=
  ∃ p ∈ α.inits, p ≤ β ∧ Replaceable X t p

instance [DecidableEq C] (X : C) (t : Tree C W) (α β : GornAddress) :
    Decidable (Includes X t α β) :=
  List.decidableBEx _ _

theorem strands_iff {X : C} {t : Tree C W} {α β : GornAddress} :
    Strands X t α β ↔ ∃ p, p ≤ α ∧ ¬ p ≤ β ∧ Replaceable X t p := by
  simp only [Strands, mem_crossed, and_assoc]

theorem includes_iff {X : C} {t : Tree C W} {α β : GornAddress} :
    Includes X t α β ↔ ∃ p, p ≤ α ∧ p ≤ β ∧ Replaceable X t p := by
  refine exists_congr fun ⟨p⟩ ↦ and_congr_left fun _ ↦ ?_
  simp [GornAddress.le_def]

theorem includes_comm {X : C} {t : Tree C W} {α β : GornAddress} :
    Includes X t α β ↔ Includes X t β α := by
  simp only [includes_iff, and_left_comm]

/-- A proform that may stand for a phrase containing a node strands or includes every other
node. -/
theorem strands_or_includes_iff {X : C} {t : Tree C W} {α β : GornAddress} :
    Strands X t α β ∨ Includes X t α β ↔ ∃ p, p ≤ α ∧ Replaceable X t p := by
  simp only [strands_iff, includes_iff, ← exists_or, ← and_or_left, ← or_and_right]
  exact exists_congr fun p ↦ and_congr_right fun _ ↦ and_iff_right (em' _)

theorem not_replaceable_of_isHeadAt {X : C} {t : Tree C W} {p : GornAddress} (h : IsHeadAt t p) :
    ¬ Replaceable X t p := by
  rintro ⟨s, hs, hh, -⟩
  exact hh (h s hs)

/-- **Locality is the absence of stranding.** A trigger may condition a head under the refined
formulation exactly when no proform strands it from the head. -/
theorem mayCondition'_iff_forall_not_strands {t : Tree C W} {α β : GornAddress} :
    MayCondition' t α β ↔ ∀ X, ¬ Strands X t α β := by
  refine ⟨fun h X ⟨p, hp, hr⟩ ↦ not_replaceable_of_isHeadAt (h p hp) hr, fun h p hp ↦ ?_⟩
  by_contra hh
  obtain ⟨s, hs, hns⟩ := not_forall₂.mp hh
  exact h s.value.cat ⟨p, hp, s, hs, hns, rfl⟩

/-! ### Embedding -/

section Embedding

variable {t : Tree C W} (c : RoseTree.Context (Tree.Label C W))

/-- A tree plugged into a context that makes a head-level node of it is head-level. -/
theorem _root_.PhraseStructure.Tree.IsHead.of_plug (h : Tree.IsHead (c.plug t)) : t.IsHead :=
  RoseTree.Licensed.of_getElem? h (c.getElem?_plug_path t)

theorem isHeadAt_plug (q : GornAddress) : IsHeadAt (c.plug t) (c.embed q) ↔ IsHeadAt t q := by
  simp only [IsHeadAt, c.getElem?_plug_embed]

/-- No node above a phrase is head-level. -/
theorem not_isHeadAt_plug_of_le (ht : ¬ Tree.IsHead t) {r : GornAddress} (hr : r ≤ c.embed ⊥) :
    ¬ IsHeadAt (c.plug t) r := fun hh ↦ by
  obtain ⟨c₁, c₂, rfl, hs⟩ := RoseTree.Context.exists_getElem?_plug_of_le hr
  exact ht (Tree.IsHead.of_plug c₂ (hh _ (hs t)))

theorem crossed_embed (α β : GornAddress) :
    crossed (c.embed α) (c.embed β) = (crossed α β).map c.embed :=
  crossed_mul_mul _ α β

theorem mayCondition'_plug (α γ : GornAddress) :
    MayCondition' (c.plug t) (c.embed α) (c.embed γ) ↔ MayCondition' t α γ := by
  simp only [MayCondition', crossed_embed, List.forall_mem_map, isHeadAt_plug]

/-- Nothing outside a phrase may condition a head inside it. -/
theorem not_mayCondition'_plug (ht : ¬ Tree.IsHead t) (α : GornAddress) {β : GornAddress}
    (hβ : ¬ c.embed ⊥ ≤ β) : ¬ MayCondition' (c.plug t) (c.embed α) β := fun hm ↦
  not_isHeadAt_plug_of_le c ht le_rfl
    (mayCondition'_iff.mp hm _ (c.embed.monotone bot_le) hβ)

private theorem replaceable_iff {X : C} {t : Tree C W} {p : GornAddress} :
    Replaceable X t p ↔
      t[p]?.map (fun s ↦ (decide (Tree.IsHead s), s.value.cat)) =
        some (false, X) := by
  simp [Replaceable]

private theorem replaceable_plug {X : C} (p : GornAddress) :
    Replaceable X (c.plug t) (c.embed p) ↔ Replaceable X t p := by
  simp [Replaceable]

/-- **Stranding is local to a phrase.** A proform strands one node of a phrase from another
within a context exactly when it does in the phrase alone. -/
theorem strands_plug {X : C} (α β : GornAddress) :
    Strands X (c.plug t) (c.embed α) (c.embed β) ↔ Strands X t α β := by
  simp [Strands, Replaceable, crossed_mul_mul]

theorem Includes.plug {X : C} {α β : GornAddress} (h : Includes X t α β) :
    Includes X (c.plug t) (c.embed α) (c.embed β) := by
  obtain ⟨p, hα, hβ, hr⟩ := includes_iff.mp h
  exact includes_iff.mpr ⟨c.embed p, c.embed.le_iff_le.mpr hα, c.embed.le_iff_le.mpr hβ,
    (replaceable_plug c p).mpr hr⟩

private theorem sig_plug_of_le {t₁ t₂ : Tree C W} (h₁ : ¬ Tree.IsHead t₁)
    (h₂ : ¬ Tree.IsHead t₂) (hv : t₁.value = t₂.value) {r : GornAddress} (hr : r ≤ c.embed ⊥) :
    (c.plug t₁)[r]?.map (fun s ↦ (decide (Tree.IsHead s), s.value.cat)) =
      (c.plug t₂)[r]?.map (fun s ↦ (decide (Tree.IsHead s), s.value.cat)) := by
  obtain ⟨c₁, c₂, rfl, hs⟩ := RoseTree.Context.exists_getElem?_plug_of_le hr
  have e₁ := hs t₁
  have e₂ := hs t₂
  rw [e₁, e₂]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
  refine ⟨decide_eq_decide.mpr (iff_of_false (fun h ↦ h₁ (Tree.IsHead.of_plug c₂ h))
    fun h ↦ h₂ (Tree.IsHead.of_plug c₂ h)), ?_⟩
  cases c₂ with
  | nil => exact congrArg Tree.Label.cat hv
  | cons f c₂ => rfl

/-- Two phrases that agree at their roots and along the way to a node are stranded from alike
within a context. -/
theorem strands_plug_congr {t₁ t₂ : Tree C W} (h₁ : ¬ Tree.IsHead t₁) (h₂ : ¬ Tree.IsHead t₂)
    (hv : t₁.value = t₂.value) {α : GornAddress}
    (hα : ∀ p, p ≤ α → p ≠ ⊥ → t₁[p]? = t₂[p]?) (X : C) (β : GornAddress) :
    Strands X (c.plug t₁) (c.embed α) β ↔ Strands X (c.plug t₂) (c.embed α) β := by
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [replaceable_iff, replaceable_iff]
  rcases RoseTree.Context.le_embed_iff.mp (mem_crossed.mp hr).1 with hr | ⟨p, hp, rfl⟩
  · rw [sig_plug_of_le c h₁ h₂ hv hr]
  · rcases eq_or_ne p ⊥ with rfl | hp0
    · rw [sig_plug_of_le c h₁ h₂ hv le_rfl]
    · simp only [RoseTree.Context.embed_apply, RoseTree.Context.getElem?_plug_mul]
      rw [show t₁[p]? = t₂[p]? from hα p hp hp0]

end Embedding

end DistributedMorphology
