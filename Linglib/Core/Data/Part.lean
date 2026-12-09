/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.PFun

/-!
# Partial values

Supplements to `Mathlib/Data/Part.lean`. The domain and value of `Part.restrict` and `Part.bind`
are `simp` lemmas, so `simp` rewrites under a restriction. Below a defined value lie only
itself and `⊥`, so compatible values are comparable; a partial function `α → Part β` extends
another iff the two agree on its domain (`PFun.le_iff_eqOn_dom`). Two partial values have a meet, defined where both are and they agree,
so partial values form a meet-semilattice with no hypothesis on `α`. Equality and order are
decidable where domains are (`Part.decidableEqOfDom`, `Part.decidableLEOfDom`); a type-level
`DecidableEq (Part α)` cannot be computable, since it would decide every `p` through
`⟨p, fun _ ↦ ()⟩ = Part.some ()`. [UPSTREAM]
-/

@[expose] public section

namespace Part

variable {α : Type*} {p : Prop} {o : Part α} {H : p → o.Dom}

@[simp] theorem restrict_dom : (restrict p o H).Dom ↔ p := .rfl

@[simp] theorem get_restrict (h : p) : (restrict p o H).get h = o.get (H h) := rfl

@[simp] theorem get_bind {β : Type*} {f : Part α} {g : α → Part β} (h : (f.bind g).Dom) :
    (f.bind g).get h = (g (f.get (bind_dom.1 h).fst)).get (bind_dom.1 h).snd :=
  rfl

/-! ### The order -/

section Order

variable {o o' : Part α} {a b : α}

theorem bot_eq_none : (⊥ : Part α) = none := rfl

@[simp] theorem not_bot_dom : ¬(⊥ : Part α).Dom := not_none_dom

@[simp] theorem bot_ne_some : (⊥ : Part α) ≠ some a := none_ne_some a

@[simp] theorem some_ne_bot : some a ≠ (⊥ : Part α) := some_ne_none a

theorem ne_bot_iff_exists : o ≠ ⊥ ↔ ∃ a, o = some a := ne_none_iff

theorem eq_bot_iff_not_dom : o = ⊥ ↔ ¬o.Dom := eq_none_iff'

theorem some_le_iff : some a ≤ o ↔ o = some a :=
  ⟨fun h ↦ eq_some_iff.2 (h _ (mem_some a)), fun h ↦ h ▸ le_rfl⟩

theorem some_le_some : some a ≤ some b ↔ a = b := by
  rw [some_le_iff, some_inj, eq_comm]

theorem Dom.mono (h : o ≤ o') (ho : o.Dom) : o'.Dom :=
  (h _ (get_mem ho)).fst

/-- A partial value below one that is defined only where it is, is equal to it. -/
theorem eq_of_le (h : o ≤ o') (h' : o'.Dom → o.Dom) : o = o' :=
  ext' ⟨Dom.mono h, h'⟩ fun ho _ ↦ mem_unique (h _ (get_mem ho)) (get_mem _)

theorem isMax_of_dom (h : o.Dom) : IsMax o := fun _ ho ↦ (eq_of_le ho fun _ ↦ h).ge

/-- Over a nonempty type the maximal partial values are the defined ones. -/
theorem isMax_iff_dom [Nonempty α] : IsMax o ↔ o.Dom :=
  ⟨fun h ↦ by_contra fun ho ↦ ho <| Dom.mono
    (h fun a ha ↦ absurd ha.fst ho : some (Classical.arbitrary α) ≤ o) trivial, isMax_of_dom⟩

/-- A partial value is covered exactly by the defined values above it: the order has height one. -/
theorem covBy_iff : o ⋖ o' ↔ ¬o.Dom ∧ o'.Dom := by
  refine ⟨fun h ↦ ⟨fun ho ↦ h.1.ne (eq_of_le h.1.le fun _ ↦ ho), ?_⟩, fun ⟨ho, ho'⟩ ↦ ⟨?_, ?_⟩⟩
  · by_contra ho'
    exact h.1.ne (eq_of_le h.1.le fun h' ↦ absurd h' ho')
  · exact lt_of_le_of_ne (fun a ha ↦ absurd ha.fst ho) fun h ↦ ho (h ▸ ho')
  · exact fun c hc hc' ↦ hc'.ne (eq_of_le hc'.le fun _ ↦ by_contra fun hc₀ ↦
      hc.ne (eq_of_le hc.le fun h ↦ absurd h hc₀))

/-- Two partial values are bounded above iff they agree wherever both are defined. -/
theorem bddAbove_pair_iff : BddAbove ({o, o'} : Set (Part α)) ↔ ∀ a ∈ o, ∀ b ∈ o', a = b := by
  refine ⟨fun ⟨u, hu⟩ a ha b hb ↦ mem_unique (hu (.inl rfl) _ ha) (hu (.inr rfl) _ hb),
    fun h ↦ ?_⟩
  by_cases ho : o.Dom
  · refine ⟨o, ?_⟩
    rintro _ (rfl | rfl)
    exacts [le_rfl, fun b hb ↦ h _ (get_mem ho) b hb ▸ get_mem ho]
  · refine ⟨o', ?_⟩
    rintro _ (rfl | rfl)
    exacts [fun a ha ↦ absurd ha.fst ho, le_rfl]

/-- Two optional values, as partial values, are bounded above iff one is absent or they are
equal. -/
theorem bddAbove_pair_coe_iff {a b : Option α} :
    BddAbove ({↑a, ↑b} : Set (Part α)) ↔ a = Option.none ∨ b = Option.none ∨ a = b := by
  rw [bddAbove_pair_iff]
  cases a <;> cases b <;> simp

/-- The meet of two partial values is defined where both are and they agree, and is then their
common value. -/
instance : SemilatticeInf (Part α) where
  inf o o' := ⟨∃ h : o.Dom, ∃ h' : o'.Dom, o.get h = o'.get h', fun h ↦ o.get h.1⟩
  inf_le_left _ _ := fun _ ⟨h, ha⟩ ↦ ⟨h.1, ha⟩
  inf_le_right _ _ := fun _ ⟨h, ha⟩ ↦ ⟨h.2.1, h.2.2 ▸ ha⟩
  le_inf _ _ _ hp hq := fun a ha ↦ by
    obtain ⟨h₁, e₁⟩ := hp a ha
    obtain ⟨h₂, e₂⟩ := hq a ha
    exact ⟨⟨h₁, h₂, e₁.trans e₂.symm⟩, e₁⟩

theorem inf_dom : (o ⊓ o').Dom ↔ ∃ h : o.Dom, ∃ h' : o'.Dom, o.get h = o'.get h' := Iff.rfl

theorem mem_inf : a ∈ o ⊓ o' ↔ a ∈ o ∧ a ∈ o' :=
  ⟨fun ⟨h, ha⟩ ↦ ⟨⟨h.1, ha⟩, ⟨h.2.1, h.2.2 ▸ ha⟩⟩,
    fun ⟨⟨h, ha⟩, ⟨h', ha'⟩⟩ ↦ ⟨⟨h, h', ha.trans ha'.symm⟩, ha⟩⟩

@[simp] theorem some_inf_some_self : some a ⊓ some a = some a := inf_idem _

theorem some_inf_some_of_ne (h : a ≠ b) : some a ⊓ some b = ⊥ :=
  eq_bot_iff_not_dom.2 fun ⟨_, _, e⟩ ↦ h e

end Order

/-! ### Deciding equality and order -/

section Decidable

variable {o o' : Part α}

theorem toOption_inj [Decidable o.Dom] [Decidable o'.Dom] : o.toOption = o'.toOption ↔ o = o' :=
  ⟨fun h ↦ Part.ext fun a ↦ by rw [← mem_toOption, ← mem_toOption, h], fun h ↦ by subst h; congr⟩

theorem ofOption_bijective : Function.Bijective (ofOption : Option α → Part α) :=
  equivOption.symm.bijective

theorem ofOption_injective : Function.Injective (ofOption : Option α → Part α) :=
  ofOption_bijective.injective

theorem ofOption_surjective : Function.Surjective (ofOption : Option α → Part α) :=
  ofOption_bijective.surjective

/-- Partial values with decidable domains are decidably equal. -/
instance decidableEqOfDom [DecidableEq α] (o o' : Part α) [Decidable o.Dom] [Decidable o'.Dom] :
    Decidable (o = o') :=
  decidable_of_iff _ toOption_inj

theorem le_iff_not_dom_or_eq : o ≤ o' ↔ ¬o.Dom ∨ o = o' := by
  refine ⟨fun h ↦ (em o.Dom).symm.imp_right fun ho ↦ Part.ext' ⟨fun _ ↦ dom_iff_mem.2
    ⟨_, h _ (get_mem ho)⟩, fun _ ↦ ho⟩ fun h₁ h₂ ↦ mem_unique (h _ (get_mem h₁)) (get_mem h₂), ?_⟩
  rintro (h | rfl)
  · exact fun a ha ↦ absurd (dom_iff_mem.2 ⟨a, ha⟩) h
  · exact le_rfl

instance decidableLEOfDom [DecidableEq α] (o o' : Part α) [Decidable o.Dom] [Decidable o'.Dom] :
    Decidable (o ≤ o') :=
  decidable_of_iff _ le_iff_not_dom_or_eq.symm

instance decidableLTOfDom [DecidableEq α] (o o' : Part α) [Decidable o.Dom] [Decidable o'.Dom] :
    Decidable (o < o') :=
  decidable_of_iff _ lt_iff_le_not_ge.symm

instance decidableIsMaxOfDom [Nonempty α] (o : Part α) [Decidable o.Dom] : Decidable (IsMax o) :=
  decidable_of_iff _ isMax_iff_dom.symm

instance botDecidable : Decidable (⊥ : Part α).Dom :=
  noneDecidable

instance infDecidable [DecidableEq α] (o o' : Part α) [Decidable o.Dom] [Decidable o'.Dom] :
    Decidable (o ⊓ o').Dom :=
  inferInstanceAs (Decidable (∃ h : o.Dom, ∃ h' : o'.Dom, o.get h = o'.get h'))

theorem bddAbove_pair_iff_get :
    BddAbove ({o, o'} : Set (Part α)) ↔ ∀ h : o.Dom, ∀ h' : o'.Dom, o.get h = o'.get h' :=
  bddAbove_pair_iff.trans ⟨fun h ho ho' ↦ h _ (get_mem ho) _ (get_mem ho'),
    fun h _ ⟨ho, ha⟩ _ ⟨ho', hb⟩ ↦ ha ▸ hb ▸ h ho ho'⟩

instance decidableBddAbovePair [DecidableEq α] (o o' : Part α) [Decidable o.Dom]
    [Decidable o'.Dom] : Decidable (BddAbove ({o, o'} : Set (Part α))) :=
  decidable_of_iff _ bddAbove_pair_iff_get.symm

end Decidable

end Part

/-! ### Families of partial values -/

section Pi

variable {ι : Type*} {β : ι → Type*}

instance Pi.botPartDecidable (i : ι) : Decidable ((⊥ : ∀ i, Part (β i)) i).Dom :=
  Part.noneDecidable

instance Pi.infPartDecidable [∀ i, DecidableEq (β i)] (f g : ∀ i, Part (β i)) (i : ι)
    [Decidable (f i).Dom] [Decidable (g i).Dom] : Decidable ((f ⊓ g) i).Dom :=
  Part.infDecidable _ _

/-- One family extends another iff the two agree wherever the first is defined. -/
theorem Part.pi_le_iff {s t : ∀ i, Part (β i)} : s ≤ t ↔ ∀ i, (s i).Dom → s i = t i :=
  forall_congr' fun _ ↦ Part.le_iff_not_dom_or_eq.trans imp_iff_not_or.symm

/-- A family that extends another has its values wherever it is defined. -/
theorem Part.eq_some_of_pi_le {s t : ∀ i, Part (β i)} (h : s ≤ t) {i : ι} {a : β i}
    (hs : s i = Part.some a) : t i = Part.some a :=
  Part.some_le_iff.1 (hs ▸ h i)

/-- The domain of an updated family is decided from the update and the family at the same index,
so nested updates are decided index by index. -/
instance Function.updatePartDecidable [DecidableEq ι] (f : ∀ i, Part (β i)) (c : ι)
    (x : Part (β c)) (i : ι) [Decidable (f i).Dom] [Decidable x.Dom] :
    Decidable (Function.update f c x i).Dom :=
  if h : i = c then decidable_of_iff x.Dom (by subst h; rw [Function.update_self])
  else decidable_of_iff (f i).Dom (by rw [Function.update_of_ne h])

end Pi

/-! ### Partial functions

A partial function `α →. β` is a family `α → Part β`, ordered pointwise by extension, with domain
`PFun.Dom`. -/

namespace PFun

variable {α β : Type*} {f g : α → Part β}

@[simp] theorem dom_bot : Dom (⊥ : α → Part β) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ↦ Part.not_none_dom (α := β)

theorem dom_mono (h : f ≤ g) : Dom f ⊆ Dom g := fun a ↦ Part.Dom.mono (h a)

/-- One partial function extends another iff they agree on the other's domain. -/
theorem le_iff_eqOn_dom : f ≤ g ↔ Set.EqOn f g (Dom f) :=
  Part.pi_le_iff

theorem eq_of_le_of_dom_subset (h : f ≤ g) (hdom : Dom g ⊆ Dom f) : f = g :=
  funext fun a ↦ Part.eq_of_le (h a) fun ha ↦ hdom ha

@[simp] theorem dom_update_some [DecidableEq α] (f : α → Part β) (a : α) (b : β) :
    Dom (Function.update f a (Part.some b)) = insert a (Dom f) := by
  ext c
  obtain rfl | hc := eq_or_ne c a <;> simp [*]

end PFun
