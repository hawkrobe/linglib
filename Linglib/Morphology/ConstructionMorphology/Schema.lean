/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.Fintype.Order
public import Linglib.Core.Data.Part
public import Linglib.Core.Order.BoundedComplete
public import Mathlib.Order.Lattice

/-!
# Constructional schemas

This file defines the schemas of Construction Morphology and Relational Morphology, which are
lexical entries with variables. A schema assigns each slot a value in a partial order with a
bottom `⊥`. A slot above `⊥` is a constant and a slot at `⊥` is a variable, open if the schema
marks it and closed otherwise. An item instantiates a schema if it lies above the schema's
description at every slot.

Unification is the partial join of descriptions and Structural Intersection is their meet. The
instances of a successful unification are
[the common instances of its arguments](##instantiates_iff_of_isLUB), and the intersection
of two items [instantiates exactly the schemas that both instantiate](##instantiates_inf_iff). Among
descriptions over the same slots it is their least general generalization in Plotkin's sense,
which Jackendoff and Audring compare to Albright and Hayes's minimal generalization. It does not
recover coindexation: the intersection of $aa$ and $bb$ is two unrelated variables, where
Plotkin's generalization is one variable twice. Coindexation is stated by
`ConstructionMorphology.Pattern`, whose meet is that generalization.

Over a lexicon of stored items, a schema relates the stored items that instantiate it and
generates the instances whose closed variables take fillers attested among those stored items, so
it [relates exactly the stored items it generates](##relates_iff_mem_and_generates). A schema is
productive if it has no closed variable, which holds exactly when
[it generates its own description over the empty lexicon](##isProductive_iff_generates_empty).

## Main definitions

* `Schema`: A schema is a slot-indexed description with a set of variables marked open.
* `Schema.Instantiates`: An item lies above a schema's description at every slot.
* `Schema.Relates`: A schema relates a stored item that instantiates it.
* `Schema.Generates`: A schema generates an instance whose closed variables take attested fillers.
* `Schema.IsProductive`: A schema has no closed variable.
* `Instantiation`: Two items agree except at some slots, where the second is strictly above.
* `Contrast`: Two items agree except at some slots, where they are incompatible.

## Implementation notes

Openness is marked on variables rather than on a schema as a whole, following Jackendoff and
Audring. Only a variable can be marked open, so a schema is determined by its description and its
open variables. The items a schema generates form
[a product of slotwise filler sets](##generates_iff_mem_pi), so a schema with two closed variables
generates unstored combinations of attested fillers. The toponym and idiom schemas that motivate
closed variables have one each.

## References

* [jackendoff-audring-2020]
* [culicover-jackendoff-2012]
* [booij-2010]
* [booij-2010-compass]
* [plotkin-1970]
* [albright-hayes-2003]
-/

@[expose] public section

namespace ConstructionMorphology

variable {V P Q α : Type*}

/-- A schema is a slot-indexed description `body` together with a set `opens` of variables marked
open, where a slot at `⊥` is a variable and a slot above `⊥` is a constant. -/
@[ext]
structure Schema (V α : Type*) [Bot α] where
  /-- The slot-indexed description. -/
  body : V → α
  /-- The variables marked open. -/
  opens : Set V
  /-- Only variables are marked open. -/
  opens_subset : opens ⊆ {v | body v = ⊥}

namespace Schema

/-! ### Variables, constructors and pullback -/

section Bot
variable [Bot α] {s : Schema V α} {v : V}

/-- The variables of `s` are its slots at `⊥`. -/
def vars (s : Schema V α) : Set V := {v | s.body v = ⊥}

/-- The closed variables of `s` are its variables not marked open. -/
def closed (s : Schema V α) : Set V := s.vars \ s.opens

@[simp] theorem mem_vars : v ∈ s.vars ↔ s.body v = ⊥ := Iff.rfl

@[simp] theorem mem_closed : v ∈ s.closed ↔ s.body v = ⊥ ∧ v ∉ s.opens := Iff.rfl

/-- The schema with description `body` and every variable open. -/
def productive (body : V → α) : Schema V α := ⟨body, {v | body v = ⊥}, subset_rfl⟩

/-- The schema with description `body` and every variable closed. -/
def nonproductive (body : V → α) : Schema V α := ⟨body, ∅, Set.empty_subset _⟩

@[simp] theorem productive_body (body : V → α) : (productive body).body = body := rfl

@[simp] theorem productive_opens (body : V → α) :
    (productive body).opens = {v | body v = ⊥} :=
  rfl

@[simp] theorem nonproductive_body (body : V → α) : (nonproductive body).body = body := rfl

@[simp] theorem nonproductive_opens (body : V → α) : (nonproductive body).opens = ∅ := rfl

@[simp] theorem closed_productive (body : V → α) : (productive body).closed = ∅ :=
  Set.sdiff_self

@[simp] theorem closed_nonproductive (body : V → α) :
    (nonproductive body).closed = {v | body v = ⊥} :=
  Set.sdiff_empty

/-- Pull back the schema `s` along the subscripting `pos`, forgetting which positions are
coindexed. -/
def comap (s : Schema V α) (pos : P → V) : Schema P α :=
  ⟨s.body ∘ pos, pos ⁻¹' s.opens, fun _ hp ↦ s.opens_subset hp⟩

@[simp] theorem comap_body (s : Schema V α) (pos : P → V) :
    (s.comap pos).body = s.body ∘ pos :=
  rfl

@[simp] theorem comap_opens (s : Schema V α) (pos : P → V) :
    (s.comap pos).opens = pos ⁻¹' s.opens :=
  rfl

@[simp] theorem comap_id (s : Schema V α) : s.comap id = s := rfl

theorem comap_comp (s : Schema V α) (pos : P → V) (σ : Q → P) :
    (s.comap pos).comap σ = s.comap (pos ∘ σ) :=
  rfl

@[simp] theorem closed_comap (s : Schema V α) (pos : P → V) :
    (s.comap pos).closed = pos ⁻¹' s.closed :=
  rfl

@[simp] theorem comap_productive (body : V → α) (pos : P → V) :
    (productive body).comap pos = productive (body ∘ pos) :=
  rfl

/-- A schema is productive if it has no closed variable. -/
def IsProductive (s : Schema V α) : Prop := s.closed = ∅

theorem isProductive_iff_opens_eq : s.IsProductive ↔ s.opens = s.vars :=
  Set.sdiff_eq_empty.trans ⟨fun h ↦ s.opens_subset.antisymm h, fun h ↦ h.ge⟩

theorem isProductive_productive (body : V → α) : (productive body).IsProductive :=
  closed_productive body

end Bot

/-! ### Instantiation -/

section PartialOrder
variable [PartialOrder α] [OrderBot α] {s t : Schema V α} {w w₁ w₂ : V → α}

/-- An item `w` instantiates the schema `s` if `w` lies above the description of `s` at every
slot. -/
def Instantiates (s : Schema V α) (w : V → α) : Prop := s.body ≤ w

theorem instantiates_iff : s.Instantiates w ↔ s.body ≤ w := Iff.rfl

instance decidableInstantiates (s : Schema V α) (w : V → α) [Decidable (s.body ≤ w)] :
    Decidable (s.Instantiates w) :=
  ‹_›

theorem instantiates_body (s : Schema V α) : s.Instantiates s.body := le_rfl

theorem Instantiates.trans_le (h : s.Instantiates w₁) (hw : w₁ ≤ w₂) :
    s.Instantiates w₂ :=
  h.trans hw

theorem instantiates_iff_eq_of_forall_isMax (h : ∀ v, IsMax (s.body v)) :
    s.Instantiates w ↔ w = s.body :=
  ⟨fun hw ↦ funext fun v ↦ le_antisymm (h v (hw v)) (hw v), fun hw ↦ hw ▸ le_rfl⟩

theorem body_le_body_iff :
    t.body ≤ s.body ↔ ∀ ⦃w⦄, s.Instantiates w → t.Instantiates w :=
  ⟨fun h _ hw ↦ h.trans hw, fun h ↦ h s.instantiates_body⟩

end PartialOrder

/-! ### Unification and Structural Intersection -/

section Unify
variable [PartialOrder α] [OrderBot α] {s t u : Schema V α} {w : V → α}

/-- An item instantiates a schema exactly when it is its own unification with the
description. -/
theorem instantiates_iff_isLUB : s.Instantiates w ↔ IsLUB {s.body, w} w :=
  ⟨fun h ↦ isLUB_pair_iff_forall_le.2 ⟨h, le_rfl, fun _ _ hw ↦ hw⟩,
    fun h ↦ (isLUB_pair_iff_forall_le.1 h).1⟩

/-- The instances of the unification of two descriptions are their common instances. -/
theorem instantiates_iff_of_isLUB (h : IsLUB {s.body, t.body} u.body) :
    u.Instantiates w ↔ s.Instantiates w ∧ t.Instantiates w :=
  (isLUB_le_iff h).trans mem_upperBounds_pair

end Unify

/-- The Structural Intersection of two items instantiates exactly the schemas that both
instantiate. -/
theorem instantiates_inf_iff [SemilatticeInf α] [OrderBot α] {s : Schema V α} {w₁ w₂ : V → α} :
    s.Instantiates (w₁ ⊓ w₂) ↔ s.Instantiates w₁ ∧ s.Instantiates w₂ :=
  le_inf_iff

/-! ### The generality order of a family -/

section Generality
variable {ι : Type*} [PartialOrder α] [OrderBot α]

/-- The generality order on a family of schemas with distinct descriptions, in which `i ≤ j` when
the description of `j` lies below that of `i`. -/
abbrev generalityOrder (family : ι → Schema V α)
    (hinj : Function.Injective fun i ↦ (family i).body) : PartialOrder ι :=
  PartialOrder.lift (fun i ↦ OrderDual.toDual (family i).body)
    (OrderDual.toDual.injective.comp hinj)

/-- The generality order is decidable when the order on descriptions is. -/
abbrev decidableLEGeneralityOrder [DecidableLE (V → α)] (family : ι → Schema V α)
    (hinj : Function.Injective fun i ↦ (family i).body) :
    @DecidableLE ι (generalityOrder family hinj).toLE :=
  fun i j ↦ inferInstanceAs (Decidable ((family j).body ≤ (family i).body))

end Generality

/-! ### The relational and the generative role -/

section Roles
variable [PartialOrder α] [OrderBot α] {s : Schema V α} {w : V → α} {Λ Λ' : Set (V → α)}
  {v : V}

/-- A schema `s` relates `w` over the lexicon `Λ` if `w` is stored in `Λ` and instantiates `s`. -/
def Relates (s : Schema V α) (Λ : Set (V → α)) (w : V → α) : Prop :=
  w ∈ Λ ∧ s.Instantiates w

theorem Relates.instantiates (h : s.Relates Λ w) : s.Instantiates w := h.2

theorem Relates.mono (h : Λ ⊆ Λ') (hw : s.Relates Λ w) : s.Relates Λ' w := ⟨h hw.1, hw.2⟩

theorem Instantiates.relates_insert (h : s.Instantiates w) : s.Relates (insert w Λ) w :=
  ⟨Set.mem_insert _ _, h⟩

/-- The fillers attested at slot `v` are the values that the stored instances of `s` take at
`v`. -/
def attested (s : Schema V α) (Λ : Set (V → α)) (v : V) : Set α :=
  (· v) '' {w | s.Relates Λ w}

@[simp]
theorem mem_attested {a : α} : a ∈ s.attested Λ v ↔ ∃ w, s.Relates Λ w ∧ w v = a :=
  Iff.rfl

theorem Relates.apply_mem_attested (h : s.Relates Λ w) (v : V) : w v ∈ s.attested Λ v :=
  Set.mem_image_of_mem _ h

theorem attested_mono (h : Λ ⊆ Λ') (v : V) : s.attested Λ v ⊆ s.attested Λ' v :=
  Set.image_mono fun _ hw ↦ hw.mono h

/-- A schema `s` generates `w` over the lexicon `Λ` if `w` instantiates `s` and fills each closed
variable of `s` with a filler attested in `Λ`. The item `w` need not be stored. -/
def Generates (s : Schema V α) (Λ : Set (V → α)) (w : V → α) : Prop :=
  s.Instantiates w ∧ ∀ v ∈ s.closed, w v ∈ s.attested Λ v

theorem Generates.instantiates (h : s.Generates Λ w) : s.Instantiates w := h.1

/-- The values a schema admits at slot `v` over the lexicon `Λ` are any value at an open variable,
an attested filler at a closed one, and any value above a constant. -/
def fillers (s : Schema V α) (Λ : Set (V → α)) (v : V) : Set α :=
  {a | s.body v ≤ a ∧ (v ∈ s.closed → a ∈ s.attested Λ v)}

/-- The items a schema generates are the product of its slotwise filler sets. -/
theorem generates_iff_mem_pi : s.Generates Λ w ↔ w ∈ Set.pi Set.univ (s.fillers Λ) := by
  simp only [Generates, instantiates_iff, Pi.le_def, Set.mem_univ_pi, fillers, Set.mem_ofPred_eq,
    forall_and]

theorem Relates.generates (h : s.Relates Λ w) : s.Generates Λ w :=
  ⟨h.2, fun v _ ↦ h.apply_mem_attested v⟩

/-- A schema relates exactly the stored items it generates. -/
theorem relates_iff_mem_and_generates : s.Relates Λ w ↔ w ∈ Λ ∧ s.Generates Λ w :=
  ⟨fun h ↦ ⟨h.1, h.generates⟩, fun h ↦ ⟨h.1, h.2.instantiates⟩⟩

theorem Generates.relates_insert (h : s.Generates Λ w) : s.Relates (insert w Λ) w :=
  h.instantiates.relates_insert

theorem Generates.mono (h : Λ ⊆ Λ') (hw : s.Generates Λ w) : s.Generates Λ' w :=
  ⟨hw.1, fun v hv ↦ attested_mono h v (hw.2 v hv)⟩

theorem IsProductive.generates_iff (hs : s.IsProductive) :
    s.Generates Λ w ↔ s.Instantiates w :=
  ⟨Generates.instantiates, fun h ↦ ⟨h, fun v hv ↦ (Set.notMem_empty v (hs ▸ hv)).elim⟩⟩

/-- A schema is productive exactly when it generates its own description over the empty
lexicon. -/
theorem isProductive_iff_generates_empty : s.IsProductive ↔ s.Generates ∅ s.body :=
  ⟨fun hs ↦ hs.generates_iff.2 s.instantiates_body, fun h ↦
    Set.eq_empty_of_forall_notMem fun v hv ↦ (h.2 v hv).elim fun _ ⟨⟨hw, _⟩, _⟩ ↦ hw⟩

theorem isProductive_iff_forall_generates_iff :
    s.IsProductive ↔
      ∀ (Λ : Set (V → α)) (w : V → α), s.Generates Λ w ↔ s.Instantiates w :=
  ⟨fun hs _ _ ↦ hs.generates_iff,
    fun h ↦ isProductive_iff_generates_empty.2 ((h ∅ _).2 s.instantiates_body)⟩

/-- Over partial values a schema without variables generates nothing but its own description,
whatever is stored. -/
theorem generates_iff_eq_of_forall_dom {β : Type*} {s : Schema V (Part β)}
    {Λ : Set (V → Part β)} {u : V → Part β} (h : ∀ v, (s.body v).Dom) :
    s.Generates Λ u ↔ u = s.body :=
  ⟨fun hu ↦ (instantiates_iff_eq_of_forall_isMax fun v ↦ Part.isMax_of_dom (h v)).1 hu.1,
    fun hu ↦ hu ▸ ⟨le_rfl, fun v hv ↦ absurd (hv.1 ▸ h v) Part.not_none_dom⟩⟩

end Roles

end Schema

/-! ### Relational links

Two items over the same positions are the same except at `S` when they agree outside `S`. The link
between them is an *instantiation* if the second is strictly above the first at every position of
`S`, and a *contrast* if the two are incompatible at every position of `S`. An elaboration is an
instantiation from an item that is `⊥` throughout `S`. The two links meet in Structural
Intersection: the intersection of two contrasting items is
[a description that each instantiates at the contrast](##Contrast.instantiation_inf). -/

section RelationalLinks
variable [PartialOrder α] {f g : P → α} {S : Set P}

/-- `Instantiation f g S` holds when `g` agrees with `f` outside `S` and is strictly above `f` at
every position of `S`. This is the link from a schema's description to its instances. -/
def Instantiation (f g : P → α) (S : Set P) : Prop :=
  Set.EqOn f g Sᶜ ∧ ∀ p ∈ S, f p < g p

/-- `Contrast f g S` holds when `f` and `g` agree outside `S` and are incompatible at every position
of `S`. This is the link between sister words. -/
def Contrast (f g : P → α) (S : Set P) : Prop :=
  Set.EqOn f g Sᶜ ∧ ∀ p ∈ S, ¬ Compat (f p) (g p)

theorem Contrast.symm (h : Contrast f g S) : Contrast g f S :=
  ⟨h.1.symm, fun p hp hc ↦ h.2 p hp hc.symm⟩

/-- Two instances of one description at the same positions are the same outside them. -/
theorem Instantiation.eqOn {g' : P → α} (h : Instantiation f g S) (h' : Instantiation f g' S) :
    Set.EqOn g g' Sᶜ :=
  fun _ hp ↦ (h.1 hp).symm.trans (h'.1 hp)

instance [Fintype P] [∀ p, Decidable (f p = g p)] [∀ p, Decidable (f p < g p)]
    [DecidablePred (· ∈ S)] : Decidable (Instantiation f g S) :=
  decidable_of_iff (∀ p, (p ∉ S → f p = g p) ∧ (p ∈ S → f p < g p))
    ⟨fun h ↦ ⟨fun p hp ↦ (h p).1 hp, fun p hp ↦ (h p).2 hp⟩, fun h p ↦ ⟨fun hp ↦ h.1 hp, h.2 p⟩⟩

instance [Fintype P] [∀ p, Decidable (f p = g p)] [∀ p, Decidable (Compat (f p) (g p))]
    [DecidablePred (· ∈ S)] : Decidable (Contrast f g S) :=
  decidable_of_iff (∀ p, (p ∉ S → f p = g p) ∧ (p ∈ S → ¬ Compat (f p) (g p)))
    ⟨fun h ↦ ⟨fun p hp ↦ (h p).1 hp, fun p hp ↦ (h p).2 hp⟩, fun h p ↦ ⟨fun hp ↦ h.1 hp, h.2 p⟩⟩

variable [OrderBot α]

theorem Instantiation.instantiates {s : Schema P α} {w : P → α}
    (h : Instantiation s.body w S) : s.Instantiates w := fun p ↦
  (em (p ∈ S)).elim (fun hp ↦ (h.2 p hp).le) fun hp ↦ (h.1 hp).le

theorem contrast_iff_of_forall_isMax (hα : ∀ a : α, a ≠ ⊥ → IsMax a) :
    Contrast f g S ↔
      Set.EqOn f g Sᶜ ∧ ∀ p ∈ S, f p ≠ ⊥ ∧ g p ≠ ⊥ ∧ f p ≠ g p :=
  and_congr_right' (forall₂_congr fun _ _ ↦ not_compat_iff_of_forall_isMax hα)

end RelationalLinks

section Inf
variable [SemilatticeInf α] {f g : P → α} {S : Set P}

/-- The Structural Intersection of two contrasting items is a description that each of them
instantiates at the positions of the contrast. -/
theorem Contrast.instantiation_inf (h : Contrast f g S) : Instantiation (f ⊓ g) f S :=
  ⟨fun p hp ↦ by rw [Pi.inf_apply, ← h.1 hp, inf_idem], fun p hp ↦
    inf_le_left.lt_of_ne fun he ↦ h.2 p hp (.of_le (inf_eq_left.1 he) le_rfl)⟩

/-- Where every element above `⊥` is maximal, the Structural Intersection of two contrasting
items has a variable at each position of the contrast. -/
theorem Contrast.inf_apply_eq_bot [OrderBot α] (hα : ∀ a : α, a ≠ ⊥ → IsMax a)
    (h : Contrast f g S) {p : P} (hp : p ∈ S) : (f ⊓ g) p = ⊥ :=
  by_contra fun hne ↦ h.2 p hp <| .of_le ((hα _ hne).eq_of_le inf_le_left).ge
    ((hα _ hne).eq_of_le inf_le_right).ge

end Inf

end ConstructionMorphology
