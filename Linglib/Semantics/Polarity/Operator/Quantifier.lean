/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Boolean
public import Linglib.Semantics.Exhaustification.Determiner
public import Linglib.Semantics.Quantifier.Counting

/-!
# Operators from determiners

The scope of *nobody* and the restrictors of *every* and *no* are anti-additive and no stronger.
The scopes of *few* and *at most n* are monotone decreasing and no stronger, and are no longer
monotone decreasing once exhaustified against their stronger scale-mates.

## References

* [zwarts-1998]
* [gajewski-2011]
-/

@[expose] public section

namespace PolarityItem.Operator

open Negation Presupposition Quantifier

/-- A finite domain and a predicate over it. -/
structure FinitePredicate extends Predicate where
  /-- The domain is finite. -/
  [fin : Fintype ι]

attribute [instance] FinitePredicate.fin

/-- A finite predicate together with a bound, as the restrictor of *at most n* is. -/
structure BoundedPredicate extends FinitePredicate where
  /-- The bound. -/
  n : ℕ

/-! ### The contexts as functions -/

/-- A negative quantifier, as a function of its scope. -/
abbrev Context.nobody (p : Predicate) : Set p.ι → Prop := Det.no p.A

/-- *Few*, as a function of its scope. -/
abbrev Context.few (p : FinitePredicate) : Set p.ι → Prop := Det.few p.A

/-- *At most n*, as a function of its scope. -/
abbrev Context.atMost (p : BoundedPredicate) : Set p.ι → Prop := Det.atMost p.n p.A

/-- A universal, as a function of its restrictor. -/
abbrev Context.universalRestrictor (p : Predicate) : Set p.ι → Prop := fun R ↦ Det.every R p.A

/-- A negative quantifier, as a function of its restrictor. -/
abbrev Context.noRestrictor (p : Predicate) : Set p.ι → Prop := fun R ↦ Det.no R p.A

/-- *Few* strengthened against the stronger *no*, as a function of its scope. -/
abbrev Context.fewEnriched (p : FinitePredicate) : Set p.ι → Prop :=
  Det.exhaustified Det.few {Det.no} p.A

/-- *At most n* strengthened against the stronger *at most n − 1*, as a function of its scope. -/
abbrev Context.atMostEnriched (p : BoundedPredicate) : Set p.ι → Prop :=
  Det.exhaustified (Det.atMost p.n) {Det.atMost (p.n - 1)} p.A

/-- The scope of a negative quantifier, as in *nobody*. -/
def nobody : Operator := .classical ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, Context.nobody⟩

/-- The scope of *few*, with its meaning exhaustified against the stronger *no*. -/
def few : Operator :=
  .scalar ⟨⟨FinitePredicate, fun p ↦ Set p.ι, fun _ ↦ Prop, Context.few⟩,
    Context.fewEnriched⟩

/-- The scope of *at most n*, with its meaning exhaustified against the stronger
*at most n − 1*. -/
def atMost : Operator :=
  .scalar ⟨⟨BoundedPredicate, fun p ↦ Set p.ι, fun _ ↦ Prop, Context.atMost⟩,
    Context.atMostEnriched⟩

/-- The restrictor of a universal. -/
def universalRestrictor : Operator :=
  .classical ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, Context.universalRestrictor⟩

/-- The restrictor of a negative quantifier. -/
def noRestrictor : Operator :=
  .classical ⟨Predicate, fun p ↦ Set p.ι, fun _ ↦ Prop, Context.noRestrictor⟩

theorem holds_nobody_iff {s : Negation.Strength} :
    nobody.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A) (fun _ ↦ rfl) (fun p ↦ Det.every_inf p.A)
    ⟨⟨Bool, .univ⟩,
      Det.not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

theorem holds_few_iff {s : Negation.Strength} : few.Holds s ↔ s ≤ .monotoneDecreasing := by
  refine holds_iff_le (fun p ↦ Det.scopeAntitone_few p.A) fun s hs h ↦ ?_
  have := (h.of_le (s := .antiAdditive) (by revert hs; cases s <;> decide))
    ⟨⟨Fin 3, Set.univ⟩⟩ {0} {1}
  revert this
  show Det.few (Set.univ : Set (Fin 3)) ({0} ∪ {1}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

theorem holds_atMost_iff {s : Negation.Strength} :
    atMost.Holds s ↔ s ≤ .monotoneDecreasing := by
  refine holds_iff_le (fun p ↦ Det.scopeAntitone_atMost p.n p.A) fun s hs h ↦ ?_
  have := (h.of_le (s := .antiAdditive) (by revert hs; cases s <;> decide))
    ⟨⟨⟨Bool, Set.univ⟩⟩, 1⟩ {true} {false}
  revert this
  show Det.atMost 1 (Set.univ : Set Bool) ({true} ∪ {false}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

/-- The restrictor of a universal is the scope of a universal over the complement of its scope,
applied after negation. -/
theorem holds_universalRestrictor_iff {s : Negation.Strength} :
    universalRestrictor.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.Aᶜ)
    (fun _ ↦ funext fun _ ↦ propext Set.compl_subset_compl.symm) (fun p ↦ Det.every_inf p.Aᶜ)
    ⟨⟨Bool, ∅⟩, Det.not_forall_every_sup (a := true) (b := false)
      (Set.notMem_empty _) (Set.notMem_empty _) (by decide)⟩

/-- Since *no* is symmetric, the restrictor of *no* is the scope of a universal over the scope,
applied after negation. -/
theorem holds_noRestrictor_iff {s : Negation.Strength} :
    noRestrictor.Holds s ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A)
    (fun _ ↦ funext fun _ ↦ propext Set.subset_compl_comm) (fun p ↦ Det.every_inf p.A)
    ⟨⟨Bool, .univ⟩,
      Det.not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

theorem not_isStrawsonUE_nobody : ¬ nobody.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ _ hx ↦ hx) (Set.mem_univ ()) trivial⟩

theorem not_isStrawsonUE_few : ¬ few.IsStrawsonUE :=
  not_forall.2 ⟨⟨⟨Unit, Set.univ⟩⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_isStrawsonUE_atMost : ¬ atMost.IsStrawsonUE :=
  not_forall.2 ⟨⟨⟨⟨Unit, Set.univ⟩⟩, 0⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_isStrawsonUE_universalRestrictor : ¬ universalRestrictor.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, ∅⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ hx ↦ hx) (Set.mem_univ ())⟩

theorem not_isStrawsonUE_noRestrictor : ¬ noRestrictor.IsStrawsonUE :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (Set.empty_subset _) (Set.mem_univ ()) (Set.mem_univ ())⟩

theorem not_holds_exhaustified_few :
    ¬ few.exhaustified.Holds .monotoneDecreasing := fun h ↦ by
  have hA : ¬ Det.few (Set.univ : Set (Fin 3)) ≤ Det.no Set.univ := fun hle ↦
    absurd (hle {0} (by decide)) (by decide)
  have hanti : Antitone (Det.exhaustified Det.few {Det.no} (Set.univ : Set (Fin 3))) :=
    (h ⟨⟨Fin 3, Set.univ⟩⟩)
  refine Det.not_exhaustified_of_not_le (Set.mem_singleton _) (fun _ _ hx ↦ hx) hA
    (hanti (a := ∅) (b := {0}) (Set.empty_subset _) (Det.exhaustified_iff.2 ⟨by decide, ?_⟩))
  rintro _ rfl hno
  exact absurd hno (by decide)

theorem not_holds_exhaustified_atMost :
    ¬ atMost.exhaustified.Holds .monotoneDecreasing := fun h ↦ by
  have hA : ¬ Det.atMost 1 (Set.univ : Set Bool) ≤ Det.atMost 0 Set.univ := fun hle ↦
    absurd (hle {true} (by decide)) (by decide)
  have hanti : Antitone (Det.exhaustified (Det.atMost 1) {Det.atMost 0} (Set.univ : Set Bool)) :=
    (h ⟨⟨⟨Bool, Set.univ⟩⟩, 1⟩)
  refine Det.not_exhaustified_of_not_le (Set.mem_singleton _)
    (show Det.atMost 0 (Set.univ : Set Bool) ∅ by decide) hA
    (hanti (a := ∅) (b := {true}) (Set.empty_subset _) (Det.exhaustified_iff.2 ⟨by decide, ?_⟩))
  rintro _ rfl hle
  exact absurd hle (by decide)

end PolarityItem.Operator
