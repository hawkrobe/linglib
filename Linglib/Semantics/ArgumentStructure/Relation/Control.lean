/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.PFun
public import Linglib.Core.Logic.Function.DependsOn
public import Linglib.Semantics.ArgumentStructure.Relation.MapArgs

/-!
# Control and raising

The complement of *try*, *persuade* or *seem* can be analyzed as denoting a property. The verb
then denotes a relation `R : (E → Φ) → X → Ψ` between a property and the verb's other arguments.
Here `E` is the type of entities, `Φ` and `Ψ` are types of propositions, and `X` is the type of
the other arguments. This file defines what it means for such a relation to be controlled or
raising.

A *role* is a partial function `θ : X →. E`. It picks out one entity among the arguments, when
there is one. An argument position is a total function `c : X → E`, which we coerce to a role.

* `IsControlledAt R θ` says that `R P x` depends on the property `P` only through its value at
  the entity `θ x`: as a function of `P`, it depends on the set of values of `θ x`, in the sense
  of `DependsOn`. If `θ x` is undefined, `R P x` does not depend on `P` at all.
* `IsRaisingAt R c π` says that `R P x` depends on `P` and `x` only through the proposition
  `P (c x)` and the value `π x`. The map `π : X → Z` gives what the relation reads of its
  arguments apart from that proposition: the other arguments of *seem to Mary*, or nothing when
  `Z` is `Unit`.

A relation is controlled at a position `c` exactly when `R P x = R' (P (c x)) x` for some `R'`
(`isControlledAt_coe_iff`), and exactly when it is raising at `c` over the identity
(`isRaisingAt_id`). It is raising at `c` over `π` exactly when `R P x = S (P (c x)) (π x)` for some
`S` (`isRaisingAt_iff`), and exactly when it is controlled at `c` and its value at each constant
property factors through `π` (`isRaisingAt_iff_isControlledAt`). So a raising relation entails
nothing about `c x` that it does not entail about `c y` for every `y` with `π y = π x`
(`IsRaisingAt.le_of_le`).

A relation determines where it is controlled. If it is controlled at two roles, then at arguments
where the roles have no common value it does not depend on the property
(`IsControlledAt.eq_of_disjoint`).

Given a role `θ` and a relation to a proposition `S : Φ → X → Ψ`, we define `atRole θ S`. When
`e` is the value of `θ x`, we have `atRole θ S P x = S (P e) x`. When `θ x` is undefined, we have
`atRole θ S P x = ⊥`. We show that `atRole θ S` is controlled at `θ` (`isControlledAt_atRole`),
and that it is `⊥` when `θ` is nowhere defined (`atRole_eq_bot_of_dom_eq_empty`).

A controlled relation stays controlled under `comapArgs` (`IsControlledAt.comapArgs`), under
`mapArgs` along a map that the role factors through (`IsControlledAt.mapArgs`), and under
`mapIndex` at a role that has the values of the original role at the tuples `mapIndex` relates
(`IsControlledAt.mapIndex`).

## Implementation notes

* `IsControlledAt` and `IsRaisingAt` are predicates on a bare function, like `Monotone`. A
  relation that reads the whole property satisfies neither.
* `IsControlledAt R θ` unfolds to `DependsOn (R · x) {e | e ∈ θ x}` at each `x`, so the lemmas
  about `DependsOn` apply to it.
* A role is partial because some relations have arguments among which no entity bears the role.
  The passive of a verb whose subject controls is an example.
* Equality in `Φ` is logical equivalence when propositions are sets of worlds.

## References

* [dowty-1985]
* [bach-1979]
* [chierchia-1984]
* [chierchia-1989]
* [stiebels-2007]
-/

@[expose] public section

open Function

namespace ArgumentStructure

variable {E Φ Ψ W X Y Z : Type*} {R : (E → Φ) → X → Ψ} {θ θ' : X →. E} {c : X → E} {π : X → Z}
  {x : X}

/-! ### Control and raising -/

/-- A relation is raising at the position `c` over `π` when `R P x` depends on `P` and `x` only
through the proposition `P (c x)` and the value `π x`. -/
def IsRaisingAt (R : (E → Φ) → X → Ψ) (c : X → E) (π : X → Z) : Prop :=
  ∀ ⦃P Q : E → Φ⦄ ⦃x y : X⦄, P (c x) = Q (c y) → π x = π y → R P x = R Q y

theorem isRaisingAt_iff_factorsThrough :
    IsRaisingAt R c π ↔ FactorsThrough (uncurry R) fun p ↦ (p.1 (c p.2), π p.2) :=
  ⟨fun h _ _ hpq ↦ h (congrArg Prod.fst hpq) (congrArg Prod.snd hpq),
    fun h P Q x y h₁ h₂ ↦ @h (P, x) (Q, y) (Prod.ext h₁ h₂)⟩

/-- A relation is controlled at the role `θ` when `R P x` depends on `P` only through its value
at the entity `θ x`. -/
def IsControlledAt (R : (E → Φ) → X → Ψ) (θ : X →. E) : Prop :=
  ∀ x, DependsOn (R · x) {e | e ∈ θ x}

theorem isControlledAt_coe : IsControlledAt R (c : X →. E) ↔
    ∀ ⦃P Q : E → Φ⦄ ⦃x : X⦄, P (c x) = Q (c x) → R P x = R Q x :=
  ⟨fun h _ _ x hPQ ↦ h x fun _ he ↦ Part.mem_some_iff.1 he ▸ hPQ,
    fun h _ _ _ hPQ ↦ h (hPQ _ (Part.mem_some _))⟩

theorem IsRaisingAt.isControlledAt (h : IsRaisingAt R c π) : IsControlledAt R c :=
  isControlledAt_coe.2 fun _ _ _ hPQ ↦ h hPQ rfl

theorem isRaisingAt_id : IsRaisingAt R c id ↔ IsControlledAt R c :=
  ⟨IsRaisingAt.isControlledAt, fun h _ _ _ _ hPQ hxy ↦ by
    obtain rfl : _ = _ := hxy
    exact isControlledAt_coe.1 h hPQ⟩

/-- If a relation is controlled at two roles, then at arguments where the roles have no common
value it does not depend on the property. -/
theorem IsControlledAt.eq_of_disjoint (h : IsControlledAt R θ) (h' : IsControlledAt R θ')
    (hx : ∀ e ∈ θ x, e ∉ θ' x) (P Q : E → Φ) : R P x = R Q x :=
  (h x).inter (h' x) fun e he ↦ (hx e he.1 he.2).elim

/-- A relation is controlled at the position `c` exactly when `R P x = R' (P (c x)) x` for some
`R'`. -/
theorem isControlledAt_coe_iff :
    IsControlledAt R (c : X →. E) ↔ ∃ R' : Φ → X → Ψ, ∀ P x, R P x = R' (P (c x)) x :=
  isControlledAt_coe.trans ⟨fun h ↦ ⟨fun φ x ↦ R (fun _ ↦ φ) x, fun _ _ ↦ h rfl⟩,
    fun ⟨R', h⟩ P Q x hPQ ↦ by rw [h, h, hPQ]⟩

/-- A relation is raising at `c` over `π` exactly when `R P x = S (P (c x)) (π x)` for some
`S`. -/
theorem isRaisingAt_iff [Nonempty Ψ] :
    IsRaisingAt R c π ↔ ∃ S : Φ → Z → Ψ, ∀ P x, R P x = S (P (c x)) (π x) := by
  rw [isRaisingAt_iff_factorsThrough, factorsThrough_iff]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨curry e, fun P x ↦ congrFun he (P, x)⟩,
    fun ⟨S, h⟩ ↦ ⟨uncurry S, funext fun p ↦ h p.1 p.2⟩⟩

/-- A relation is raising at `c` over `π` exactly when it is controlled at `c` and its value at
each constant property factors through `π`. -/
theorem isRaisingAt_iff_isControlledAt :
    IsRaisingAt R c π ↔ IsControlledAt R c ∧ ∀ φ, FactorsThrough (R fun _ ↦ φ) π :=
  ⟨fun h ↦ ⟨h.isControlledAt, fun _ _ _ hxy ↦ h rfl hxy⟩, fun ⟨h, h'⟩ P _ x _ hPQ hxy ↦
    (isControlledAt_coe.1 h (Q := fun _ ↦ P (c x)) rfl).trans <| (h' _ hxy).trans <|
      isControlledAt_coe.1 h (P := fun _ ↦ P (c x)) hPQ⟩

/-- If a raising relation entails `α (c x)` for its own arguments `x`, it entails `α (c y)` for
every `y` with `π x = π y`. -/
theorem IsRaisingAt.le_of_le [LE Ψ] (h : IsRaisingAt R c π) {α : E → Ψ}
    (hα : ∀ P x, R P x ≤ α (c x)) (P : E → Φ) {x y : X} (hxy : π x = π y) : R P x ≤ α (c y) :=
  h (Q := fun _ ↦ P (c x)) (y := y) rfl hxy ▸ hα _ y

/-! ### Control along maps of the arguments -/

theorem IsControlledAt.comapArgs (h : IsControlledAt R θ) (σ : Y → X) :
    IsControlledAt (comapArgs σ R) fun y ↦ θ (σ y) :=
  fun y ↦ h (σ y)

theorem IsRaisingAt.comapArgs (h : IsRaisingAt R c π) (σ : Y → X) :
    IsRaisingAt (comapArgs σ R) (c ∘ σ) (π ∘ σ) :=
  fun _ _ _ _ hPQ hxy ↦ h hPQ hxy

variable [CompleteLattice Ψ]

theorem IsControlledAt.mapArgs {σ : X → Y} {θ' : Y →. E}
    (h : IsControlledAt R fun x ↦ θ' (σ x)) : IsControlledAt (mapArgs σ R) θ' :=
  fun _ _ _ hPQ ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ h x fun e he ↦ hPQ e (hx ▸ he)

theorem IsControlledAt.mapIndex {I J : Type*} {R : (E → Φ) → (I → E) → Ψ} {f : I → Option J}
    {θ : (I → E) →. E} {θ' : (J → E) →. E} (h : IsControlledAt R θ)
    (hθ : ∀ x y, (∀ i, ∀ j ∈ f i, x i = y j) → ∀ e ∈ θ x, e ∈ θ' y) :
    IsControlledAt (mapIndex f R) θ' :=
  fun y _ _ hPQ ↦ iSup_congr fun x ↦ iSup_congr fun hx ↦ h x fun e he ↦ hPQ e (hθ x y hx e he)

/-! ### The relation of a role -/

/-- The relation to a property given by `S` at the role `θ`: it is `S (P e) x` when `e` is the
value of `θ x`, and `⊥` when `θ x` is undefined. -/
def atRole (θ : X →. E) (S : Φ → X → Ψ) : (E → Φ) → X → Ψ :=
  fun P x ↦ ⨆ e ∈ θ x, S (P e) x

variable {S : Φ → X → Ψ} {P : E → Φ} {e : E}

theorem atRole_apply_of_mem (he : e ∈ θ x) (S : Φ → X → Ψ) (P : E → Φ) :
    atRole θ S P x = S (P e) x :=
  le_antisymm (iSup₂_le fun _ he' ↦ Part.mem_unique he' he ▸ le_rfl)
    (le_iSup₂ (f := fun e _ ↦ S (P e) x) e he)

theorem atRole_apply_of_notMem_dom (hx : x ∉ θ.Dom) (S : Φ → X → Ψ) (P : E → Φ) :
    atRole θ S P x = ⊥ :=
  iSup₂_eq_bot.2 fun e he ↦ (hx (Part.dom_iff_mem.2 ⟨e, he⟩)).elim

theorem atRole_eq_bot_of_dom_eq_empty (hθ : θ.Dom = ∅) (S : Φ → X → Ψ) : atRole θ S = ⊥ := by
  funext P x
  exact atRole_apply_of_notMem_dom (by simp [hθ]) S P

theorem isControlledAt_atRole (θ : X →. E) (S : Φ → X → Ψ) : IsControlledAt (atRole θ S) θ :=
  fun _ _ _ hPQ ↦ iSup_congr fun e ↦ iSup_congr fun he ↦ by rw [hPQ e he]

/-- If `S` reads the arguments through `π`, `atRole c S` is raising at the position `c` over
`π`. -/
theorem isRaisingAt_atRole (c : X → E) (S : Φ → Z → Ψ) (π : X → Z) :
    IsRaisingAt (atRole (c : X →. E) fun φ x ↦ S φ (π x)) c π := fun P Q x y hPQ hxy ↦ by
  rw [atRole_apply_of_mem (θ := (c : X →. E)) (Part.mem_some (c x)),
    atRole_apply_of_mem (θ := (c : X →. E)) (Part.mem_some (c y)), hPQ, hxy]

theorem comapArgs_atRole (σ : Y → X) (θ : X →. E) (S : Φ → X → Ψ) :
    comapArgs σ (atRole θ S) = atRole (fun y ↦ θ (σ y)) fun φ y ↦ S φ (σ y) :=
  rfl

@[simp] theorem mem_atRole {S : Φ → X → Set W} {w : W} :
    w ∈ atRole θ S P x ↔ ∃ e ∈ θ x, w ∈ S (P e) x := by
  simp [atRole]

end ArgumentStructure
