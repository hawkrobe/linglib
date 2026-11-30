/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Monotone.Defs
public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Modal.Index

/-!
# Tense and historical necessity: frames, language and satisfaction

A *Kamp frame* gives each world a set of times and each time an equivalence relation on worlds,
*historical equivalence*, that is antitone in the time and relates a world that has the time
only to worlds that have it. A *T × W frame* is a Kamp frame in which every world has every
time. This file defines the two kinds of frame, the formulas of the logic of tense and
historical necessity, and the truth of a formula at a world–time index, where each operator is
necessity along a relation between indices: the tenses along the order of the times of a world,
and historical necessity along historical equivalence at a time.

## Main definitions

* `Temporal.KampFrame`: worlds with their times and an antitone family of historical
  equivalences.
* `Temporal.TWFrame`: a Kamp frame in which every world has every time.
* `Temporal.TWFrame.ofDatedFacts`: the T × W frame in which worlds are equivalent at a time when
  they agree on the facts dated up to it.
* `Temporal.KampFrame.future`, `Temporal.KampFrame.historical`: the relations between indices
  that the tenses and historical necessity quantify along.
* `Temporal.Formula`: formulas with the tenses `G` and `H`, historical necessity `N` and
  necessity over all worlds `box`.
* `Temporal.KampFrame.sat`: truth of a formula at an index.

## Implementation notes

* [von-kutschera-1997] takes negation and material implication as the primitive connectives;
  `Formula` takes negation and conjunction, with `Formula.imp` and `Formula.or` derived.
* [thomason-1984] gives each world of a Kamp frame its own linear order of times. Here the times
  of all worlds are drawn from one preorder, of which a world has a subset, and the theorems that
  need the times of a world to be linearly ordered assume it.
* Historical equivalence at a time is an equivalence relation on all worlds, where
  [thomason-1984] relates only the worlds that have the time. Equivalent worlds have the same
  times up to the time, so the two agree on the indices `⟨w, t⟩` with `t` a time of `w`.

## References

* [thomason-1984]
* [von-kutschera-1997]
-/

@[expose] public section

open scoped SetRel

namespace Temporal

/-- A *Kamp frame* on worlds `World` and times `T` gives each world a set of times and each time
an equivalence relation on worlds, antitone in the time, that relates a world that has the time
only to worlds that have it ([thomason-1984]). -/
structure KampFrame (World T : Type*) [Preorder T] where
  /-- The times of a world. -/
  times : World → Set T
  /-- Historical equivalence `∼ₜ`, relating worlds that share their history up to `t`. -/
  sim : T → Setoid World
  /-- Worlds that share their history up to a time share it up to every earlier time. -/
  antitone_sim : Antitone sim
  /-- Worlds that share their history up to a time both have the time or both lack it. -/
  mem_times_iff : ∀ ⦃t : T⦄ ⦃w w' : World⦄, sim t w w' → (t ∈ times w ↔ t ∈ times w')

/-- A *T × W frame* is a Kamp frame in which every world has every time
([thomason-1984], [von-kutschera-1997]). -/
structure TWFrame (World T : Type*) [Preorder T] extends KampFrame World T where
  times := fun _ ↦ Set.univ
  mem_times_iff := by intros; exact Iff.rfl
  /-- Every world has every time. -/
  times_eq_univ : ∀ w, times w = Set.univ := by intro; rfl

variable {T World : Type*} [Preorder T]

namespace KampFrame

/-- Worlds that share their history up to a time have the same times up to it. -/
theorem mem_times_iff_of_le (K : KampFrame World T) {t t' : T} {w w' : World} (hle : t' ≤ t)
    (hs : K.sim t w w') : t' ∈ K.times w ↔ t' ∈ K.times w' :=
  K.mem_times_iff (K.antitone_sim hle hs)

/-- `K.alt t` is historical equivalence at `t` as a relation between worlds. -/
def alt (K : KampFrame World T) (t : T) : SetRel World World := {(w, v) | K.sim t w v}

/-- `K.historical` relates an index `⟨w, t⟩` to the indices `⟨v, t⟩` with `v` historically
equivalent to `w` at `t`. -/
abbrev historical (K : KampFrame World T) : SetRel (Index World T) (Index World T) :=
  Index.modal K.alt

/-- `K.future` relates an index `⟨w, t⟩` with `t` a time of `w` to the indices `⟨w, u⟩` with `u`
a later time of `w`. -/
def future (K : KampFrame World T) : SetRel (Index World T) (Index World T) :=
  Index.inWorld fun w ↦ {(t, u) : T × T | t ∈ K.times w ∧ u ∈ K.times w ∧ t < u}

/-- `K.everywhere` relates an index `⟨w, t⟩` to the indices `⟨v, t⟩` with `t` a time of `v`. -/
def everywhere (K : KampFrame World T) : SetRel (Index World T) (Index World T) :=
  Index.modal fun t ↦ {(_, v) : World × World | t ∈ K.times v}

end KampFrame

namespace TWFrame

@[simp] theorem mem_times (F : TWFrame World T) (t : T) (w : World) : t ∈ F.times w :=
  F.times_eq_univ w ▸ Set.mem_univ t

/-- The frame in which two worlds are historically equivalent at `t` when they agree on every
fact dated at or before `t`. -/
def ofDatedFacts {Fact : Type*} (time : Fact → T) (holds : World → Fact → Prop) :
    TWFrame World T where
  sim t := ⟨fun w w' ↦ ∀ f, time f ≤ t → (holds w f ↔ holds w' f),
    ⟨fun _ _ _ ↦ Iff.rfl, fun h f hf ↦ (h f hf).symm, fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩⟩
  antitone_sim _ _ hle _ _ h f hf := h f (hf.trans hle)

end TWFrame

/-- The formulas of the logic of tense and historical necessity ([von-kutschera-1997] §1). -/
inductive Formula (Atom : Type*) where
  /-- A sentential constant. -/
  | atom : Atom → Formula Atom
  /-- Negation. -/
  | neg : Formula Atom → Formula Atom
  /-- Conjunction. -/
  | and : Formula Atom → Formula Atom → Formula Atom
  /-- `G` — "it will always be that" (∀ later times, same world). -/
  | G : Formula Atom → Formula Atom
  /-- `H` — "it has always been that" (∀ earlier times, same world). -/
  | H : Formula Atom → Formula Atom
  /-- `N` — historical necessity (∀ `∼ₜ`-alternatives, same time). -/
  | N : Formula Atom → Formula Atom
  /-- `box` — truth in all worlds (von Kutschera's `N₄`). -/
  | box : Formula Atom → Formula Atom
  deriving DecidableEq

open scoped ModalLogic in
/-- `K.sat V a i` is the truth of the formula `a` at the index `i` under the valuation `V`. The
operators `G`, `H`, `N` and `box` are necessity along `K.future`, its converse, `K.historical`
and `K.everywhere`. -/
def KampFrame.sat {Atom : Type*} (K : KampFrame World T) (V : Atom → T → World → Prop) :
    Formula Atom → Index World T → Prop
  | .atom p,  i => V p i.time i.world
  | .neg a,   i => ¬ K.sat V a i
  | .and a b, i => K.sat V a i ∧ K.sat V b i
  | .G a,     i => □[K.future] (K.sat V a) i
  | .H a,     i => □[K.future.inv] (K.sat V a) i
  | .N a,     i => □[K.historical] (K.sat V a) i
  | .box a,   i => □[K.everywhere] (K.sat V a) i

/-! ### Derived (dual) operators -/

variable {Atom : Type*}

/-- Historical possibility, `¬N¬`. -/
def Formula.M (a : Formula Atom) : Formula Atom := .neg (.N (.neg a))

/-- The future tense `F`, `¬G¬`. -/
def Formula.Fut (a : Formula Atom) : Formula Atom := .neg (.G (.neg a))

/-- The past tense `P`, `¬H¬`. -/
def Formula.Pst (a : Formula Atom) : Formula Atom := .neg (.H (.neg a))

/-- Possibility over all worlds, `¬□¬`. -/
def Formula.dia (a : Formula Atom) : Formula Atom := .neg (.box (.neg a))

/-- Material implication, `¬(a ∧ ¬b)`. -/
def Formula.imp (a b : Formula Atom) : Formula Atom := .neg (.and a (.neg b))

/-- Disjunction, `¬(¬a ∧ ¬b)`. -/
def Formula.or (a b : Formula Atom) : Formula Atom := .neg (.and (.neg a) (.neg b))

end Temporal
