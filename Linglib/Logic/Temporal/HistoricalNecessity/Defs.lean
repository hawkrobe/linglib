/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Monotone.Defs
public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Modal.Index.Basic

/-!
# Tense and historical necessity: frames, language and satisfaction

A frame for tense with necessity is a set of points with a relation for the tenses and a relation
for each necessity. This file defines the formulas of that language and the truth of a formula at
a point, where `G` and `H` are necessity along the tense relation and its converse and each other
necessity is necessity along its own relation. No conditions on the relations are built in: a law
that needs a necessity relation to be an equivalence relation, a step along the tense relation
followed by a step along a necessity relation to be a step along the second followed by a step
along the first, or the tense relation to be linear, is a theorem with that hypothesis.

A *T × W frame* is a family of equivalence relations on worlds indexed by times, *historical
equivalence*, that is antitone in the time. Its points are the world–time indices, its tense
relation moves the time within a world, and historical necessity is necessity along historical
equivalence at the time of the index.

## Main definitions

* `Temporal.Formula`: formulas with the tenses `G` and `H` and a necessity `nec m` for each `m`.
* `Temporal.Formula.Sat`: truth of a formula at a point, given a relation for the tenses and a
  relation for each necessity.
* `Temporal.Formula.atoms`: the sentential constants occurring in a formula.
* `Temporal.TWFrame`: an antitone family of historical equivalences on worlds.
* `Temporal.TWFrame.ofDatedFacts`: the T × W frame in which worlds are equivalent at a time when
  they agree on the facts dated up to it.
* `Temporal.TWFrame.historical`: the relation between indices that historical necessity
  quantifies along on a T × W frame, where the tenses quantify along `Index.future`.

## Implementation notes

* The points, the two kinds of relation and the conditions on them as separate hypotheses are
  the frames of [zanardo-1996].
* [von-kutschera-1997] takes negation and material implication as the primitive connectives;
  `Formula` takes negation and conjunction, with `Formula.imp` and `Formula.or` derived.
* The necessities are indexed by a type. [thomason-1984] has one, historical necessity, and
  [von-kutschera-1997] adds truth in all worlds at the time.
* The sources order time linearly. A T × W frame here is over any preorder, and the theorems that
  need linearity assume it.

## References

* [thomason-1984]
* [zanardo-1996]
* [von-kutschera-1997]
-/

@[expose] public section

open scoped SetRel ModalLogic

namespace Temporal

/-! ### The language -/

/-- Formulas with the tenses `G` and `H` and a necessity for each `m : M`. -/
inductive Formula (M Atom : Type*) where
  /-- A sentential constant. -/
  | atom : Atom → Formula M Atom
  /-- Negation. -/
  | neg : Formula M Atom → Formula M Atom
  /-- Conjunction. -/
  | and : Formula M Atom → Formula M Atom → Formula M Atom
  /-- `G`, "it will always be that". -/
  | G : Formula M Atom → Formula M Atom
  /-- `H`, "it has always been that". -/
  | H : Formula M Atom → Formula M Atom
  /-- The necessity `m`. -/
  | nec : M → Formula M Atom → Formula M Atom
  deriving DecidableEq

namespace Formula

variable {M Atom I : Type*}

/-- The possibility dual to the necessity `m`. -/
def poss (m : M) (a : Formula M Atom) : Formula M Atom := .neg (.nec m (.neg a))

/-- The future tense `F`, `¬G¬`. -/
def Fut (a : Formula M Atom) : Formula M Atom := .neg (.G (.neg a))

/-- The past tense `P`, `¬H¬`. -/
def Pst (a : Formula M Atom) : Formula M Atom := .neg (.H (.neg a))

/-- Material implication, `¬(a ∧ ¬b)`. -/
protected def imp (a b : Formula M Atom) : Formula M Atom := .neg (.and a (.neg b))

/-- Disjunction, `¬(¬a ∧ ¬b)`. -/
protected def or (a b : Formula M Atom) : Formula M Atom := .neg (.and (.neg a) (.neg b))

/-- The sentential constants occurring in a formula. -/
def atoms : Formula M Atom → Set Atom
  | .atom p => {p}
  | .neg a => a.atoms
  | .and a b => a.atoms ∪ b.atoms
  | .G a => a.atoms
  | .H a => a.atoms
  | .nec _ a => a.atoms

/-- `a.Sat F R V i` is the truth of the formula `a` at the point `i` under the valuation `V`,
where `G` and `H` are necessity along the relation `F` and its converse and `nec m` is necessity
along `R m`. -/
def Sat (F : SetRel I I) (R : M → SetRel I I) (V : Atom → I → Prop) : Formula M Atom → I → Prop
  | .atom p => V p
  | .neg a => fun i ↦ ¬ a.Sat F R V i
  | .and a b => fun i ↦ a.Sat F R V i ∧ b.Sat F R V i
  | .G a => □[F] (a.Sat F R V)
  | .H a => □[F.inv] (a.Sat F R V)
  | .nec m a => □[R m] (a.Sat F R V)

end Formula

/-! ### T × W frames -/

/-- A *T × W frame* on worlds `World` and times `T` is an antitone family of equivalence relations
on `World` indexed by `T` ([thomason-1984], [von-kutschera-1997]). -/
structure TWFrame (World T : Type*) [Preorder T] where
  /-- Historical equivalence `∼ₜ`, relating worlds that share their history up to `t`. -/
  sim : T → Setoid World
  /-- Worlds that share their history up to a time share it up to every earlier time. -/
  antitone_sim : Antitone sim

namespace TWFrame

variable {T World : Type*} [Preorder T]

/-- `F.alt t` is historical equivalence at `t` as a relation between worlds. -/
def alt (F : TWFrame World T) (t : T) : SetRel World World := {(w, v) | F.sim t w v}

@[simp] theorem mem_alt {F : TWFrame World T} {t : T} {w v : World} :
    w ~[F.alt t] v ↔ F.sim t w v := Iff.rfl

instance (F : TWFrame World T) (t : T) : (F.alt t).IsRefl := ⟨(F.sim t).refl'⟩

instance (F : TWFrame World T) (t : T) : (F.alt t).IsSymm := ⟨fun _ _ ↦ (F.sim t).symm'⟩

instance (F : TWFrame World T) (t : T) : (F.alt t).IsTrans := ⟨fun _ _ _ ↦ (F.sim t).trans'⟩

/-- The frame in which two worlds are historically equivalent at `t` when they agree on every
fact dated at or before `t`. -/
def ofDatedFacts {Fact : Type*} (time : Fact → T) (holds : World → Fact → Prop) :
    TWFrame World T where
  sim t := ⟨fun w w' ↦ ∀ f, time f ≤ t → (holds w f ↔ holds w' f),
    ⟨fun _ _ _ ↦ Iff.rfl, fun h f hf ↦ (h f hf).symm, fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩⟩
  antitone_sim _ _ hle _ _ h f hf := h f (hf.trans hle)

@[simp] theorem sim_ofDatedFacts {Fact : Type*} {time : Fact → T} {holds : World → Fact → Prop}
    {t : T} {w v : World} :
    (ofDatedFacts time holds).sim t w v ↔ ∀ f, time f ≤ t → (holds w f ↔ holds v f) :=
  Iff.rfl

/-- `F.historical` relates an index `⟨w, t⟩` to the indices `⟨v, t⟩` with `v` historically
equivalent to `w` at `t`. -/
abbrev historical (F : TWFrame World T) : SetRel (Index World T) (Index World T) :=
  Index.modal F.alt

end TWFrame

end Temporal
