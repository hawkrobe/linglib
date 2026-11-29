/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Alternatives.WithStrong
public import Linglib.Semantics.Composition.ContextualEquivalence
public import Linglib.Semantics.Composition.Rules

/-!
# Strong Application as an interpretation of the rules of application

The rules of functional application have a second interpretation, on plain values with their
alternatives and strong values. A function applies to its argument by Strong Application: where
both types are conjoinable and the plain value of the function is downward entailing, the strong
value is rebuilt from the plain value of the argument, and otherwise the strong value of the
function applies to that of the argument. A *scope site* is a rule of one argument at the type of
clauses: it leaves a plain value as it is, and applies Krifka's rule to a strong one.

The plain values of this interpretation are the values of the standard one. With the strong
value as what is observed, two values of a conjoinable type whose alternatives contain their
plain values are contextually equivalent only if they are equal, so the interpretation carries no
more than computing strong values rule by rule requires.

## Main definitions

* `Interpreter.strongApplyAt`: Strong Application at two types.
* `Interpreter.strongApplication`: the interpretation of the rules of application.
* `Interpreter.ScopeSite`, `Interpreter.applicationWithSites`: the rule of a scope site, and
  application with it, with `Interpreter.strongWithSites` and `Interpreter.plainWithSites`.

## Main results

* `Interpreter.isLogicalRel_ordinary`: the plain value of a rule applied to values is the rule
  applied to their plain values.
* `Interpreter.eq_of_contextual`: contextual equivalence for the strong value is equality.

## References

* [chierchia-2004]
* [krifka-1995a]
-/

@[expose] public section

open ManySorted ManySorted.Language

namespace Interpreter

variable {B : Type} (D : B → Type)

open Classical in
/-- Strong Application at two types: through a function between conjoinable types it is Strong
Application in their algebras, and elsewhere the strong value of the function applies to that of
the argument. -/
noncomputable def strongApplyAt (a b : Ty B) (F : WithStrong (a.Dom D → b.Dom D))
    (x : WithStrong (a.Dom D)) : WithStrong (b.Dom D) :=
  if h : a.Conjoinable ∧ b.Conjoinable then
    letI := Ty.Dom.completeBooleanAlgebra D a h.1
    letI := Ty.Dom.completeBooleanAlgebra D b h.2
    F.strongApply x
  else F.applyRegular x

@[simp]
theorem strongApplyAt_ordinary (a b : Ty B) (F : WithStrong (a.Dom D → b.Dom D))
    (x : WithStrong (a.Dom D)) : (strongApplyAt D a b F x).ordinary = F.ordinary x.ordinary := by
  unfold strongApplyAt
  split_ifs with h
  · let := Ty.Dom.completeBooleanAlgebra D a h.1
    let := Ty.Dom.completeBooleanAlgebra D b h.2
    show (F.strongApply x).ordinary = _
    unfold WithStrong.strongApply
    split_ifs <;> rfl
  · rfl

/-- The meaning of a rule of application on plain values with alternatives and strong values. -/
noncomputable def Application.strongEval : {l r u : Ty B} → Application l r u →
    WithStrong (l.Dom D) → WithStrong (r.Dom D) → WithStrong (u.Dom D)
  | _, _, _, .fa, F, x => strongApplyAt D _ _ F x
  | _, _, _, .ba, x, F => strongApplyAt D _ _ F x

/-- The interpretation of the rules of application by Strong Application. -/
@[instance_reducible] noncomputable def strongApplication :
    (application (B := B)).Structure fun a ↦ WithStrong (a.Dom D) :=
  .mk₂ nofun (Application.strongEval D)

/-! ### Scope sites -/

/-- The rule of a scope site at the type `c` of clauses. -/
inductive ScopeSite (c : Ty B) : Ty B → Ty B → Type
  /-- A scope site. -/
  | site : ScopeSite c c c

/-- Application with scope sites at the type `c`. -/
@[reducible] def applicationWithSites (c : Ty B) : Language (Ty B) :=
  .mk₂ (ScopeSite c) Application

variable {c : Ty B} (hc : c.Conjoinable)

/-- Strong values: a scope site applies Krifka's rule. -/
@[instance_reducible] noncomputable def strongWithSites :
    (applicationWithSites c).Structure fun a ↦ WithStrong (a.Dom D) :=
  .mk₂ (fun {_ _} s m ↦ match s with
    | .site => letI := Ty.Dom.completeBooleanAlgebra D c hc; m.strengthen)
    (Application.strongEval D)

/-- Plain values: a scope site does nothing. -/
@[instance_reducible] def plainWithSites : (applicationWithSites c).Structure (Ty.Dom D) :=
  .mk₂ (fun {_ _} s x ↦ match s with | .site => x) (Application.eval D)

/-- The plain value of a rule applied to values is the rule applied to their plain values. -/
theorem isLogicalRel_ordinary :
    (strongWithSites D hc).IsLogicalRel (plainWithSites D (c := c))
      fun _ m x ↦ m.ordinary = x :=
  .mk₂ (fun {_ _} s m x h ↦ by cases s; exact h)
    (fun {_ _ _} f F F' x x' hF hx ↦ by
      cases f <;> (subst hF hx; exact strongApplyAt_ordinary D _ _ _ _))

/-! ### Contextual equivalence -/

variable {D}

theorem strongApplyAt_of_antitone {s : Ty B} (hs : s.Conjoinable)
    {F : WithStrong (s.Dom D → s.Dom D)}
    (hF : letI := Ty.Dom.completeBooleanAlgebra D s hs; Antitone F.ordinary)
    (x : WithStrong (s.Dom D)) :
    strongApplyAt D s s F x =
      (letI := Ty.Dom.completeBooleanAlgebra D s hs; F.recalibrate x) := by
  let := Ty.Dom.completeBooleanAlgebra D s hs
  unfold strongApplyAt
  rw [dite_eq_left ⟨hs, hs⟩]
  exact WithStrong.strongApply_of_antitone hF

/-- With the strong value as what is observed, two values of a conjoinable type whose
alternatives contain their plain values are contextually equivalent under Strong Application only
if they are equal, provided the type has a value that is neither least nor greatest. -/
theorem eq_of_contextual {s : Ty B} (hs : s.Conjoinable) :
    letI := Ty.Dom.completeBooleanAlgebra D s hs
    ∀ {m₁ m₂ : WithStrong (s.Dom D)} {c : s.Dom D}, m₁.ordinary ∈ m₁.alternatives →
      m₂.ordinary ∈ m₂.alternatives → c ≠ ⊥ → c ≠ ⊤ →
      (strongApplication D).Contextual (fun _ m ↦ m.strong) s m₁ m₂ → m₁ = m₂ := by
  intro m₁ m₂ c hn₁ hn₂ hc0 hc1 h
  let := Ty.Dom.completeBooleanAlgebra D s hs
  -- the context that applies a lexical function to the hole
  let ctx (f : s.Dom D → s.Dom D) :
      (application (B := B)).Term (HoleVar (fun a ↦ WithStrong (a.Dom D)) s) (.of s) :=
    .func (Application.fa (a := s) (b := s))
      (.prod (.var (.param (s' := s ⇒ s) (WithStrong.lexical f {f}))) (.var .hole))
  -- and over complementation
  let ctx₂ (f : s.Dom D → s.Dom D) :
      (application (B := B)).Term (HoleVar (fun a ↦ WithStrong (a.Dom D)) s) (.of s) :=
    .func (Application.fa (a := s) (b := s))
      (.prod (.var (.param (s' := s ⇒ s) (WithStrong.lexical f {f}))) (ctx compl))
  have hcompl : Antitone (WithStrong.lexical (compl : s.Dom D → s.Dom D) {compl}).ordinary :=
    compl_anti
  refine WithStrong.eq_of_forall_antitone hn₁ hn₂ hc0 hc1 (h (.var .hole)) (fun f hf ↦ ?_)
    (fun f hf ↦ ?_)
  · have := h (ctx f)
    simpa only [ctx, Term.realize, Structure.funMap_mk₂_binary, Application.strongEval,
      HoleVar.val, strongApplyAt_of_antitone hs (F := WithStrong.lexical f {f}) hf] using this
  · have := h (ctx₂ f)
    simpa only [ctx₂, ctx, Term.realize, Structure.funMap_mk₂_binary, Application.strongEval,
      HoleVar.val, strongApplyAt_of_antitone hs (F := WithStrong.lexical f {f}) hf,
      strongApplyAt_of_antitone (D := D) hs hcompl]
      using this

end Interpreter
