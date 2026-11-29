/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Comap
public import Linglib.Semantics.Composition.Frame
public import Linglib.Syntax.CCG.RuleSystemLattice

/-!
# The grammar of application

The rule system that permits application alone gives the grammar whose rules are forward and
backward application. The rules that apply to two categories can be listed, so the derivations
over a string can be. A category has the semantic type of functions from the type of what it
looks for to the type of what it gives, so the direction is forgotten in the meaning: a
derivation of this grammar is a derivation by application over the types, with the same value,
and a context is a context of application, frame by frame.

## Main definitions

* `CCG.RuleSystem.application`, `CCG.applicationGrammar`: the rule system with application
  alone, the least that permits it, and its grammar.
* `CCG.toApplication`: the derivation by application over the types that a derivation is.
* `CCG.toApplicationFrames`: the frames of application that the frames of the grammar are, as a
  map of quivers, whose map of paths takes contexts to contexts.

## Main results

* `CCG.realize_toApplication`: the derivation by application has the same value.
* `CCG.toApplication_plug`, `CCG.realize_toApplicationContext`: the map of contexts commutes
  with filling, and a context denotes the function its image denotes.

## References

* [steedman-2000]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace CCG

variable {α : Type} {B : Type}

/-- The rule system with application alone: no arguments are passed on. -/
def RuleSystem.application : RuleSystem α := fun _ _ β ↦ β = []

/-- Application is below a rule system exactly when the rule system permits application at every
category and slash. -/
theorem RuleSystem.application_le_iff {R : RuleSystem α} :
    RuleSystem.application ≤ R ↔ ∀ x a, R x a [] :=
  ⟨fun h x a ↦ h x a [] rfl, fun h x a β hβ ↦ by
    obtain rfl : β = [] := hβ
    exact h x a⟩

/-- The multimodal rule systems permit application. -/
theorem RuleSystem.application_le_multimodal (degree : ℕ) :
    RuleSystem.application ≤ RuleSystem.multimodal (α := α) degree :=
  RuleSystem.application_le_iff.2 fun _ _ ↦ ⟨Nat.zero_le _, List.Pairwise.nil, by simp⟩

variable (α) in
/-- The grammar of application: the grammar of the rule system with application alone. -/
@[reducible] def applicationGrammar : ManySorted.Language (Cat α) :=
  grammar RuleSystem.application

/-- The rules of application that apply to two categories. -/
def Rule.applications [DecidableEq α] (l r : Cat α) :
    List (Σ c, Rule (RuleSystem.application (α := α)) l r c) :=
  (match l with
    | .slash .right x m y => if h : y = r then
        [Eq.rec (motive := fun z _ ↦ Σ c, Rule RuleSystem.application (.slash .right x m y) z c)
          ⟨x, (Rule.forward (x := x) (y := y) (m := m) [] rfl :
            Rule RuleSystem.application (.slash .right x m y) y x)⟩ h]
      else []
    | _ => []) ++
  (match r with
    | .slash .left x m y => if h : y = l then
        [Eq.rec (motive := fun z _ ↦ Σ c, Rule RuleSystem.application z (.slash .left x m y) c)
          ⟨x, (Rule.backward (x := x) (y := y) (m := m) [] rfl :
            Rule RuleSystem.application y (.slash .left x m y) x)⟩ h]
      else []
    | _ => [])

theorem Rule.mem_applications [DecidableEq α] {l r c : Cat α}
    (f : Rule (RuleSystem.application (α := α)) l r c) : ⟨c, f⟩ ∈ Rule.applications l r := by
  cases f with
  | forward β h =>
    obtain rfl : β = [] := h
    simp [Rule.applications, Cat.pushArgs]
  | backward β h =>
    obtain rfl : β = [] := h
    simp [Rule.applications, Cat.pushArgs]

instance [DecidableEq α] : (applicationGrammar α).LocallyFinite :=
  .mk₂ (fun _ ↦ []) Rule.applications nofun Rule.mem_applications

variable (τ : α → Ty B) {W : Ty B → Type}

/-- The derivation by application over the types that a derivation of the grammar of
application is. -/
def toApplication : {σ : Signature (Cat α)} →
    (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) σ →
    (application (B := B)).Term W (Signature.map (Cat.toTy τ) σ)
  | _, .var x => .var x
  | _, .func (σ := .prod (.of _) (.of _)) f r =>
    match f with
    | .forward [] _ => .func Application.fa (toApplication r)
    | .backward [] _ => .func Application.ba (toApplication r)
    | .forward (_ :: _) h => nomatch h
    | .backward (_ :: _) h => nomatch h
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => .prod (toApplication a) (toApplication b)
  | _, .nil => .nil

variable {D : B → Type} (ρ : ∀ {a : Ty B}, W a → a.Dom D)

variable (D) in
/-- The structure of the grammar of application on the domains of the types of the categories. -/
abbrev applicationStructure : (applicationGrammar α).Structure fun c ↦ (c.toTy τ).Dom D :=
  inferInstance

/-- The derivation by application has the value of the derivation. -/
theorem realize_toApplication : ∀ {σ : Signature (Cat α)}
    (t : (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) σ),
    (toApplication τ t).realize inferInstance ρ =
      Signature.Interpret.toMap (Cat.toTy τ) (Ty.Dom D) σ
        (t.realize (applicationStructure τ D) fun {_} x ↦ ρ x)
  | _, .var _ => rfl
  | _, .func (σ := .prod (.of _) (.of _)) f r => by
    have ih := realize_toApplication r
    cases f with
    | forward β h =>
      obtain rfl : β = [] := h
      simp only [toApplication, Term.realize, ih]
      rfl
    | backward β h =>
      obtain rfl : β = [] := h
      simp only [toApplication, Term.realize, ih]
      rfl
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => Prod.ext (realize_toApplication a) (realize_toApplication b)
  | _, .nil => rfl

/-! ### Contexts -/

/-- The frame of application that a frame of the grammar is. -/
def toApplicationFrame : (σ : Signature (Cat α)) → (s c : Cat α) →
    (applicationGrammar α).Functions σ c → (p : σ.Place s) →
    p.Others (fun a ↦ (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) (.of a)) →
    Frame (application (B := B)) W (s.toTy τ) (c.toTy τ)
  | .prod (.of l) (.of r), _, _, f, .left .here, o =>
    match l, r, f, o with
    | _, _, .forward [] _, o => argRight (toApplication τ o.2)
    | _, _, .backward [] _, o => fnRight (toApplication τ o.2)
    | _, _, .forward (_ :: _) h, _ => nomatch h
    | _, _, .backward (_ :: _) h, _ => nomatch h
  | .prod (.of l) (.of r), _, _, f, .right .here, o =>
    match l, r, f, o with
    | _, _, .forward [] _, o => fnLeft (toApplication τ o.1)
    | _, _, .backward [] _, o => argLeft (toApplication τ o.1)
    | _, _, .forward (_ :: _) h, _ => nomatch h
    | _, _, .backward (_ :: _) h, _ => nomatch h
  | .of _, _, _, f, _, _ => nomatch f
  | .nil, _, _, f, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _ => nomatch f

theorem toApplication_frame_plug : ∀ (σ : Signature (Cat α)) (s c : Cat α)
    (f : (applicationGrammar α).Functions σ c) (p : σ.Place s)
    (o : p.Others fun a ↦ (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) (.of a))
    (d : (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) (.of s)),
    toApplication τ (.func f (.ofArgs σ (p.fill o d))) =
      Frame.plug (toApplicationFrame τ σ s c f p o) (toApplication τ d)
  | .prod (.of l) (.of r), _, c, f, .left .here, _, _ => by
    change Rule _ l r c at f
    cases f with
    | forward β h => obtain rfl : β = [] := h; rfl
    | backward β h => obtain rfl : β = [] := h; rfl
  | .prod (.of l) (.of r), _, c, f, .right .here, _, _ => by
    change Rule _ l r c at f
    cases f with
    | forward β h => obtain rfl : β = [] := h; rfl
    | backward β h => obtain rfl : β = [] := h; rfl
  | .of _, _, _, f, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _ => nomatch f

theorem realize_toApplicationFrame : ∀ (σ : Signature (Cat α)) (s c : Cat α)
    (f : (applicationGrammar α).Functions σ c) (p : σ.Place s)
    (o : p.Others fun a ↦ (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) (.of a))
    (x : (s.toTy τ).Dom D),
    Frame.realize (inferInstance : (application (B := B)).Structure (Ty.Dom D)) ρ
        (toApplicationFrame τ σ s c f p o) x =
      (applicationStructure τ D).funMap f
        (p.fill (.map (fun _ t ↦ t.realize (applicationStructure τ D) fun {_} x ↦ ρ x) p o) x)
  | .prod (.of l) (.of r), _, c, f, .left .here, o, x => by
    change Rule _ l r c at f
    cases f with
    | forward β h =>
      obtain rfl : β = [] := h
      exact congrArg x (realize_toApplication τ ρ o.2)
    | backward β h =>
      obtain rfl : β = [] := h
      exact congrFun (realize_toApplication τ ρ o.2) x
  | .prod (.of l) (.of r), _, c, f, .right .here, o, x => by
    change Rule _ l r c at f
    cases f with
    | forward β h =>
      obtain rfl : β = [] := h
      exact congrFun (realize_toApplication τ ρ o.1) x
    | backward β h =>
      obtain rfl : β = [] := h
      exact congrArg x (realize_toApplication τ ρ o.1)
  | .of _, _, _, f, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _ => nomatch f

variable (W) in
/-- The frames of application that the frames of the grammar are, as a map of quivers. -/
def toApplicationFrames :
    (applicationGrammar α).Frames (fun c ↦ W (c.toTy τ)) ⥤q (application (B := B)).Frames W where
  obj := Cat.toTy τ
  map F := toApplicationFrame τ F.σ _ _ F.func F.place F.others

variable {s c : Cat α}

/-- The context of application that a context of the grammar is. -/
abbrev toApplicationContext (C : Context (applicationGrammar α) (fun c ↦ W (c.toTy τ)) s c) :
    Context (application (B := B)) W (s.toTy τ) (c.toTy τ) :=
  (toApplicationFrames τ W).mapPath C

/-- Filling a context and then forgetting direction is forgetting direction and then filling. -/
theorem toApplication_plug (C : Context (applicationGrammar α) (fun c ↦ W (c.toTy τ)) s c)
    (d : (applicationGrammar α).Term (fun c ↦ W (c.toTy τ)) (.of s)) :
    toApplication τ (Context.plug C d) =
      Context.plug (toApplicationContext τ C) (toApplication τ d) :=
  Context.plug_mapPath (toApplicationFrames τ W) (fun d ↦ toApplication τ d)
    (fun e d ↦ toApplication_frame_plug τ e.σ _ _ e.func e.place e.others d) C d

/-- A context denotes the function that its context of application denotes. -/
theorem realize_toApplicationContext (C : Context (applicationGrammar α) (fun c ↦ W (c.toTy τ)) s c)
    (x : (s.toTy τ).Dom D) :
    Context.realize (inferInstance : (application (B := B)).Structure (Ty.Dom D)) ρ
        (toApplicationContext τ C) x =
      Context.realize (applicationStructure τ D) (fun {_} x ↦ ρ x) C x :=
  (Context.realize_mapPath (toApplicationFrames τ W) (applicationStructure τ D) (fun {_} x ↦ ρ x)
    (inferInstance : (application (B := B)).Structure (Ty.Dom D)) ρ (fun x ↦ x)
    (fun e x ↦ (realize_toApplicationFrame τ ρ e.σ _ _ e.func e.place e.others x).symm) C x).symm

end CCG
