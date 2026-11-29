/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Context
public import Linglib.Logic.Natural.ProjectivitySignature
public import Linglib.Semantics.Composition.Interpret
public import Linglib.Semantics.Composition.Rules

/-!
# The class of a context

The types that end in truth values have Boolean algebras, and a function between two of them may
be monotone, antitone, additive and so on: it has a *class*, a projectivity signature. A word has
classes in its successive arguments, and so has every term: a word those its entry gives, and an
application those of its function after the first.

A frame of application has a class. When its hole is the function, the frame applies the hole to
the term beside it, which is a morphism of the algebras, and its class is the unit. When its hole
is the argument, its class is the first of the classes of the function beside it. The class of a
context is the product of the classes of its frames, so the class of a composite is the product
of the classes, and it holds of the function the context denotes. For a sentence with a word
marked, this is the class of the sentence as a function of the meaning of the word.

## Main definitions

* `Interpreter.Signed`: a value is in the listed classes in its successive arguments.
* `Interpreter.classes`: the classes of a term in its successive arguments.
* `Interpreter.frameClass`, `Interpreter.contextClass`: the class of a frame, and of a context.

## Main results

* `Interpreter.contextClass_comp`: the class of a composite is the product of the classes.
* `Interpreter.contextClass_sound`: the class of a context holds of the function it denotes.

## Implementation notes

* The class of a frame from a type without an algebra to a type with one is `⊤`, the zero of the
  classes, so the class of a context through such a type is `⊤` and no condition on the types
  along the path is needed.
* The class of a context is a class that holds of its function and not the least such: it is
  computed from the classes the entries list.

## References

* [icard-2012]
* [heim-kratzer-1998]
-/

@[expose] public section

open ManySorted ManySorted.Language NaturalLogic

namespace Interpreter

variable {B : Type} {W : Ty B → Type} {Γ : ℕ → Ty B} {D : B → Type}

section Holds

variable (D)

/-- The class `φ` holds of a map between the algebras of two conjoinable types. -/
def HoldsAt {τ a : Ty B} (hτ : τ.Conjoinable) (ha : a.Conjoinable) (φ : ProjectivitySignature)
    (F : τ.Dom D → a.Dom D) : Prop :=
  letI := Ty.Dom.completeBooleanAlgebra D τ hτ
  letI := Ty.Dom.completeBooleanAlgebra D a ha
  φ.HoldsFor F

/-- A value is in the listed classes in its successive arguments, at every value of the earlier
ones, wherever the types have algebras. -/
def Signed : List ProjectivitySignature → (a : Ty B) → a.Dom D → Prop
  | [], _, _ => True
  | σ :: σs, .fn a b, f =>
    (∀ (ha : a.Conjoinable) (hb : b.Conjoinable), HoldsAt D ha hb σ f) ∧ ∀ x, Signed σs b (f x)
  | _ :: _, .t, _ | _ :: _, .base _, _ | _ :: _, .comp _ _, _ => True

variable {D} {τ : Ty B} (hτ : τ.Conjoinable)

theorem holdsAt_top {a : Ty B} (ha : a.Conjoinable) (F : τ.Dom D → a.Dom D) :
    HoldsAt D hτ ha ⊤ F := by
  let := Ty.Dom.completeBooleanAlgebra D τ hτ
  let := Ty.Dom.completeBooleanAlgebra D a ha
  exact ProjectivitySignature.holdsFor_top F

theorem holdsAt_eval {a b : Ty B} (hb : b.Conjoinable) {φ : ProjectivitySignature}
    {F : τ.Dom D → (a ⇒ b).Dom D} (hF : HoldsAt D hτ (a := a ⇒ b) hb φ F) (v : a.Dom D) :
    HoldsAt D hτ hb φ fun x ↦ F x v := by
  let := Ty.Dom.completeBooleanAlgebra D τ hτ
  let := Ty.Dom.completeBooleanAlgebra D b hb
  have he : ProjectivitySignature.addMult.HoldsFor fun f : a.Dom D → b.Dom D ↦ f v :=
    ProjectivitySignature.holdsFor_addMult_iff.2 ⟨⟨fun _ _ ↦ rfl, rfl⟩, fun _ _ ↦ rfl, rfl⟩
  have := he.comp hF
  rwa [show ProjectivitySignature.addMult * φ = φ from one_mul φ] at this

end Holds

/-! ### Classes -/

/-- The classes of the terms of a shape. -/
def Classes : Signature (Ty B) → Type
  | .nil => PUnit
  | .of _ => List ProjectivitySignature
  | .prod σ τ => Classes σ × Classes τ

/-- The classes of the result of a rule of application: those of the function after its first. -/
def Classes.ofRule : (σ : Signature (Ty B)) → (u : Ty B) →
    (application (B := B)).Functions σ u → Classes σ → List ProjectivitySignature
  | .prod (.of l) (.of r'), _, f, r =>
    match l, r', f with
    | _, _, .fa => r.1.tail
    | _, _, .ba => r.2.tail
  | .of _, _, f, _ => nomatch f
  | .nil, _, f, _ => nomatch f
  | .prod .nil _, _, f, _ => nomatch f
  | .prod (.prod _ _) _, _, f, _ => nomatch f
  | .prod (.of _) .nil, _, f, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, f, _ => nomatch f

variable (sigs : ∀ {a : Ty B}, W a → List ProjectivitySignature)

/-- The classes of a term in its successive arguments. -/
def classes : {σ : Signature (Ty B)} → (application (B := B)).Term (Leaf W Γ) σ → Classes σ
  | _, .var (.word x) => sigs x
  | _, .var (.trace _) => []
  | _, .func f r => Classes.ofRule _ _ f (classes r)
  | _, .prod a b => (classes a, classes b)
  | _, .nil => PUnit.unit

/-- The class of a frame of application: the first class of the function when the hole is its
argument, and the class of a morphism when the hole is the function. -/
def frameSignature : (σ : Signature (Ty B)) → (s u : Ty B) →
    (application (B := B)).Functions σ u → (p : σ.Place s) →
    p.Others (fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a)) → ProjectivitySignature
  | .prod (.of l) (.of r'), _, _, f, .left .here, o =>
    match l, r', f, o with
    | _, _, .fa, _ => 1
    | a, _, .ba, o => if a.Conjoinable then (classes sigs o.2).headD ⊤ else ⊤
  | .prod (.of l) (.of r'), _, _, f, .right .here, o =>
    match l, r', f, o with
    | _, a, .fa, o => if a.Conjoinable then (classes sigs o.1).headD ⊤ else ⊤
    | _, _, .ba, _ => 1
  | .of _, _, _, f, _, _ => nomatch f
  | .nil, _, _, f, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _ => nomatch f

variable (D)

theorem Signed.tail {l : List ProjectivitySignature} {a b : Ty B} {f : (a ⇒ b).Dom D}
    (h : Signed D l (a ⇒ b) f) (x : a.Dom D) : Signed D l.tail b (f x) := by
  cases l with
  | nil => trivial
  | cons σ σs => exact h.2 x

theorem Signed.head {l : List ProjectivitySignature} {a b : Ty B} {f : (a ⇒ b).Dom D}
    (h : Signed D l (a ⇒ b) f) (ha : a.Conjoinable) (hb : b.Conjoinable) :
    HoldsAt D ha hb (l.headD ⊤) f := by
  cases l with
  | nil => exact holdsAt_top ha hb f
  | cons σ σs => exact h.1 ha hb

/-- Values of a shape are in the classes of the shape. -/
def SignedAll : (σ : Signature (Ty B)) → Classes σ → σ.Interpret (Ty.Dom D) → Prop
  | .nil, _, _ => True
  | .of a, l, v => Signed D l a v
  | .prod σ τ, c, v => SignedAll σ c.1 v.1 ∧ SignedAll τ c.2 v.2

theorem Classes.ofRule_signed : ∀ (σ : Signature (Ty B)) (u : Ty B)
    (f : (application (B := B)).Functions σ u) (c : Classes σ) (v : σ.Interpret (Ty.Dom D)),
    SignedAll D σ c v → Signed D (Classes.ofRule σ u f c) u
      ((inferInstance : (application (B := B)).Structure (Ty.Dom D)).funMap f v)
  | .prod (.of l) (.of r'), u, f, c, v, h => by
    change Application l r' u at f
    cases f
    · exact h.1.tail D v.2
    · exact h.2.tail D v.1
  | .of _, _, f, _, _, _ => nomatch f
  | .nil, _, f, _, _, _ => nomatch f
  | .prod .nil _, _, f, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, f, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, f, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, f, _, _, _ => nomatch f

variable {D} {sigs} {ρ : ∀ {a : Ty B}, Leaf W Γ a → a.Dom D}

/-- A term is in its classes when each word is in the classes its entry gives. -/
theorem signedAll_classes (hρ : ∀ {a : Ty B} (x : W a), Signed D (sigs x) a (ρ (.word x)))
    {σ : Signature (Ty B)} (u : (application (B := B)).Term (Leaf W Γ) σ) :
    SignedAll D σ (classes sigs u) (u.realize inferInstance ρ) := by
  induction u with
  | var l =>
    cases l with
    | word x => exact hρ x
    | trace m => trivial
  | func f r ih => exact Classes.ofRule_signed D _ _ f _ _ ih
  | prod a b iha ihb => exact ⟨iha, ihb⟩
  | nil => trivial

/-- The class of a frame holds of the function the frame denotes. -/
theorem frameSignature_sound (hρ : ∀ {a : Ty B} (x : W a), Signed D (sigs x) a (ρ (.word x))) :
    ∀ (σ : Signature (Ty B)) (s u : Ty B) (f : (application (B := B)).Functions σ u)
      (p : σ.Place s) (o : p.Others fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a))
      (hs : s.Conjoinable) (ht : u.Conjoinable),
      HoldsAt D hs ht (frameSignature sigs σ s u f p o) fun x ↦
        (inferInstance : (application (B := B)).Structure (Ty.Dom D)).funMap f
          (p.fill (.map (fun _ d ↦ d.realize inferInstance ρ) p o) x)
  | .prod (.of l) (.of r'), _, u, f, .left .here, o, hs, ht => by
    change Application l r' u at f
    cases f
    · exact holdsAt_eval hs ht (F := id) (by
        let := Ty.Dom.completeBooleanAlgebra D _ hs
        exact ProjectivitySignature.holdsFor_addMult_id) _
    · show HoldsAt D hs ht (if _ then _ else _) _
      simp only [hs, ↓reduceIte]
      exact (signedAll_classes hρ o.2).head D hs ht
  | .prod (.of l) (.of r'), _, u, f, .right .here, o, hs, ht => by
    change Application l r' u at f
    cases f
    · show HoldsAt D hs ht (if _ then _ else _) _
      simp only [hs, ↓reduceIte]
      exact (signedAll_classes hρ o.1).head D hs ht
    · exact holdsAt_eval hs ht (F := id) (by
        let := Ty.Dom.completeBooleanAlgebra D _ hs
        exact ProjectivitySignature.holdsFor_addMult_id) _
  | .of _, _, _, f, _, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _, _ => nomatch f

theorem frameSignature_eq_top : ∀ (σ : Signature (Ty B)) (s u : Ty B)
    (f : (application (B := B)).Functions σ u) (p : σ.Place s)
    (o : p.Others fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a)),
    ¬s.Conjoinable → u.Conjoinable → frameSignature sigs σ s u f p o = ⊤
  | .prod (.of l) (.of r'), _, u, f, .left .here, o, hs, ht => by
    change Application l r' u at f
    cases f
    · exact absurd ht hs
    · show (if _ then _ else _) = _
      simp only [hs, ↓reduceIte]
  | .prod (.of l) (.of r'), _, u, f, .right .here, o, hs, ht => by
    change Application l r' u at f
    cases f
    · show (if _ then _ else _) = _
      simp only [hs, ↓reduceIte]
    · exact absurd ht hs
  | .of _, _, _, f, _, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _, _ => nomatch f

variable (sigs) in
/-- The class of a frame. -/
def frameClass {s u : Ty B} (F : Frame (application (B := B)) (Leaf W Γ) s u) :
    ProjectivitySignature :=
  frameSignature sigs F.σ s u F.func F.place F.others

variable (sigs) in
/-- The class of a context: the product of the classes of its frames, outermost first. -/
def contextClass {s : Ty B} : {u : Ty B} → Context (application (B := B)) (Leaf W Γ) s u →
    ProjectivitySignature
  | _, .nil => 1
  | _, .cons C F => frameClass sigs F * contextClass C

@[simp]
theorem contextClass_nil {s : Ty B} :
    contextClass sigs (Quiver.Path.nil : Context (application (B := B)) (Leaf W Γ) s s) = 1 :=
  rfl

@[simp]
theorem contextClass_cons {s b u : Ty B} (C : Context (application (B := B)) (Leaf W Γ) s b)
    (F : Frame (application (B := B)) (Leaf W Γ) b u) :
    contextClass sigs (Quiver.Path.cons C F) = frameClass sigs F * contextClass sigs C :=
  rfl

/-- The class of a composite is the product of the classes. -/
theorem contextClass_comp {s u : Ty B} (C : Context (application (B := B)) (Leaf W Γ) s u) :
    ∀ {r : Ty B} (C' : Context (application (B := B)) (Leaf W Γ) u r),
      contextClass sigs (C.comp C') = contextClass sigs C' * contextClass sigs C
  | _, .nil => (one_mul _).symm
  | _, .cons C' F => (congrArg (frameClass sigs F * ·) (contextClass_comp C C')).trans
      (mul_assoc _ _ _).symm

/-- One step: a frame after a function with a class has the product of the classes. -/
theorem frameClass_comp_sound (hρ : ∀ {a : Ty B} (x : W a), Signed D (sigs x) a (ρ (.word x)))
    {s b u : Ty B} (F : Frame (application (B := B)) (Leaf W Γ) b u)
    {φ : ProjectivitySignature} {G : s.Dom D → b.Dom D} (hs : s.Conjoinable)
    (hG : ∀ hb : b.Conjoinable, HoldsAt D hs hb φ G) (ht : u.Conjoinable) :
    HoldsAt D hs ht (frameClass sigs F * φ) (F.realize inferInstance ρ ∘ G) := by
  by_cases hb : b.Conjoinable
  · have h1 := frameSignature_sound hρ F.σ b u F.func F.place F.others hb ht
    have h2 := hG hb
    let := Ty.Dom.completeBooleanAlgebra D s hs
    let := Ty.Dom.completeBooleanAlgebra D b hb
    let := Ty.Dom.completeBooleanAlgebra D u ht
    exact ProjectivitySignature.HoldsFor.comp h1 h2
  · rw [frameClass, frameSignature_eq_top _ _ _ _ _ _ hb ht, ProjectivitySignature.top_mul]
    exact holdsAt_top hs ht _

/-- The class of a context holds of the function the context denotes. -/
theorem contextClass_sound (hρ : ∀ {a : Ty B} (x : W a), Signed D (sigs x) a (ρ (.word x)))
    {s : Ty B} (hs : s.Conjoinable) :
    ∀ {u : Ty B} (C : Context (application (B := B)) (Leaf W Γ) s u) (ht : u.Conjoinable),
      HoldsAt D hs ht (contextClass sigs C) (Context.realize inferInstance ρ C)
  | _, .nil, ht => by
    let := Ty.Dom.completeBooleanAlgebra D s hs
    exact ProjectivitySignature.holdsFor_addMult_id
  | _, .cons C F, ht =>
    frameClass_comp_sound hρ F hs (fun hb ↦ contextClass_sound hρ hs C hb) ht

/-! ### The frames of application -/

section Frames

variable {a b : Ty B}

/-- The frame of a function on the left applied to the hole. -/
def fnLeft (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    Frame (application (B := B)) (Leaf W Γ) a b where
  σ := .prod (.of (a ⇒ b)) (.of a)
  func := Application.fa
  place := .right .here
  others := (f, ⟨⟩)

/-- The frame of the hole applied to an argument on its right. -/
def argRight (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    Frame (application (B := B)) (Leaf W Γ) (a ⇒ b) b where
  σ := .prod (.of (a ⇒ b)) (.of a)
  func := Application.fa
  place := .left .here
  others := (⟨⟩, x)

/-- The frame of a function on the right applied to the hole. -/
def fnRight (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    Frame (application (B := B)) (Leaf W Γ) a b where
  σ := .prod (.of a) (.of (a ⇒ b))
  func := Application.ba
  place := .left .here
  others := (⟨⟩, f)

/-- The frame of the hole applied to an argument on its left. -/
def argLeft (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    Frame (application (B := B)) (Leaf W Γ) (a ⇒ b) b where
  σ := .prod (.of a) (.of (a ⇒ b))
  func := Application.ba
  place := .right .here
  others := (x, ⟨⟩)

variable (sigs : ∀ {a : Ty B}, W a → List ProjectivitySignature)

@[simp]
theorem frameClass_fnLeft (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    frameClass sigs (fnLeft f) = if a.Conjoinable then (classes sigs f).headD ⊤ else ⊤ := rfl

@[simp]
theorem frameClass_fnRight (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    frameClass sigs (fnRight f) = if a.Conjoinable then (classes sigs f).headD ⊤ else ⊤ := rfl

@[simp]
theorem frameClass_argRight (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    frameClass sigs (argRight (b := b) x) = 1 := rfl

@[simp]
theorem frameClass_argLeft (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    frameClass sigs (argLeft (b := b) x) = 1 := rfl

end Frames

end Interpreter
