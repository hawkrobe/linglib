/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Context
public import Linglib.Core.Order.BoundedOrder.MapsBounds
public import Mathlib.Algebra.GroupWithZero.Prod
public import Linglib.Logic.Natural.ProjectivitySignature
public import Linglib.Semantics.Composition.Frame
public import Linglib.Semantics.Composition.Interpret

/-!
# The class of a context

A *system of classes* of functions takes its classes from a monoid with zero. Each class holds
of some functions between the Boolean algebras of the types that end in truth values: the zero
of every function, the unit of the identity and of evaluation at an argument, and the product of
two classes of the composite of functions they hold of. A word has classes in its successive
arguments, and so has every term: a word those its entry gives, and an application those of its
function after the first.

A frame of application has a class. When its hole is the function, the frame applies the hole to
the term beside it, and its class is the unit. When its hole is the argument, its class is the
first of the classes of the function beside it. The class of a context is the product of the
classes of its frames, so the class of a composite is the product of the classes, and it holds of
the function the context denotes. For a sentence with a word marked, this is a class of the
sentence as a function of the meaning of the word.

The projectivity signatures are such a system, a signature holding of the maps of its function
class. So are the signs, the unit holding of the functions that keep the bounds and its opposite
of those that swap them, and so are the pairs of classes of two systems.

## Main definitions

* `Interpreter.FunctionClasses`: a system of classes of functions.
* `Interpreter.Signed`: a value is in the listed classes in its successive arguments.
* `Interpreter.classes`: the classes of a term in its successive arguments.
* `Interpreter.frameClass`, `Interpreter.contextClass`: the class of a frame, and of a context.

## Main results

* `Interpreter.contextClass_comp`: the class of a composite is the product of the classes.
* `Interpreter.contextClass_sound`: the class of a context holds of the function it denotes.

## Implementation notes

* The class of a frame from a type without an algebra to a type with one is the zero, so the
  class of a context through such a type is the zero and no condition on the types along the
  path is needed.
* The class of a context holds of its function and need not be the strongest that does: it is
  computed from the classes the entries list. A pair of a signature and a sign says more than
  the signature: a monotone map that keeps distinct bounds is not antitone.

## References

* [icard-2012]
* [heim-kratzer-1998]
-/

@[expose] public section

open ManySorted ManySorted.Language NaturalLogic

namespace Interpreter

variable {B : Type} {W : Ty B → Type} {Γ : ℕ → Ty B} {D : B → Type}

/-- A system of classes of functions between the algebras of the types that have them, the
classes being the elements of a monoid with zero: the zero holds of every function, the unit
holds of the identity and of evaluation at an argument, and the product of two classes holds of
the composite of functions they hold of. -/
class FunctionClasses (M : Type) [MonoidWithZero M] (D : B → Type) where
  /-- A class holds of a function between the algebras of two types. -/
  Holds {a b : Ty B} (ha : a.Conjoinable) (hb : b.Conjoinable) : M → (a.Dom D → b.Dom D) → Prop
  /-- The zero holds of every function. -/
  holds_zero {a b : Ty B} (ha : a.Conjoinable) (hb : b.Conjoinable) (F : a.Dom D → b.Dom D) :
    Holds ha hb 0 F
  /-- The unit holds of the identity. -/
  holds_one_id {a : Ty B} (ha : a.Conjoinable) : Holds ha ha 1 id
  /-- The unit holds of evaluation at an argument. -/
  holds_one_eval {a b : Ty B} (hb : b.Conjoinable) (v : a.Dom D) :
    Holds (a := a ⇒ b) hb hb 1 fun f ↦ f v
  /-- The product of two classes holds of the composite. -/
  holds_mul_comp {a b c : Ty B} {ha : a.Conjoinable} {hb : b.Conjoinable} {hc : c.Conjoinable}
    {ψ φ : M} {g : b.Dom D → c.Dom D} {f : a.Dom D → b.Dom D} :
    Holds hb hc ψ g → Holds ha hb φ f → Holds ha hc (ψ * φ) (g ∘ f)

variable {M : Type} [MonoidWithZero M]

section Holds

variable (D) [FunctionClasses M D]

/-- The class `φ` holds of a map between the algebras of two conjoinable types. -/
abbrev HoldsAt {τ a : Ty B} (hτ : τ.Conjoinable) (ha : a.Conjoinable) (φ : M)
    (F : τ.Dom D → a.Dom D) : Prop :=
  FunctionClasses.Holds hτ ha φ F

/-- A value is in the listed classes in its successive arguments, at every value of the earlier
ones, wherever the types have algebras. -/
def Signed : List M → (a : Ty B) → a.Dom D → Prop
  | [], _, _ => True
  | σ :: σs, .fn a b, f =>
    (∀ (ha : a.Conjoinable) (hb : b.Conjoinable), HoldsAt D ha hb σ f) ∧ ∀ x, Signed σs b (f x)
  | _ :: _, .t, _ | _ :: _, .base _, _ | _ :: _, .comp _ _, _ => True

variable {D} {τ : Ty B} (hτ : τ.Conjoinable)

theorem holdsAt_zero {a : Ty B} (ha : a.Conjoinable) (F : τ.Dom D → a.Dom D) :
    HoldsAt D hτ ha (0 : M) F :=
  FunctionClasses.holds_zero hτ ha F

theorem holdsAt_eval {a b : Ty B} (hb : b.Conjoinable) {φ : M}
    {F : τ.Dom D → (a ⇒ b).Dom D} (hF : HoldsAt D hτ (a := a ⇒ b) hb φ F) (v : a.Dom D) :
    HoldsAt D hτ hb φ fun x ↦ F x v := by
  have := FunctionClasses.holds_mul_comp (FunctionClasses.holds_one_eval (M := M) hb v) hF
  rwa [one_mul] at this

end Holds

/-! ### Classes -/

variable (M) in
/-- The classes of the terms of a shape. -/
def Classes : Signature (Ty B) → Type
  | .nil => PUnit
  | .of _ => List M
  | .prod σ τ => Classes σ × Classes τ

/-- The classes of the result of a rule of application: those of the function after its first. -/
def Classes.ofRule : (σ : Signature (Ty B)) → (u : Ty B) →
    (application (B := B)).Functions σ u → Classes M σ → List M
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

variable (sigs : ∀ {a : Ty B}, W a → List M)

/-- The classes of a term in its successive arguments. -/
def classes : {σ : Signature (Ty B)} → (application (B := B)).Term (Leaf W Γ) σ → Classes M σ
  | _, .var (.word x) => sigs x
  | _, .var (.trace _) => []
  | _, .func f r => Classes.ofRule _ _ f (classes r)
  | _, .prod a b => (classes a, classes b)
  | _, .nil => PUnit.unit

/-- The class of a frame of application: the first class of the function when the hole is its
argument, and the class of a morphism when the hole is the function. -/
def frameSignature : (σ : Signature (Ty B)) → (s u : Ty B) →
    (application (B := B)).Functions σ u → (p : σ.Place s) →
    p.Others (fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a)) → M
  | .prod (.of l) (.of r'), _, _, f, .left .here, o =>
    match l, r', f, o with
    | _, _, .fa, _ => 1
    | a, _, .ba, o => if a.Conjoinable then (classes sigs o.2).headD 0 else 0
  | .prod (.of l) (.of r'), _, _, f, .right .here, o =>
    match l, r', f, o with
    | _, a, .fa, o => if a.Conjoinable then (classes sigs o.1).headD 0 else 0
    | _, _, .ba, _ => 1
  | .of _, _, _, f, _, _ => nomatch f
  | .nil, _, _, f, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _ => nomatch f

variable (D) [FunctionClasses M D]

theorem Signed.tail {l : List M} {a b : Ty B} {f : (a ⇒ b).Dom D}
    (h : Signed D l (a ⇒ b) f) (x : a.Dom D) : Signed D l.tail b (f x) := by
  cases l with
  | nil => trivial
  | cons σ σs => exact h.2 x

theorem Signed.head {l : List M} {a b : Ty B} {f : (a ⇒ b).Dom D}
    (h : Signed D l (a ⇒ b) f) (ha : a.Conjoinable) (hb : b.Conjoinable) :
    HoldsAt D ha hb (l.headD 0) f := by
  cases l with
  | nil => exact holdsAt_zero ha hb f
  | cons σ σs => exact h.1 ha hb

/-- Values of a shape are in the classes of the shape. -/
def SignedAll : (σ : Signature (Ty B)) → Classes M σ → σ.Interpret (Ty.Dom D) → Prop
  | .nil, _, _ => True
  | .of a, l, v => Signed D l a v
  | .prod σ τ, c, v => SignedAll σ c.1 v.1 ∧ SignedAll τ c.2 v.2

theorem Classes.ofRule_signed : ∀ (σ : Signature (Ty B)) (u : Ty B)
    (f : (application (B := B)).Functions σ u) (c : Classes M σ) (v : σ.Interpret (Ty.Dom D)),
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
    · exact holdsAt_eval hs ht (F := id) (FunctionClasses.holds_one_id _) _
    · show HoldsAt D hs ht (if _ then _ else _) _
      simp only [hs, ↓reduceIte]
      exact (signedAll_classes hρ o.2).head D hs ht
  | .prod (.of l) (.of r'), _, u, f, .right .here, o, hs, ht => by
    change Application l r' u at f
    cases f
    · show HoldsAt D hs ht (if _ then _ else _) _
      simp only [hs, ↓reduceIte]
      exact (signedAll_classes hρ o.1).head D hs ht
    · exact holdsAt_eval hs ht (F := id) (FunctionClasses.holds_one_id _) _
  | .of _, _, _, f, _, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _, _ => nomatch f

theorem frameSignature_eq_zero : ∀ (σ : Signature (Ty B)) (s u : Ty B)
    (f : (application (B := B)).Functions σ u) (p : σ.Place s)
    (o : p.Others fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a)),
    ¬s.Conjoinable → u.Conjoinable → frameSignature sigs σ s u f p o = 0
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
    M :=
  frameSignature sigs F.σ s u F.func F.place F.others

variable (sigs) in
/-- The class of a context: the product of the classes of its frames, outermost first. -/
def contextClass {s : Ty B} : {u : Ty B} → Context (application (B := B)) (Leaf W Γ) s u →
    M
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
    {φ : M} {G : s.Dom D → b.Dom D} (hs : s.Conjoinable)
    (hG : ∀ hb : b.Conjoinable, HoldsAt D hs hb φ G) (ht : u.Conjoinable) :
    HoldsAt D hs ht (frameClass sigs F * φ) (F.realize inferInstance ρ ∘ G) := by
  by_cases hb : b.Conjoinable
  · have h1 := frameSignature_sound hρ F.σ b u F.func F.place F.others hb ht
    exact FunctionClasses.holds_mul_comp h1 (hG hb)
  · rw [frameClass, frameSignature_eq_zero _ _ _ _ _ _ hb ht, zero_mul]
    exact holdsAt_zero hs ht _

/-- The class of a context holds of the function the context denotes. -/
theorem contextClass_sound (hρ : ∀ {a : Ty B} (x : W a), Signed D (sigs x) a (ρ (.word x)))
    {s : Ty B} (hs : s.Conjoinable) :
    ∀ {u : Ty B} (C : Context (application (B := B)) (Leaf W Γ) s u) (ht : u.Conjoinable),
      HoldsAt D hs ht (contextClass sigs C) (Context.realize inferInstance ρ C)
  | _, .nil, _ => FunctionClasses.holds_one_id hs
  | _, .cons C F, ht =>
    frameClass_comp_sound hρ F hs (fun hb ↦ contextClass_sound hρ hs C hb) ht

/-! ### The frames of application -/

section Frames

variable {a b : Ty B}

variable (sigs : ∀ {a : Ty B}, W a → List M)

@[simp]
theorem frameClass_fnLeft (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    frameClass sigs (fnLeft f) = if a.Conjoinable then (classes sigs f).headD 0 else 0 := rfl

@[simp]
theorem frameClass_fnRight (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b))) :
    frameClass sigs (fnRight f) = if a.Conjoinable then (classes sigs f).headD 0 else 0 := rfl

@[simp]
theorem frameClass_argRight (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    frameClass sigs (argRight (b := b) x) = 1 := rfl

@[simp]
theorem frameClass_argLeft (x : (application (B := B)).Term (Leaf W Γ) (.of a)) :
    frameClass sigs (argLeft (b := b) x) = 1 := rfl

end Frames

/-! ### Projectivity signatures -/

/-- The projectivity signatures are classes of functions: a signature holds of the maps of its
function class. -/
instance : FunctionClasses ProjectivitySignature D where
  Holds ha hb φ F :=
    letI := Ty.Dom.completeBooleanAlgebra D _ ha
    letI := Ty.Dom.completeBooleanAlgebra D _ hb
    φ.HoldsFor F
  holds_zero ha hb F := by
    let := Ty.Dom.completeBooleanAlgebra D _ ha
    let := Ty.Dom.completeBooleanAlgebra D _ hb
    exact ProjectivitySignature.holdsFor_top F
  holds_one_id ha := by
    let := Ty.Dom.completeBooleanAlgebra D _ ha
    exact ProjectivitySignature.holdsFor_addMult_id
  holds_one_eval hb v := by
    let := Ty.Dom.completeBooleanAlgebra D _ hb
    exact ProjectivitySignature.holdsFor_addMult_iff.2 ⟨⟨fun _ _ ↦ rfl, rfl⟩, fun _ _ ↦ rfl, rfl⟩
  holds_mul_comp {_ _ _ ha hb hc} _ _ _ _ h1 h2 := by
    let := Ty.Dom.completeBooleanAlgebra D _ ha
    let := Ty.Dom.completeBooleanAlgebra D _ hb
    let := Ty.Dom.completeBooleanAlgebra D _ hc
    exact ProjectivitySignature.HoldsFor.comp h1 h2

/-! ### Bounds, and pairs of classes -/

/-- The signs are classes of functions: the unit holds of the functions that keep the bounds of
the algebras, and its opposite of those that swap them. -/
instance : FunctionClasses SignType D where
  Holds ha hb s F :=
    letI := Ty.Dom.completeBooleanAlgebra D _ ha
    letI := Ty.Dom.completeBooleanAlgebra D _ hb
    MapsBounds s F
  holds_zero _ _ _ := trivial
  holds_one_id _ := ⟨rfl, rfl⟩
  holds_one_eval _ _ := ⟨rfl, rfl⟩
  holds_mul_comp {_ _ _ ha hb hc} _ _ _ _ h1 h2 := by
    let := Ty.Dom.completeBooleanAlgebra D _ ha
    let := Ty.Dom.completeBooleanAlgebra D _ hb
    let := Ty.Dom.completeBooleanAlgebra D _ hc
    exact MapsBounds.comp h1 h2

/-- Pairs of classes of two systems are classes: a pair holds of the functions both of its
components hold of. -/
instance {N : Type} [MonoidWithZero N] [FunctionClasses N D] :
    FunctionClasses (M × N) D where
  Holds ha hb p F := FunctionClasses.Holds ha hb p.1 F ∧ FunctionClasses.Holds ha hb p.2 F
  holds_zero ha hb F := ⟨FunctionClasses.holds_zero ha hb F, FunctionClasses.holds_zero ha hb F⟩
  holds_one_id ha := ⟨FunctionClasses.holds_one_id ha, FunctionClasses.holds_one_id ha⟩
  holds_one_eval hb v :=
    ⟨FunctionClasses.holds_one_eval hb v, FunctionClasses.holds_one_eval hb v⟩
  holds_mul_comp h1 h2 :=
    ⟨FunctionClasses.holds_mul_comp h1.1 h2.1, FunctionClasses.holds_mul_comp h1.2 h2.2⟩

end Interpreter
