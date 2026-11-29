/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Context
public import Linglib.Semantics.Composition.Polarity

/-!
# The class of a context

A frame of application has a class. When its hole is the function, the frame applies the hole to
the term beside it, which is a morphism of the algebras, and its class is the unit. When its hole
is the argument, its class is the first of the classes of the function beside it. The class of a
context is the product of the classes of its frames, so the class of a composite is the product
of the classes, and it holds of the function the context denotes.

A term has classes in its successive arguments: a word those of its entry, and an application
those of its function after the first. The marking of a derivation in a trace that occurs once
is the class of the context of the trace, the terms beside the path being free of the trace with
these classes.

## Main definitions

* `Interpreter.classes`: the classes of a term in its successive arguments.
* `Interpreter.frameClass`, `Interpreter.contextClass`: the class of a frame, and of a context.

## Main results

* `Interpreter.contextClass_comp`: the class of a composite is the product of the classes.
* `Interpreter.contextClass_sound`: the class of a context holds of the function it denotes.
* `Interpreter.marking_plug`: the marking of a derivation in a trace that occurs once is the
  class of the context of the trace.

## Implementation notes

* The class of a frame from a type without an algebra to a type with one is `⊤`, the zero of the
  classes, so the class of a context through such a type is `⊤` and no condition on the types
  along the path is needed.
* The hole of a context is a place in it, not a trace read from an assignment, so soundness does
  not ask that the words ignore the trace.

## References

* [icard-2012]
-/

@[expose] public section

open ManySorted ManySorted.Language NaturalLogic

namespace Interpreter

variable {B : Type} {W : Ty B → Type} {Γ : ℕ → Ty B} {D : B → Type}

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

/-! ### The marking is the class of the context -/

/-- The classes of the terms of a shape, as markings free of the trace. -/
def Classes.toMarkings : (σ : Signature (Ty B)) → Classes σ → Markings σ
  | .nil, _ => PUnit.unit
  | .of _, l => Marking.free l
  | .prod σ τ, c => (toMarkings σ c.1, toMarkings τ c.2)

theorem Classes.ofRule_toMarkings : ∀ (σ : Signature (Ty B)) (u : Ty B)
    (f : (application (B := B)).Functions σ u) (c : Classes σ),
    Marking.ofRule σ u f (Classes.toMarkings σ c) = .free (Classes.ofRule σ u f c)
  | .prod (.of l) (.of r'), u, f, c => by
    change Application l r' u at f
    obtain ⟨c₁, c₂⟩ := c
    cases f
    · cases c₁ <;> rfl
    · cases c₂ <;> rfl
  | .of _, _, f, _ => nomatch f
  | .nil, _, f, _ => nomatch f
  | .prod .nil _, _, f, _ => nomatch f
  | .prod (.prod _ _) _, _, f, _ => nomatch f
  | .prod (.of _) .nil, _, f, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, f, _ => nomatch f

variable (sigs) (n : ℕ)

/-- A term without the trace is marked free of it, with its classes. -/
theorem marking_eq_toMarkings : ∀ {σ : Signature (Ty B)}
    (u : (application (B := B)).Term (Leaf W Γ) σ), constituents n u = [] →
      marking sigs n u = Classes.toMarkings σ (classes sigs u)
  | _, .var (.word _), _ => rfl
  | _, .var (.trace m), h => by
    by_cases hm : m = n
    · simp [constituents, hm] at h
    · show (if m = n then Marking.marked 1 else .free []) = _
      simp only [hm, ↓reduceIte]; rfl
  | _, .func f r, h => by
    have hr : constituents n r = [] := by
      by_contra hr
      apply hr
      revert h
      simp only [constituents]
      split <;> simp_all
    show Marking.ofRule _ _ f (marking sigs n r) = _
    rw [marking_eq_toMarkings r hr]
    exact Classes.ofRule_toMarkings _ _ f _
  | _, .prod a b, h => by
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.1
      (show constituents n a ++ constituents n b = [] from h)
    exact Prod.ext (marking_eq_toMarkings a ha) (marking_eq_toMarkings b hb)
  | _, .nil, _ => rfl

/-- The terms at the other places of a frame are without the trace. -/
def frameFree : (σ : Signature (Ty B)) → (s : Ty B) → (p : σ.Place s) →
    p.Others (fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a)) → Prop
  | .prod (.of _) (.of _), _, .left .here, o => constituents n o.2 = []
  | .prod (.of _) (.of _), _, .right .here, o => constituents n o.1 = []
  | _, _, _, _ => True

section Computation

variable {a b : Ty B} (f : (application (B := B)).Term (Leaf W Γ) (.of (a ⇒ b)))
  (x : (application (B := B)).Term (Leaf W Γ) (.of a))

theorem marking_fa : @Eq Marking
    (marking sigs n (.func (σ := .prod (.of (a ⇒ b)) (.of a)) (t := b) Application.fa (.prod f x)))
    (Marking.app a (marking sigs n f) (marking sigs n x)) := rfl

theorem marking_ba : @Eq Marking
    (marking sigs n (.func (σ := .prod (.of a) (.of (a ⇒ b))) (t := b) Application.ba (.prod x f)))
    (Marking.app a (marking sigs n f) (marking sigs n x)) := rfl

theorem frameSignature_fa_left (o) : frameSignature (W := W) (Γ := Γ) sigs
    (.prod (.of (a ⇒ b)) (.of a)) (a ⇒ b) b Application.fa (.left .here) o = 1 := rfl

theorem frameSignature_fa_right (o) : frameSignature (W := W) (Γ := Γ) sigs
    (.prod (.of (a ⇒ b)) (.of a)) a b Application.fa (.right .here) o =
      if a.Conjoinable then (classes sigs o.1).headD ⊤ else ⊤ := rfl

theorem frameSignature_ba_left (o) : frameSignature (W := W) (Γ := Γ) sigs
    (.prod (.of a) (.of (a ⇒ b))) a b Application.ba (.left .here) o =
      if a.Conjoinable then (classes sigs o.2).headD ⊤ else ⊤ := rfl

theorem frameSignature_ba_right (o) : frameSignature (W := W) (Γ := Γ) sigs
    (.prod (.of a) (.of (a ⇒ b))) (a ⇒ b) b Application.ba (.right .here) o = 1 := rfl

theorem Marking.app_free_marked (l : List ProjectivitySignature) (φ : ProjectivitySignature) :
    Marking.app a (.free l) (.marked φ) =
      .marked ((if a.Conjoinable then l.headD ⊤ else ⊤) * φ) := by
  cases l <;> by_cases h : a.Conjoinable <;> simp [Marking.app, h]

end Computation

/-- A frame over a constituent that depends on the trace multiplies its class. -/
theorem marking_frame : ∀ (σ : Signature (Ty B)) (s u : Ty B)
    (f : (application (B := B)).Functions σ u) (p : σ.Place s)
    (o : p.Others fun a ↦ (application (B := B)).Term (Leaf W Γ) (.of a))
    (d : (application (B := B)).Term (Leaf W Γ) (.of s)) (φ : ProjectivitySignature),
    @Eq Marking (marking sigs n d) (.marked φ) → frameFree n σ s p o →
    @Eq Marking (marking sigs n (.func f (.ofArgs σ (p.fill o d))))
      (.marked (frameSignature sigs σ s u f p o * φ))
  | .prod (.of l) (.of r'), _, u, f, .left .here, o, d, φ, hd, ho => by
    change Application l r' u at f
    have h2 : @Eq Marking (marking sigs n o.2) (.free (classes sigs o.2)) :=
      marking_eq_toMarkings sigs n o.2 ho
    cases f
    · refine (marking_fa sigs n d o.2).trans ?_
      rw [hd, h2, frameSignature_fa_left, one_mul]; rfl
    · refine (marking_ba sigs n o.2 d).trans ?_
      rw [hd, h2, frameSignature_ba_left]
      exact Marking.app_free_marked _ _
  | .prod (.of l) (.of r'), _, u, f, .right .here, o, d, φ, hd, ho => by
    change Application l r' u at f
    have h1 : @Eq Marking (marking sigs n o.1) (.free (classes sigs o.1)) :=
      marking_eq_toMarkings sigs n o.1 ho
    cases f
    · refine (marking_fa sigs n o.1 d).trans ?_
      rw [hd, h1, frameSignature_fa_right]
      exact Marking.app_free_marked _ _
    · refine (marking_ba sigs n d o.1).trans ?_
      rw [hd, h1, frameSignature_ba_right, one_mul]; rfl
  | .of _, _, _, f, _, _, _, _, _, _ => nomatch f
  | .nil, _, _, f, _, _, _, _, _, _ => nomatch f
  | .prod .nil _, _, _, f, _, _, _, _, _, _ => nomatch f
  | .prod (.prod _ _) _, _, _, f, _, _, _, _, _, _ => nomatch f
  | .prod (.of _) .nil, _, _, f, _, _, _, _, _, _ => nomatch f
  | .prod (.of _) (.prod _ _), _, _, f, _, _, _, _, _, _ => nomatch f

/-- The trace occurs in no term beside the path of a context. -/
def contextFree {s : Ty B} : {u : Ty B} → Context (application (B := B)) (Leaf W Γ) s u → Prop
  | _, .nil => True
  | _, .cons (b := b) C F => contextFree C ∧ frameFree n F.σ b F.place F.others

/-- The marking of a derivation in a trace that occurs once is the class of the context of the
trace. -/
theorem marking_plug : ∀ {u : Ty B}
    (C : Context (application (B := B)) (Leaf W Γ) (Γ n) u), contextFree n C →
      @Eq Marking (marking sigs n (Context.plug C (.var (.trace n))))
        (.marked (contextClass sigs C))
  | _, .nil, _ => by
    show (if n = n then Marking.marked 1 else .free []) = _
    simp only [↓reduceIte]; rfl
  | _, .cons C F, h =>
    marking_frame sigs n F.σ _ _ F.func F.place F.others _ _ (marking_plug C h.1) h.2

end Interpreter
