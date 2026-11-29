/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Context
public import Linglib.Semantics.Composition.Rules

/-!
# The frames of application

A frame of application has its hole at the function or at the argument, and the term beside the
hole on its left or on its right. These are the four frames.

## Main definitions

* `Interpreter.fnLeft`, `Interpreter.fnRight`: a function beside the hole, applied to it.
* `Interpreter.argLeft`, `Interpreter.argRight`: an argument beside the hole, the hole applied
  to it.
-/

@[expose] public section

open ManySorted ManySorted.Language

namespace Interpreter

variable {B : Type} {W : Ty B → Type} {a b : Ty B}

/-- The frame of a function on the left applied to the hole. -/
def fnLeft (f : (application (B := B)).Term W (.of (a ⇒ b))) :
    Frame (application (B := B)) W a b where
  σ := .prod (.of (a ⇒ b)) (.of a)
  func := Application.fa
  place := .right .here
  others := (f, ⟨⟩)

/-- The frame of the hole applied to an argument on its right. -/
def argRight (x : (application (B := B)).Term W (.of a)) :
    Frame (application (B := B)) W (a ⇒ b) b where
  σ := .prod (.of (a ⇒ b)) (.of a)
  func := Application.fa
  place := .left .here
  others := (⟨⟩, x)

/-- The frame of a function on the right applied to the hole. -/
def fnRight (f : (application (B := B)).Term W (.of (a ⇒ b))) :
    Frame (application (B := B)) W a b where
  σ := .prod (.of a) (.of (a ⇒ b))
  func := Application.ba
  place := .left .here
  others := (⟨⟩, f)

/-- The frame of the hole applied to an argument on its left. -/
def argLeft (x : (application (B := B)).Term W (.of a)) :
    Frame (application (B := B)) W (a ⇒ b) b where
  σ := .prod (.of a) (.of (a ⇒ b))
  func := Application.ba
  place := .right .here
  others := (x, ⟨⟩)

end Interpreter
