/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Hom.Basic
public import Linglib.Core.Data.Part

/-!
# Tonal root nodes

A tonal root node stands for one level tone. It has a value, or none, for each of two binary
features: [upper], which divides the pitch range into an upper and a lower register, and
[raised], which divides each register into a higher and a lower tone. The four full
specifications are four tone heights. Root nodes are ordered by extension: `t ≤ t'` when `t'`
has every value that `t` has, so the node with no values is the least and the four heights are
the maximal ones.

## Main definitions

* `Tone.TRN`: a tonal root node.
* `Tone.TRN.superHigh`, `Tone.TRN.H`, `Tone.TRN.M`, `Tone.TRN.L`: the four tone heights.
* `Tone.TRN.toProdHom`: the embedding of root nodes into pairs of partial values, which induces
  their order.

## Implementation notes

The heights are named as a system of four level tones is transcribed, the three lower ones as
high, mid and low. Which specification a tone of a given language has is an analysis of that
language: a system of three tones lacks one of the four heights, and each choice of the missing
one is a different analysis. Laal's is the one that lacks `superHigh`.

A root node holds its feature values. A feature that two nodes share after spreading is two
equal values here, not one feature linked to both.

[upper] is a choice of register. The register features of register tier theory, which shift the
register relative to the one before, are a different object and are not defined here.

## References

* [yip-1980]
* [pulleyblank-1986]
* [snider-1999]
* [lionnet-2022]
-/

@[expose] public section

namespace Tone

/-- A tonal root node has a value `+` (`some true`), `−` (`some false`) or none for each of the
register feature [upper] of [yip-1980] and the feature [raised], [pulleyblank-1986]'s name for
her [high]. The root node is [snider-1999]'s. -/
structure TRN where
  /-- The value for [upper], `+` in the upper register. -/
  upper : Option Bool
  /-- The value for [raised], `+` for the higher tone of its register. -/
  raised : Option Bool
  deriving DecidableEq, Repr, Inhabited

namespace TRN

variable {t t' : TRN}

/-- The node with no feature values. -/
@[match_pattern] def empty : TRN := ⟨none, none⟩

/-- `[+upper, +raised]`, the highest of the four tone heights ([lionnet-2022] ex. 1), which
Laal lacks (ex. 51). -/
@[match_pattern] def superHigh : TRN := ⟨some true, some true⟩

/-- High, `[+upper, -raised]` ([lionnet-2022] ex. 1 and, for Laal, ex. 51). -/
@[match_pattern] def H : TRN := ⟨some true, some false⟩

/-- Mid, `[-upper, +raised]` ([lionnet-2022] ex. 1 and, for Laal, ex. 51). -/
@[match_pattern] def M : TRN := ⟨some false, some true⟩

/-- Low, `[-upper, -raised]` ([lionnet-2022] ex. 1 and, for Laal, ex. 51). -/
@[match_pattern] def L : TRN := ⟨some false, some false⟩

/-! ### Extension -/

/-- The two feature values of a node as partial values, the injection that induces the order on
root nodes. -/
def toProd (t : TRN) : Part Bool × Part Bool := (t.upper, t.raised)

theorem toProd_injective : Function.Injective toProd := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
  rw [TRN.mk.injEq]
  exact ⟨Part.ofOption_injective (congrArg Prod.fst h),
    Part.ofOption_injective (congrArg Prod.snd h)⟩

/-- Root nodes are ordered by extension: `t ≤ t'` when `t'` has every feature value that `t`
has. -/
instance : PartialOrder TRN := .lift toProd toProd_injective

theorem le_iff :
    t ≤ t' ↔ (t.upper : Part Bool) ≤ t'.upper ∧ (t.raised : Part Bool) ≤ t'.raised :=
  Iff.rfl

instance : DecidableLE TRN := fun _ _ ↦ decidable_of_iff _ le_iff.symm

/-- `toProd` as an order embedding. -/
@[simps!] def toProdHom : TRN ↪o Part Bool × Part Bool :=
  OrderEmbedding.ofMapLEIff toProd fun _ _ ↦ Iff.rfl

/-- The node with no feature values is the least. -/
instance : OrderBot TRN where
  bot := empty
  bot_le _ := le_iff.2 ⟨bot_le, bot_le⟩

theorem bot_eq_empty : (⊥ : TRN) = empty := rfl

end TRN

end Tone
