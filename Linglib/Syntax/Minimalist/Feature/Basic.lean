/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Plurality.NumberFeatures
public import Linglib.Syntax.Feature.Agreement
public import Linglib.Syntax.Feature.Slot
public import Linglib.Syntax.Feature.Person.Decomposition

/-!
# Features for Minimalist Agree

This file defines the feature dimensions that Agree checks and the feature bundles of lexical
items. A dimension is a feature of the agreement bundle (`Agreement.Feature`), one of Harbour's person or
number features (`Person.Feature`, `Number.Feature`), or one of [±wh], [±tense], [Infl], [obl] and
the [E] of a head whose complement is elided. A dimension takes its values from the type that
already defines them; Harbour's features take values in `Bool`, and [E] is privative, with the
single value `()`. A feature bundle has a checking slot (`FeatureSlot`) at each dimension, over
the flat slot of the dimension's values (`FeatureType.Slot`).

The agreement bundle of a checking bundle (`Agreement.Features`) keeps the value at each feature of
the agreement bundle and drops the other dimensions; an agreement bundle is in turn a checking
bundle that is absent where it is unspecified.

A bundle records whether each feature is valued, not whether it is interpretable. Interpretability
depends on the host as well as on the dimension: agreement features are interpretable on nouns and
uninterpretable on verbs and adjectives ([chomsky-2000]). Keeping the two apart lets a study state
the Valuation/Interpretability Biconditional of [chomsky-2001] as a hypothesis
(`PesetskyTorrego2007.Biconditional`). Interpretability is defined in
`Feature/Interpretability.lean`.

## Main definitions

* `Minimalist.FeatureType`: the dimensions.
* `Minimalist.FeatureType.Value`, `Minimalist.FeatureType.Slot`: the values of a dimension and
  its slot order.
* `Minimalist.FeatureVal`: a dimension with a value.
* `Minimalist.FeatureBundle`: a checking slot at each dimension.
* `Minimalist.FeatureBundle.agreement`: the agreement bundle of a checking bundle.
* `Minimalist.FeatureBundle.ofAgreement`: an agreement bundle as a checking bundle.

## References

* [chomsky-2000]
* [chomsky-2001]
* [adger-2003]
* [bjorkman-2011]
* [harbour-2014]
* [harbour-2016]
* [merchant-2001]
-/

@[expose] public section

namespace Minimalist

/-- The values of [Infl] ([bjorkman-2011]). The temporal or aspectual head that selects a verb
values its [Infl]: `perf` under Perf or Asp, `impf` under imperfective Asp. -/
inductive Infl where
  | perf
  | impf
  deriving Repr, DecidableEq

/-! ### Dimensions and values -/

/-- The feature dimensions that Agree checks. -/
inductive FeatureType where
  | agr (d : Agreement.Feature)
  | personFeature (f : Person.Feature)
  | numberFeature (f : Number.Feature)
  | wh | tense | infl | oblique
  /-- [E], which leaves the complement of its head unpronounced ([merchant-2001]). -/
  | ellipsis
  deriving Repr, DecidableEq, Fintype

namespace FeatureType

/-- The agreement dimension of person. -/
@[match_pattern] abbrev person : FeatureType := agr .person
/-- The agreement dimension of number. -/
@[match_pattern] abbrev number : FeatureType := agr .number
/-- The agreement dimension of gender. -/
@[match_pattern] abbrev gender : FeatureType := agr .gender
/-- The agreement dimension of case. -/
@[match_pattern] abbrev case : FeatureType := agr .case
/-- Harbour's [±participant]. -/
@[match_pattern] abbrev participant : FeatureType := personFeature .participant
/-- Harbour's [±author]. -/
@[match_pattern] abbrev author : FeatureType := personFeature .speaker
/-- Harbour's [±atomic]. -/
@[match_pattern] abbrev atomic : FeatureType := numberFeature .atomic
/-- Harbour's [±minimal]. -/
@[match_pattern] abbrev minimal : FeatureType := numberFeature .minimal
/-- Harbour's [±additive]. -/
@[match_pattern] abbrev additive : FeatureType := numberFeature .additive

/-- The dimensions as a list, since `Finset.univ.toList` is noncomputable. -/
def all : List FeatureType :=
  [person, agr .clusivity, number, gender, case, agr .definiteness, participant, author, personFeature .addressee,
   atomic, minimal, additive, wh, tense, infl, oblique, ellipsis]

theorem mem_all (t : FeatureType) : t ∈ all := by
  revert t; decide

/-- The values of a dimension. -/
@[reducible] def Value : FeatureType → Type
  | agr d => d.Value
  | personFeature _ | numberFeature _ => Bool
  | infl => Infl
  | wh | tense | oblique => Bool
  | ellipsis => Unit

instance (t : FeatureType) : DecidableEq t.Value := by
  cases t with
  | agr d => cases d <;> exact inferInstance
  | _ => exact inferInstance

instance (t : FeatureType) : Repr t.Value := by
  cases t with
  | agr d => cases d <;> exact inferInstance
  | _ => exact inferInstance

/-- The slot order of a dimension: the flat slot of its values. -/
abbrev Slot (t : FeatureType) : Type := Flat t.Value

/-- A value of a dimension as a slot. -/
def Slot.ofValue (t : FeatureType) (v : t.Value) : t.Slot := Flat.some v

/-- The value a slot holds, if it holds one. -/
def Slot.value? (t : FeatureType) (x : t.Slot) : Option t.Value := x

/-- Unification in the slot order of a dimension, `⊤` where it fails. -/
def Slot.unify (t : FeatureType) : t.Slot → t.Slot → WithTop t.Slot := Flat.unify

theorem Slot.isLUB_unify (t : FeatureType) (a b : t.Slot) :
    IsLUB ({↑a, ↑b} : Set (WithTop t.Slot)) (Slot.unify t a b) :=
  Flat.isLUB_unify a b

end FeatureType

/-- A dimension with a value, written `⟨.number, .singular⟩`. -/
abbrev FeatureVal := Σ t : FeatureType, t.Value

/-! ### Feature bundles -/

/-- A checking slot at each dimension, over the dimension's slot order. -/
abbrev FeatureBundle := (t : FeatureType) → FeatureSlot t.Slot

namespace FeatureBundle

/-- The bundle valued `v` at `t` and absent elsewhere. -/
def single (t : FeatureType) (v : t.Value) : FeatureBundle :=
  Function.update (⊥ : FeatureBundle) t ↑(FeatureType.Slot.ofValue t v)

@[simp] theorem single_self (t : FeatureType) (v : t.Value) :
    single t v t = ↑(FeatureType.Slot.ofValue t v) := by
  simp [single]

/-- The bundle with the slots in `l`, absent elsewhere. An earlier entry of `l` overrides a later
one at the same dimension. -/
def ofList (l : List (Σ t : FeatureType, FeatureSlot t.Slot)) : FeatureBundle :=
  l.foldr (fun p b ↦ Function.update b p.1 p.2) ⊥

@[simp] theorem ofList_nil : ofList [] = ⊥ := rfl

/-- The valued features of a bundle, in the order of `FeatureType.all`. -/
def valued (b : FeatureBundle) : List FeatureVal :=
  FeatureType.all.filterMap fun t ↦ (FeatureType.Slot.value? t ((b t).unbotD ⊥)).map (⟨t, ·⟩)

/-- The default bundle is absent everywhere. -/
instance : Inhabited FeatureBundle := ⟨⊥⟩

instance : DecidableEq FeatureBundle :=
  inferInstanceAs (DecidableEq ((t : FeatureType) → FeatureSlot t.Slot))

/-- A bundle is printed as its slots that are not absent. Structures with a bundle field rely on
this instance to derive `Repr`. -/
instance : Repr FeatureBundle where
  reprPrec fb _ :=
    repr <| FeatureType.all.filterMap fun t ↦
      if fb t = ⊥ then none
      else some (reprStr t, reprStr (FeatureType.Slot.value? t ((fb t).unbotD ⊥)))

/-! ### Agreement bundles -/

/-- The agreement bundle of a checking bundle, with no value at a feature that is absent or
unvalued. -/
def agreement (b : FeatureBundle) : Agreement.Features :=
  fun d ↦ (b (.agr d)).unbotD (⊥ : Flat d.Value)

@[simp] theorem agreement_apply (b : FeatureBundle) (d : Agreement.Feature) :
    b.agreement d = (b (.agr d)).unbotD (⊥ : Flat d.Value) := rfl

/-- An agreement bundle as a checking bundle, absent wherever it is unspecified. -/
def ofAgreement (c : Agreement.Features) : FeatureBundle
  | .agr d => FeatureSlot.ofSlot (β := Flat d.Value) (c d)
  | _ => ⊥

@[simp] theorem ofAgreement_agr (c : Agreement.Features) (d : Agreement.Feature) :
    ofAgreement c (.agr d) = FeatureSlot.ofSlot (β := Flat d.Value) (c d) := rfl

/-- A checking bundle made from an agreement bundle has that agreement bundle. -/
@[simp] theorem agreement_ofAgreement (c : Agreement.Features) : (ofAgreement c).agreement = c :=
  funext fun d ↦ FeatureSlot.unbotD_ofSlot (β := Flat d.Value) (c d)

theorem agreement_update_agr (b : FeatureBundle) (d : Agreement.Feature)
    (s : FeatureSlot (FeatureType.agr d).Slot) :
    agreement (Function.update b (.agr d) s) =
      Function.update b.agreement d (s.unbotD (⊥ : Flat d.Value)) := by
  funext d'
  rcases eq_or_ne d' d with rfl | hd
  · simp
  · have ht : FeatureType.agr d' ≠ .agr d := by simpa using hd
    simp [Function.update_of_ne, hd, ht]

end FeatureBundle

end Minimalist
