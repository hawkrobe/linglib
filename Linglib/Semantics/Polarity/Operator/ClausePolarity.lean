/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Operator.Basic
public import Linglib.Semantics.Polarity.Basic

/-!
# Polarity items in a clause of a given polarity

A clause of positive polarity leaves the proposition it contains as it is, and a clause of
negative polarity takes its complement. As an operator of the polarity items inside it, the
positive clause is upward entailing and licenses nothing, while the negative clause is
antimorphic: it licenses every negative polarity item and blocks every positive one. A polarity
`s` therefore admits an item when the item, if positive, finds `s` positive, and, if negative,
finds `s` negative. This is Ladd's diagnostic, which classes a negative question by the items it
admits.

## Main definitions

* `PolarityItem.Operator.ofPolarity`: the operator that the clause of a given polarity is.
* `Polarity.Admits`: a positive polarity item needs the positive polarity and a negative one the
  negative polarity.

## Main results

* `PolarityItem.Operator.admits_ofPolarity_iff`: the operator of a polarity admits an item that
  is not a free choice item exactly when the polarity admits it.

## References

* [ladd-1981]
* [zwarts-1998]
* [romero-han-2004]
-/

@[expose] public section

open PolarityItem

/-- The negativity of a clause of polarity `s`: a positive clause has no negativity, and a negative
clause is the context of clausal negation, which holds every strength. -/
def Polarity.negativity : Polarity → PolarityItem.Negativity
  | .positive => ⊥
  | .negative => .ofStrength .antimorphic

/-- The polarity `s` admits a distribution when the distribution contains a clause of that
polarity. A positive clause is in the distribution of no negative polarity item, and a negative
clause is in the distribution of no positive polarity item. -/
def Polarity.Admits (s : Polarity) (d : PolarityItem.Distribution) : Prop :=
  (s.negativity, false) ∈ d

instance (s : Polarity) (d : PolarityItem.Distribution) : Decidable (s.Admits d) :=
  inferInstanceAs (Decidable (_ ∈ d))

theorem Polarity.not_admits_positive_iff {d : PolarityItem.Distribution} :
    ¬ Polarity.positive.Admits d ↔ d.IsNPI := .rfl

theorem Polarity.not_admits_negative_iff {d : PolarityItem.Distribution} :
    ¬ Polarity.negative.Admits d ↔ d.IsPPI := .rfl

namespace PolarityItem.Operator

variable (W : Type) (s : Polarity)

/-- The operator that a clause of polarity `s` over the worlds `W` is: the identity on
propositions when `s` is positive and the complement when it is negative. -/
def ofPolarity : Operator := .ofFun fun q : Set W ↦ s • q

variable {W s}

private theorem negativity_eq_mk {L : Operator} {w : Bool} {a b : WithBot Negation.Strength}
    (hw : L.LicensesWeak ↔ w = true) (hp : L.plain = a) (he : L.enriched = b) :
    L.negativity = ⟨w, a, b⟩ := by
  classical
  subst hp he
  cases w <;> simp_all [Operator.negativity]

/-- The negativity of the operator of a polarity is the negativity of the polarity. -/
theorem negativity_ofPolarity [Nonempty W] : (ofPolarity W s).negativity = s.negativity := by
  have hne : (Set.univ : Set W) ≠ ∅ := Set.univ_nonempty.ne_empty
  cases s
  · have hH : ¬(ofPolarity W .positive).Holds .monotoneDecreasing := fun h ↦
      hne (Set.subset_empty_iff.1 (h ⟨⟩ (Set.empty_subset Set.univ)))
    have hp := plain_eq_bot (L := ofPolarity W .positive) fun _ ↦
      not_holds_of_not_holds_monotoneDecreasing hH
    exact negativity_eq_mk
      (iff_of_false (fun hw ↦ (licensesWeak_ofFun_iff.1 hw).2 fun _ _ h ↦ h)
        Bool.false_ne_true) hp hp
  · have hH (r : Negation.Strength) : (ofPolarity W .negative).Holds r := fun _ ↦
      Negation.HasStrength.of_le (t := .antimorphic)
        ⟨fun _ _ ↦ Set.compl_union _ _, fun _ ↦ rfl⟩ le_top
    have hp := plain_eq_coe (L := ofPolarity W .negative) (s₀ := .antimorphic) fun r ↦
      ⟨fun _ ↦ r.le_antimorphic, fun _ ↦ hH r⟩
    exact negativity_eq_mk
      (iff_of_true (licensesWeak_ofFun_iff.2 ⟨hH .monotoneDecreasing ⟨⟩, fun hm ↦
        hne (Set.subset_empty_iff.1 (by simpa using hm (Set.empty_subset Set.univ)))⟩) rfl)
      hp hp

/-- The operator of a polarity admits a distribution exactly when the polarity admits it. -/
theorem admits_ofPolarity_iff [Nonempty W] {d : Distribution} :
    (ofPolarity W s).Admits d ↔ s.Admits d := by
  have hf : ¬(ofPolarity W s).LicensesFreeChoice := id
  simp [Admits, negativity_ofPolarity, Polarity.Admits, hf]

end PolarityItem.Operator
