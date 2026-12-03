module

public import Linglib.Data.Examples.Gloss
public import Linglib.Data.Examples.Huumo2020
public import Linglib.Languages.Finnish.Case
public import Linglib.Semantics.Aspect.AspectualClass
public import Linglib.Semantics.Mereology.Unbounded

/-!
# Huumo (2020): Layers of (Un)boundedness

A Finnish object with a quantifier describes events at two levels: the component events, each
with one entity, and the higher-order event they make up. The case of the object noun concerns the
component events, which culminate when it is accusative. The quantifier concerns the higher-order
event, which culminates when the quantity the quantifier delimits is bounded, whether or not the
component events do. A time-frame adverbial, in the inessive, measures a telic event and a temporal
measure phrase, in the accusative, an atelic one, at the higher-order level or, with a number
quantifier, at the level of the component events.

The account derives which time adverbials the paper's clauses accept exactly when the quantity of
*paljon* 'a lot of' and *usea* 'a number of' counts as bounded. That quantity, the pluralities of
at least `k` individuals for some `k` of two or more, is bounded in Kiparsky's sense among any
number of individuals, being cumulative but not divisive. It is quantized only where at most `k`
individuals exist. No assignment of a single telicity to each kind of object derives the
adverbials, since a partitive object with a number quantifier accepts both.

## Implementation notes

* Huumo's "bounded (quantized)" is formalized as the negation of `Mereology.IsUnbounded`.
* The case of the object and of the adverbial are read off the gloss line, at the nouns the rows
  mark, through the paper's abbreviations. The class of the quantifier is a column of
  the rows.
* Only number quantifiers distribute an adverbial over the component events.

## TODO

* *paljon* and *usea* have no entries: there is no Finnish quantifier fragment for the class of a
  quantifier to be read from.

## References

* [huumo-2020]
* [kiparsky-1998]
-/

@[expose] public section

namespace Huumo2020

open Mereology Examples
open Aspect (Telicity)

/-- The telicity a time adverbial selects, by the case of its noun: a time-frame adverbial, 'in an
hour', is in the inessive and measures a telic event, and a temporal measure phrase, 'for an
hour', is in the accusative and measures an atelic one. -/
def selected : Finnish.Case → Option Telicity
  | .ine => some .telic
  | .acc => some .atelic
  | _ => none

/-- A clause by the class of its object's quantifier, the case of its object noun and the
telicity its time adverbial selects. -/
structure Clause where
  quantifier : ObjectQuantifier
  case : Finnish.Case
  adverbial : Telicity
  deriving DecidableEq, Repr

namespace Clause

variable (bounded : Prop) (c : Clause)

/-- The component events culminate when the object noun is accusative. -/
def ComponentCulminates : Prop := c.case = .acc

/-- The higher-order event of a quantified object culminates when the quantity the quantifier
delimits is bounded. Without a quantifier there is one level. -/
def Culminates : Prop :=
  if c.quantifier = .none then c.ComponentCulminates else bounded

/-- The adverbial fits the clause: it selects a telic event exactly when the event it measures
culminates, either the higher-order event or, under a number quantifier, each component event. -/
def Accepts : Prop :=
  (c.adverbial = .telic ↔ c.Culminates bounded) ∨
    (c.quantifier = .number ∧ (c.adverbial = .telic ↔ c.ComponentCulminates))

instance [Decidable bounded] : Decidable (c.Accepts bounded) := by
  unfold Accepts Culminates ComponentCulminates; infer_instance

end Clause

/-- The paper's abbreviations for the cases of an object and of a time adverbial. -/
def caseLabels : List (List Char × Finnish.Case) :=
  [("ACC".toList, .acc), ("PAR".toList, .part), ("INE".toList, .ine)]

/-- The case the gloss line gives the noun a row marks with `l`. -/
def case? (e : Datum) (l : SpanLabel) : Option Finnish.Case := do
  let s ← e.spans.find? (label? · = some l)
  let w ← (s.words e).head?
  w.labels.findSome? (caseLabels.lookup ·)

/-- A row read through the paper's terms. -/
def Clause.ofDatum (e : Datum) : Option Clause := do
  pure ⟨← objectQuantifier e, ← case? e .object, ← (case? e .adverbial).bind selected⟩

/-- The account fits the paper's diagnostics, all 14 read, when the quantity of a quantifier
counts as bounded or not as `bounded` says. -/
def Fits (bounded : Prop) [Decidable bounded] : Prop :=
  Datum.Checks Clause.ofDatum (fun c ↦ .ofProp (c.Accepts bounded)) Examples.all 14

instance (bounded : Prop) [Decidable bounded] : Decidable (Fits bounded) :=
  inferInstanceAs (Decidable (Datum.Checks _ _ _ _))

private theorem fits_congr {p q : Prop} [ip : Decidable p] [iq : Decidable q] (h : p ↔ q) :
    Fits p ↔ Fits q := by
  obtain rfl : p = q := propext h
  obtain rfl : ip = iq := Subsingleton.elim _ _
  rfl

/-- The account derives which time adverbials the paper's clauses accept exactly when the
quantity a quantifier delimits is bounded. -/
theorem fits_iff (bounded : Prop) [Decidable bounded] : Fits bounded ↔ bounded := by
  by_cases h : bounded
  · exact iff_of_true ((fits_congr (iff_true_intro h)).2 (by decide +kernel)) h
  · exact iff_of_false
      (fun hf ↦ absurd ((fits_congr (iff_false_intro h)).1 hf) (by decide +kernel)) h

section Quantity

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- With Kiparsky's boundedness the account derives the diagnostics among any number of
individuals: a quantity of at least `k`, for `k` at least two, is bounded. -/
theorem fits_not_isUnbounded (hk : 2 ≤ k)
    [Decidable (IsUnbounded (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)))] :
    Fits (¬ IsUnbounded (Finset.card ⁻¹' Set.Ici k : Set (Finset ι))) :=
  (fits_iff _).2 (not_isUnbounded_card_preimage_Ici hk)

/-- With quantization for boundedness the account derives the diagnostics only where at most `k`
individuals exist, so that one number of them is at least `k`. -/
theorem fits_qua_iff [Decidable (QUA (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)))] :
    Fits (QUA (Finset.card ⁻¹' Set.Ici k : Set (Finset ι))) ↔ Fintype.card ι ≤ k :=
  (fits_iff _).trans qua_card_preimage_Ici_iff

end Quantity

/-- No single level derives the diagnostics: on no assignment of a telicity to the quantifiers
and cases is a clause acceptable exactly when its adverbial selects that telicity. A partitive
object with a number quantifier accepts both adverbials. -/
theorem not_exists_telicity :
    ¬ ∃ telicity : ObjectQuantifier → Finnish.Case → Telicity, ∀ e ∈ Examples.all,
      ∀ c ∈ Clause.ofDatum e,
        (e.judgment.band = .accepted ↔ c.adverbial = telicity c.quantifier c.case) := by
  rintro ⟨telicity, h⟩
  have h34 := h ex_34 (by decide) ⟨.number, .part, .telic⟩ (by decide +kernel)
  have h35 := h ex_35 (by decide) ⟨.number, .part, .atelic⟩ (by decide +kernel)
  exact absurd ((h34.1 (by decide)).trans (h35.1 (by decide)).symm) (by decide)

end Huumo2020
