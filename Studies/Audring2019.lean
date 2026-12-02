/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Wordlist.Audring2019
public import Linglib.Morphology.ConstructionMorphology.Pattern
public import Linglib.Morphology.ConstructionMorphology.Schema
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.FinCases

/-!
# Audring (2019): Mothers or sisters? The encoding of morphological knowledge

A generalization over stored words can be encoded by a mother schema that dominates them or by
sister links, coindices between the words themselves. This file formalizes the division of labour
that [audring-2019] draws between the two in a full-entry lexicon.

A sister link states sameness. The adjectives *boyish*, *foolish* and *childish*
[share their affix and differ in their bases](##same_affix_contrast), so that no coindex between
them states what the bases have in common, which is a function. The mother `[N -ish]A` states it
with a variable. It is [the greatest description that every sister instantiates](##isGLB_ishFamily),
and the variable also carries productivity, since
[a stored word generates nothing but itself](##word_generates_iff).

The second-order schema `[N -ful]A ≈ [N -less]A` is a sister link between mother schemas, one
pattern over the positions of both whose base variables are coindexed. It
[pairs the two adjectives of one base](##fulLess_pairs_iff). The pairing is
[no product of conditions on single words](##fulLess_ne_prod), so a mother of the two schemas
cannot state it. Second-order schemas are also the subject of [booij-2019].

## Implementation notes

* The words are the CLDF forms of `Data/Wordlist/Audring2019.json`, read by `slots` as a base
  slot and an affix slot on the flat carrier. This is one tier of the paper's three; the same
  coindexation links the tiers.
* A sister link between two words is `ConstructionMorphology.Contrast`, sameness outside a set of
  slots and incompatible fillers inside it.
* Not formalized: the mother as a relational hub for a large family, the lexical mother *child*
  of *childish* and *childless*, sister schemas that are not productive in both directions
  (*clueless* without *clueful*), and the two further cases for a mother, an antonymic scale and
  the feature matrix of an inflectional paradigm.

## References

* [audring-2019]
* [booij-2019]
-/

@[expose] public section

namespace Audring2019

open ConstructionMorphology Pattern CLDF.Wordlist

/-- The morphs of a form read as a base slot and an affix slot, undefined where a morph is
missing. -/
def slots (f : Form Wordlist.Cell) (i : Fin 2) : Part String := ↑f.morphs[i.val]?

instance (f : Form Wordlist.Cell) (i : Fin 2) : Decidable (slots f i).Dom :=
  inferInstanceAs (Decidable (Part.ofOption _).Dom)

/-! ### The *-ish* family: sister links and their mother -/

/-- (8): The mother schema `[N -ish]A` has its affix pinned and its base an open variable. -/
def ishSchema : Schema (Fin 2) (Part String) := .productive fun i ↦ ↑(![none, some "ish"] i)

instance (i : Fin 2) : Decidable (ishSchema.body i).Dom :=
  inferInstanceAs (Decidable (Part.ofOption (![none, some "ish"] i)).Dom)

/-- (8): The stored family. -/
def ishFamily : Set (Fin 2 → Part String) :=
  {slots Wordlist.boyish, slots Wordlist.foolish, slots Wordlist.childish}

/-- The sisters of the *-ish* family are the same at the affix and fill the base differently, so
a sister link coindexes their affixes and cannot coindex their bases. -/
theorem same_affix_contrast : ∀ r ∈ Wordlist.Relation.rows .same_affix,
    Contrast (slots r.form) (slots r.target) {0} := by
  decide

-- (10), (11): *childish* and *childless* are sisters at the base
theorem same_stem_contrast : ∀ r ∈ Wordlist.Relation.rows .same_stem,
    Contrast (slots r.form) (slots r.target) {1} := by
  decide

-- (8): the meet of any two sisters is already the mother
theorem inf_eq_ishSchema_body : ∀ r ∈ Wordlist.Relation.rows .same_affix,
    slots r.form ⊓ slots r.target = ishSchema.body := by
  decide

-- (8): the variable of the mother stands where the sisters differ, and each base fills it
theorem ishSchema_instantiation {r : FormRelation Wordlist.Relation (Form Wordlist.Cell)}
    (hr : r ∈ Wordlist.Relation.rows .same_affix) :
    Instantiation ishSchema.body (slots r.form) {0} ∧
      Instantiation ishSchema.body (slots r.target) {0} :=
  ⟨inf_eq_ishSchema_body r hr ▸ (same_affix_contrast r hr).instantiation_inf,
    (inf_comm _ _).trans (inf_eq_ishSchema_body r hr) ▸
      (same_affix_contrast r hr).symm.instantiation_inf⟩

/-- The mother is the greatest description that every stored sister instantiates, so it states
what the family shares and nothing more. -/
theorem isGLB_ishFamily : IsGLB ishFamily ishSchema.body := by
  have h : ishSchema.body =
      slots Wordlist.boyish ⊓ (slots Wordlist.foolish ⊓ slots Wordlist.childish) := by
    decide
  exact h ▸ isGLB_pair.insert _

theorem ishSchema_relates {w : Fin 2 → Part String} (hw : w ∈ ishFamily) :
    ishSchema.Relates ishFamily w :=
  ⟨hw, isGLB_ishFamily.1 hw⟩

-- §4.1: the open variable accepts the novel *Trumpish* with nothing stored
theorem ishSchema_generates_trumpish : ishSchema.Generates ∅ (slots Wordlist.trumpish) :=
  (Schema.isProductive_productive _).generates_iff.2
    (show ishSchema.Instantiates _ by decide)

/-- A stored word, taken as a schema, generates nothing but itself, so a systematically
productive pattern needs a mother with a variable. -/
theorem word_generates_iff {Λ : Set (Fin 2 → Part String)} {u : Fin 2 → Part String} :
    ∀ f ∈ Wordlist.all, (Schema.nonproductive (slots f)).Generates Λ u ↔ u = slots f :=
  fun f hf ↦ Schema.generates_iff_eq_of_forall_dom
    ((by decide : ∀ f ∈ Wordlist.all, ∀ v, (slots f v).Dom) f hf)

/-! ### The second-order schema `[N -ful]A ≈ [N -less]A` -/

/-- (14): The second-order schema is the two schemas as one pattern, their base variables
coindexed. -/
abbrev fulLess : Pattern (Fin 2 ⊕ Fin 2) (Part String) :=
  .ofTerms (Sum.elim ![.inr 1, .inl "ful"] ![.inr 1, .inl "less"])

/-- The second-order schema pairs an *-ful* adjective with a *-less* adjective exactly when the
two have the same base. -/
theorem fulLess_pairs_iff {p q : Fin 2 → String} :
    fulLess ≤ ofItem (Sum.elim (Part.some ∘ p) (Part.some ∘ q)) ↔
      ∃ b, p = ![b, "ful"] ∧ q = ![b, "less"] := by
  refine ofTerms_sumElim_le_ofItem_iff.trans
    ⟨fun ⟨x, hp, hq⟩ ↦ ⟨x 1, ?_, ?_⟩, fun ⟨b, hp, hq⟩ ↦ ⟨fun _ ↦ b, ?_, ?_⟩⟩ <;>
  · subst_vars
    funext i
    fin_cases i <;> rfl

-- (12), §5: *helpful* with *helpless* and *careful* with *careless*
theorem second_order_pairs : ∀ r ∈ Wordlist.Relation.rows .second_order_schema,
    fulLess ≤ ofItem (Sum.elim (slots r.form) (slots r.target)) := by
  decide

-- the coindexed base is filled differently
theorem not_careful_clueless_pairs :
    ¬ fulLess ≤ ofItem (Sum.elim (slots Wordlist.careful) (slots Wordlist.clueless)) := by
  decide

/-- No conditions on the *-ful* and the *-less* adjectives separately pair them as the
second-order schema does, so neither a mother of the two schemas nor any other schema over single
words states the pairing. -/
theorem fulLess_ne_prod (A B : Set (Fin 2 → Part String)) :
    {(x, y) : (Fin 2 → Part String) × (Fin 2 → Part String) |
      fulLess ≤ ofItem (Sum.elim x y)} ≠ A ×ˢ B :=
  setOf_le_ofItem_sumElim_ne_prod
    (w₁ := slots Wordlist.careful) (w₂ := slots Wordlist.careless)
    (w₁' := slots Wordlist.helpful) (w₂' := slots Wordlist.helpless)
    (by decide) (by decide) (a := 0) (b := 0) (by decide) (by decide) A B

-- (14): a mother of the two schemas holds nothing but the categories, which the slots do not
-- record
theorem fulLess_mother_content :
    (fulLess.comap Sum.inl ⊓ fulLess.comap Sum.inr).content = ⊥ := by
  decide

theorem fulLess_mother_le (w : Fin 2 → Part String) :
    fulLess.comap Sum.inl ⊓ fulLess.comap Sum.inr ≤ ofItem w :=
  ⟨fun i ↦ (congrFun fulLess_mother_content i).trans_le bot_le, fun p q h ↦ .inl
    ((by decide : ∀ p q : Fin 2,
      (fulLess.comap Sum.inl ⊓ fulLess.comap Sum.inr).coindex p q → p = q) p q h)⟩

end Audring2019
