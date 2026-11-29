module

public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum
public import Linglib.Semantics.Mereology.Basic
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Polarity.Environment
public import Studies.Chierchia2004
public import Linglib.Data.Examples.BuccolaCrnic2021
public import Linglib.Data.Examples.Readers
public import Linglib.Semantics.Composition.Parse
public import Linglib.Semantics.Composition.Polarity
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Syntax.CCG.Cat

/-!
# Buccola and Crnič (2021): NPIs, intervention, and collectivity

The *Revised NPI Licensing Condition* says that a negative polarity item is acceptable only in a
sentence that is downward entailing with respect to the item and that none of its scalar
alternatives entails. This file states the condition for a sentence given as a function of the
restrictor of the item together with its scalar alternatives, and evaluates it for an item
conjoined with a plurality, below a numeral, and below a universal quantifier.

Under negation the condition asks that the positive sentence be monotone in the restrictor and a
weakest of its alternatives. With *and* between the item and another plurality, the
*or*-alternative entails the negated sentence whenever the predicate holds of the parts of every
plurality it holds of. The condition therefore fails with a divisive predicate and can hold with a
collective one. A numeral above *one* fails it with a divisive predicate for the same reason, and a
universal quantifier over a nonempty domain fails it because it entails its existential
alternative.

The two judged conjunctions of plural noun phrases are also read from their text. The words of
an example are found by their written forms, each word has a directional category and an item of
the semantic type of that category, and the derivations over the words are listed by the rules
of application. Each example has one derivation of a sentence. Its value as a function of the
noun of the item is downward entailing because of the classes of its words, and with the
alternatives got by replacing a word with a scale-mate it is the negated conjunction with its
*or*-alternative.

## Main definitions

* `BuccolaCrnic2021.LicensingCondition`: the Revised NPI Licensing Condition at a restrictor of the
  item.
* `BuccolaCrnic2021.Licensed`: some domain of the item meets the condition.
* `BuccolaCrnic2021.conj`, `BuccolaCrnic2021.numeral`, `BuccolaCrnic2021.every`: a conjunction, a
  numeral sentence and a universal sentence over the restrictor of the item, each with its scalar
  alternatives.
* `BuccolaCrnic2021.derivations`: the derivations of a sentence over the text of an example.
* `BuccolaCrnic2021.withAlternativesOf`: the sentence of a derivation with the alternatives the
  derivation has.
* `BuccolaCrnic2021.licensing?`, `BuccolaCrnic2021.entailment?`: the condition for the model of an
  example, and the entailment in the models for an inference judgment.

## Implementation notes

* Pluralities form a join semilattice with a bottom, conjunction is the join, and the indefinite
  ranges over the nonzero parts of its restrictor; the models take the finite sets of individuals.
  A predicate of pluralities is divisive at a world when it holds of the parts of what it holds
  of, which is antitonicity.
* Downward entailment with respect to the item is checked under strengthening of its restrictor.
  The scalar alternatives come with the sentence, so restricting them to local ones is the
  caller's choice, and an alternative equivalent to the sentence does not entail it in the sense
  of the condition.
* The constituents containing the item are the domains of a path, whose layers apply to the
  alternatives of the clause. Each model's clause is upward entailing in the restrictor and empty
  at its bottom, so no clause without the negation meets the condition.
* The condition is necessary for acceptability; the paper also reasons from its satisfaction to
  acceptability, and the models are paired with the judgments in both directions.
* Negation is complementation. A numeral sentence asserts a plurality of exactly that many, and a
  numeral's alternatives are the numerals from *one* up. The universal and existential
  determiners are the substrate's.
* The models instantiate the conjunctions of plural DPs; a judged example is read only when its
  sentence is one the models instantiate. In the inference judgments the tall boys are boy `2`
  and the long papers are paper `0`.

* In the derivations a trace stands for the noun of the item, so that a value is a function of
  the noun, and the world is a parameter of the values of the words. The categories are those of
  a categorial grammar with application alone, as sorts of a language of rules whose semantic
  types forget the direction. The written forms, the categories, the values of the words with
  their classes and the scale-mates are given by hand.

## TODO

* The examples with numerals and with a universal quantifier are not read from their text: their
  models are still chosen from the recorded intervener and class of predicate. With them derived,
  that choice and the paths of domains given by hand can go.

* The operator-based Revised Additional Restriction and its undergeneration and overgeneration
  under boolean, non-boolean and ambiguous conjunction; conjunctions of singular and mass DPs, whose
  *or*-alternative may be ill-formed; collective universal quantification; *always*; mixed
  predicates disambiguated to the collective reading; the movement-based accounts; the pruning
  constraints.

## References

* [buccola-crnic-2021]
* [linebarger-1987]
* [chierchia-2004]
* [chierchia-2013]
* [gajewski-2011]
-/

@[expose] public section

namespace BuccolaCrnic2021

open Set

universe u

variable {α E P : Type*} {W : Type u}

/-! ### The Revised NPI Licensing Condition -/

/-- The Revised NPI Licensing Condition at the restrictor `n` of the item, for a sentence `S` given
as a function of that restrictor together with its scalar alternatives. -/
structure LicensingCondition [Preorder α] (S : α → WithAlternatives (Set W)) (n : α) : Prop where
  /-- Strengthening the restrictor of the item weakens the sentence. -/
  de : ∀ ⦃n'⦄, n' ≤ n → (S n).ordinary ⊆ (S n').ordinary
  /-- No scalar alternative entails the sentence: it is a strongest of its alternatives. -/
  minimal : Minimal (· ∈ (S n).alternatives) (S n).ordinary

theorem alternatives_compl (m : WithAlternatives (Set W)) :
    (compl <$> m).alternatives = compl '' m.alternatives := by
  ext; simp

theorem minimal_compl_iff {m : WithAlternatives (Set W)} :
    Minimal (· ∈ (compl <$> m).alternatives) (compl <$> m).ordinary ↔
      Maximal (· ∈ m.alternatives) m.ordinary := by
  simp only [alternatives_compl, WithAlternatives.ordinary_map, Minimal, Maximal,
    compl_injective.mem_set_image, forall_mem_image, compl_le_compl_iff_le]

-- under negation: the positive sentence is monotone in the restrictor and a weakest alternative
theorem licensingCondition_compl_iff [Preorder α] {T : α → WithAlternatives (Set W)} {n : α} :
    LicensingCondition (compl <$> T ·) n ↔
      (∀ ⦃n'⦄, n' ≤ n → (T n').ordinary ⊆ (T n).ordinary) ∧
        Maximal (· ∈ (T n).alternatives) (T n).ordinary := by
  refine ⟨fun ⟨hde, hmin⟩ ↦ ⟨fun _ h ↦ compl_subset_compl.1 (hde h), minimal_compl_iff.1 hmin⟩,
    fun ⟨hmono, hmax⟩ ↦ ⟨fun _ h ↦ compl_subset_compl.2 (hmono h), minimal_compl_iff.2 hmax⟩⟩

theorem maximal_pair_iff {p q : Set W} :
    Maximal (· ∈ ({p, q} : Set (Set W))) p ↔ (p ⊆ q → q ⊆ p) := by
  simp [Maximal]

theorem antitone_iff_forall_div [Preorder α] {VP : α → Set W} :
    Antitone VP ↔ ∀ w, Mereology.DIV {x | w ∈ VP x} :=
  ⟨fun h _ _ _ hba ha ↦ h hba ha, fun h _ _ hab w hw ↦ h w hab hw⟩

theorem not_licensingCondition_of_monotone [Preorder α] {S : α → WithAlternatives (Set W)}
    {n n' : α} (hS : Monotone fun x ↦ (S x).ordinary) (h : n' ≤ n)
    (hne : (S n').ordinary ≠ (S n).ordinary) : ¬LicensingCondition S n := fun hc ↦
  hne (le_antisymm (hS h) (hc.de h))

/-! ### Domains -/

section Domains

open PolarityItem NaturalLogic

variable [Lattice α] [BoundedOrder α]

/-- The Revised NPI Licensing Condition over the domains of the item: some domain, with the
alternatives `A` of the minimal domain carried through the layers below it, meets the
condition. -/
def Licensed (p : Path α (Set W)) (A : α → Set (Set W)) (n : α) : Prop :=
  ∃ t ∈ p.layers.tails, LicensingCondition (p.withAlternatives A t) n

/-- The path of the item in a clause `S` monotone in its restrictor, under negation. -/
def negated (S : α → WithAlternatives (Set W)) (hS : Monotone fun x ↦ (S x).ordinary) :
    Path α (Set W) :=
  ⟨⟨fun x ↦ (S x).ordinary, .mono, ProjectivitySignature.holdsFor_mono_iff.2 hS⟩,
    [Environment.compl]⟩

-- a clause below negation that is not constant below the restrictor does not meet the condition
theorem licensed_negated_iff {S : α → WithAlternatives (Set W)}
    {hS : Monotone fun x ↦ (S x).ordinary} {n n' : α} (h : n' ≤ n)
    (hne : (S n').ordinary ≠ (S n).ordinary) :
    Licensed (negated S hS) (WithAlternatives.alternatives ∘ S) n ↔
      LicensingCondition (compl <$> S ·) n := by
  have h0 : (negated S hS).withAlternatives (WithAlternatives.alternatives ∘ S) [] = S :=
    funext fun _ ↦ by simp [negated]
  have h1 : (negated S hS).withAlternatives (WithAlternatives.alternatives ∘ S)
      [Environment.compl] = (compl <$> S ·) :=
    funext fun _ ↦ by simp [negated]
  refine ⟨fun ⟨t, ht, hc⟩ ↦ ?_, fun hc ↦ ⟨[Environment.compl], by simp [negated], h1 ▸ hc⟩⟩
  simp [negated] at ht
  rcases ht with rfl | rfl
  · exact h1 ▸ hc
  · exact absurd (h0 ▸ hc) (not_licensingCondition_of_monotone hS h hne)

theorem licensed_negated_iff_of_eq_empty {S : α → WithAlternatives (Set W)}
    {hS : Monotone fun x ↦ (S x).ordinary} {n : α} (hbot : (S ⊥).ordinary = ∅)
    (hn : (S n).ordinary.Nonempty) :
    Licensed (negated S hS) (WithAlternatives.alternatives ∘ S) n ↔
      LicensingCondition (compl <$> S ·) n :=
  licensed_negated_iff bot_le (hbot ▸ hn.ne_empty.symm)

end Domains

/-! ### Conjunction -/

section Conjunction

variable [SemilatticeSup α] [OrderBot α] {VP : α → Set W} {g n : α}

/-- *`g` and some `n` `VP`*: some nonzero part of `n` forms with `g` a plurality that `VP` holds
of. -/
def andSome (VP : α → Set W) (g n : α) : Set W :=
  {w | ∃ y ≤ n, y ≠ ⊥ ∧ w ∈ VP (g ⊔ y)}

/-- *`g` or some `n` `VP`*. -/
def orSome (VP : α → Set W) (g n : α) : Set W :=
  VP g ∪ {w | ∃ y ≤ n, y ≠ ⊥ ∧ w ∈ VP y}

/-- *`g` and some `n` `VP`* with its *or*-alternative, the scale of *and*. -/
def conj (VP : α → Set W) (g n : α) : WithAlternatives (Set W) :=
  ⟨andSome VP g n, {andSome VP g n, orSome VP g n}⟩

/-- *`g` or some `n` `VP`* with its *and*-alternative. -/
def disj (VP : α → Set W) (g n : α) : WithAlternatives (Set W) :=
  ⟨orSome VP g n, {orSome VP g n, andSome VP g n}⟩

theorem monotone_andSome : Monotone (andSome VP g) := fun _ _ h _ ⟨y, hy, hne, hw⟩ ↦
  ⟨y, hy.trans h, hne, hw⟩

theorem andSome_bot (VP : α → Set W) (g : α) : andSome VP g ⊥ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hy, hne, _⟩ ↦ hne (le_bot_iff.1 hy)

theorem monotone_orSome : Monotone (orSome VP g) := fun _ _ h _ hw ↦
  hw.imp_right fun ⟨y, hy, hne, hw⟩ ↦ ⟨y, hy.trans h, hne, hw⟩

-- (22a)
theorem andSome_subset_orSome (hVP : Antitone VP) : andSome VP g n ⊆ orSome VP g n :=
  fun _ ⟨_, _, _, hw⟩ ↦ Or.inl (hVP le_sup_left hw)

theorem licensingCondition_conj_iff :
    LicensingCondition (compl <$> conj VP g ·) n ↔
      (andSome VP g n ⊆ orSome VP g n → orSome VP g n ⊆ andSome VP g n) :=
  licensingCondition_compl_iff.trans
    ⟨fun h ↦ maximal_pair_iff.1 h.2, fun h ↦ ⟨fun _ h' ↦ monotone_andSome h', maximal_pair_iff.2 h⟩⟩

theorem licensingCondition_disj_iff :
    LicensingCondition (compl <$> disj VP g ·) n ↔
      (orSome VP g n ⊆ andSome VP g n → andSome VP g n ⊆ orSome VP g n) :=
  licensingCondition_compl_iff.trans
    ⟨fun h ↦ maximal_pair_iff.1 h.2, fun h ↦ ⟨fun _ h' ↦ monotone_orSome h', maximal_pair_iff.2 h⟩⟩

/-- Under negation, *any* conjoined with a plurality meets the Revised NPI Licensing Condition only
if the predicate is not divisive at some world, unless the *or*-sentence entails the
*and*-sentence; this is a weak form of (9) ((22), (25)). -/
theorem not_div_of_licensingCondition (h : LicensingCondition (compl <$> conj VP g ·) n)
    (hor : ¬orSome VP g n ⊆ andSome VP g n) : ¬∀ w, Mereology.DIV {x | w ∈ VP x} := fun hVP ↦
  hor (licensingCondition_conj_iff.1 h (andSome_subset_orSome (antitone_iff_forall_div.2 hVP)))

end Conjunction

/-! ### Numerals -/

section Numerals

variable {R : Finset E → P → Set W} {N : Set P} {m n : ℕ}

/-- *`n` individuals `R` some `N`*: a plurality of exactly `n` individuals stands in `R` to a member
of `N`. -/
def someN (R : Finset E → P → Set W) (n : ℕ) (N : Set P) : Set W :=
  {w | ∃ X : Finset E, X.card = n ∧ ∃ y ∈ N, w ∈ R X y}

/-- *`n` individuals `R` some `N`* with the other numerals from *one* up as alternatives. -/
def numeral (R : Finset E → P → Set W) (n : ℕ) (N : Set P) : WithAlternatives (Set W) :=
  ⟨someN R n N, (someN R · N) '' Ici 1⟩

theorem monotone_someN (n : ℕ) : Monotone (someN R n) := fun _ _ h _ ⟨X, hX, y, hy, hR⟩ ↦
  ⟨X, hX, y, h hy, hR⟩

theorem someN_empty (R : Finset E → P → Set W) (n : ℕ) : someN R n ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, hy, _⟩ ↦ hy

theorem someN_subset (hR : ∀ y, Antitone (R · y)) (hmn : m ≤ n) : someN R n N ⊆ someN R m N :=
  fun _ ⟨_, hX, y, hy, hR'⟩ ↦
    let ⟨X', hX', hc⟩ := Finset.exists_subset_card_eq (hX ▸ hmn)
    ⟨X', hc, y, hy, hR y hX' hR'⟩

/-- Under negation, a numeral above *one* fails the Revised NPI Licensing Condition with a
predicate divisive in its plural argument, unless the sentence with *one* entails the sentence:
the alternative with *one* entails it ((32b), (33)–(34)). -/
theorem not_licensingCondition_numeral (hR : ∀ y w, Mereology.DIV {x | w ∈ R x y}) (hn : 1 ≤ n)
    (hne : ¬someN R 1 N ⊆ someN R n N) : ¬LicensingCondition (compl <$> numeral R n ·) N :=
  fun h ↦ hne ((licensingCondition_compl_iff.1 h).2.2 ⟨1, mem_Ici.2 le_rfl, rfl⟩
    (someN_subset (fun y ↦ antitone_iff_forall_div.2 (hR y)) hn))

end Numerals

/-! ### Universal quantifiers -/

section Universal

open Quantifier

variable {V : E → P → Set W} {D : Set E} {N : Set P}

/-- *Every `D` `V` some `N`* with its existential alternative, the scale of *some* and *every*. -/
def every (V : E → P → Set W) (D : Set E) (N : Set P) : WithAlternatives (Set W) :=
  ⟨{w | Det.every D {x | ∃ y ∈ N, w ∈ V x y}},
    {{w | Det.every D {x | ∃ y ∈ N, w ∈ V x y}}, {w | Det.some D {x | ∃ y ∈ N, w ∈ V x y}}}⟩

theorem monotone_every (V : E → P → Set W) (D : Set E) :
    Monotone fun N ↦ (every V D N).ordinary := fun _ _ h _ hw _ hx ↦
  let ⟨y, hy, hV⟩ := hw hx
  ⟨y, h hy, hV⟩

theorem not_licensingCondition_every (hD : D.Nonempty)
    (hne : ¬{w | Det.some D {x | ∃ y ∈ N, w ∈ V x y}} ⊆
      {w | Det.every D {x | ∃ y ∈ N, w ∈ V x y}}) :
    ¬LicensingCondition (compl <$> every V D ·) N := fun h ↦
  hne (maximal_pair_iff.1 (licensingCondition_compl_iff.1 h).2 fun _ ↦ Det.every_le_some hD _)

end Universal

/-! ### The models -/

/-- The girls, individuals `0` and `1`. -/
def girls : Finset (Fin 4) := {0, 1}

/-- The boys, individuals `2` and `3`. -/
def boys : Finset (Fin 4) := {2, 3}

/-- *`X` have blue eyes*, at a world recording who has blue eyes. -/
def haveBlueEyes (X : Finset (Fin 4)) : Set (Finset (Fin 4)) := {w | X ⊆ w}

/-- *`X` wrote a paper together*, at a world recording the plurality that wrote one together. -/
def wroteTogether (X : Finset (Fin 4)) : Set (Finset (Fin 4)) := {w | w = X}

/-- (26) *I don't think that the girls and any boys have blue eyes*. -/
def sentence26 (n : Finset (Fin 4)) : WithAlternatives (Set (Finset (Fin 4))) :=
  compl <$> conj haveBlueEyes girls n

/-- (29) *I don't think that the girls and any boys have ever written a paper together*. -/
def sentence29 (n : Finset (Fin 4)) : WithAlternatives (Set (Finset (Fin 4))) :=
  compl <$> conj wroteTogether girls n

theorem antitone_haveBlueEyes : Antitone haveBlueEyes := fun _ _ h _ hw ↦ h.trans hw

-- (26)–(28)
theorem not_licensingCondition_sentence26 : ¬LicensingCondition sentence26 boys :=
  fun h ↦ not_div_of_licensingCondition h
    (fun h' ↦ absurd (h' (Or.inl (subset_refl girls))) (by
      simp only [andSome, haveBlueEyes, girls, boys, mem_ofPred_eq]; decide))
    (antitone_iff_forall_div.1 antitone_haveBlueEyes)

-- the plural counterpart of (4)
theorem licensingCondition_disj_haveBlueEyes :
    LicensingCondition (compl <$> disj haveBlueEyes girls ·) boys :=
  licensingCondition_disj_iff.2 fun h ↦ absurd (h (Or.inl (subset_refl girls))) (by
    simp only [andSome, haveBlueEyes, girls, boys, mem_ofPred_eq]; decide)

theorem univ_mem_andSome_wroteTogether : .univ ∈ andSome wroteTogether girls boys := by
  simp only [andSome, wroteTogether, girls, boys, mem_ofPred_eq]; decide

theorem univ_notMem_orSome_wroteTogether : .univ ∉ orSome wroteTogether girls boys := by
  simp only [orSome, wroteTogether, girls, boys, mem_union, mem_ofPred_eq]; decide

-- (29)–(31)
theorem licensingCondition_sentence29 : LicensingCondition sentence29 boys :=
  licensingCondition_conj_iff.2 fun h ↦
    absurd (h univ_mem_andSome_wroteTogether) univ_notMem_orSome_wroteTogether

/-- *`X` read paper `y`*, at a world recording who read which paper. -/
def readPaper (X : Finset (Fin 4)) (y : Fin 2) : Set (Finset (Fin 4 × Fin 2)) :=
  {w | ∀ x ∈ X, (x, y) ∈ w}

/-- *`X` wrote paper `y` together*, at a world recording the plurality that wrote a paper together
and the paper. -/
def wrotePaperTogether (X : Finset (Fin 4)) (y : Fin 2) : Set (Finset (Fin 4) × Fin 2) :=
  {w | w = (X, y)}

/-- *`x` did homework `y`*, at a world recording who did which homework. -/
def didHomework (x : Fin 4) (y : Fin 2) : Set (Finset (Fin 4 × Fin 2)) := {w | (x, y) ∈ w}

/-- (32a) *I don't have one colleague who has read any paper of mine*. -/
def sentence32a (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4 × Fin 2))) :=
  compl <$> numeral readPaper 1 N

/-- (32b) *I don't have four colleagues who have read any paper of mine*. -/
def sentence32b (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4 × Fin 2))) :=
  compl <$> numeral readPaper 4 N

/-- (32c) *I don't have four colleagues who have written any paper together*. -/
def sentence32c (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4) × Fin 2)) :=
  compl <$> numeral wrotePaperTogether 4 N

/-- (37a) *Not all students did any homework*. -/
def sentence37a (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4 × Fin 2))) :=
  compl <$> every didHomework univ N

theorem div_readPaper (y : Fin 2) (w : Finset (Fin 4 × Fin 2)) :
    Mereology.DIV {x | w ∈ readPaper x y} :=
  fun _ _ hba ha x hx ↦ ha x (hba hx)

-- (32b), (33)–(34)
theorem not_licensingCondition_sentence32b : ¬LicensingCondition sentence32b univ :=
  not_licensingCondition_numeral div_readPaper (by norm_num) fun h ↦ by
    obtain ⟨X, hX, y, -, hw⟩ := h (a := {(0, 0)}) ⟨{0}, rfl, 0, trivial, by simp [readPaper]⟩
    have hX0 : X ⊆ {0} := fun x hx ↦
      Finset.mem_singleton.2 (Prod.ext_iff.1 (Finset.mem_singleton.1 (hw x hx))).1
    have := Finset.card_le_card hX0
    simp [hX] at this

-- (32a)
theorem licensingCondition_sentence32a : LicensingCondition sentence32a univ := by
  refine licensingCondition_compl_iff.2
    ⟨fun _ h ↦ monotone_someN 1 h, ⟨⟨1, mem_Ici.2 le_rfl, rfl⟩, ?_⟩⟩
  rintro _ ⟨k, hk, rfl⟩ -
  exact someN_subset (fun y ↦ antitone_iff_forall_div.2 (div_readPaper y)) hk

-- (32c), (35)–(36)
theorem licensingCondition_sentence32c : LicensingCondition sentence32c univ := by
  refine licensingCondition_compl_iff.2 ⟨fun _ h ↦ monotone_someN 4 h, ⟨⟨4, by simp, rfl⟩, ?_⟩⟩
  rintro _ ⟨k, -, rfl⟩ h
  obtain ⟨X, hX, y, -, hw⟩ := h (a := (.univ, 0)) ⟨.univ, by simp, 0, trivial, rfl⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (hw : ((.univ : Finset (Fin 4)), (0 : Fin 2)) = (X, y))
  subst hX
  simp only [Finset.card_univ, Fintype.card_fin]
  exact subset_rfl

-- (37a), (38)
theorem not_licensingCondition_sentence37a : ¬LicensingCondition sentence37a univ :=
  not_licensingCondition_every ⟨0, trivial⟩ fun h ↦ by
    have := h (a := {(0, 0)}) ⟨0, trivial, 0, trivial, by simp [didHomework]⟩
    simpa [Quantifier.Det.every, didHomework] using this (mem_univ 1)

/-! ### The domains of the models -/

/-- The domains of *any boys* in (26): the clause and the clause under negation. -/
def path26 : PolarityItem.Path (Finset (Fin 4)) (Set (Finset (Fin 4))) :=
  negated (conj haveBlueEyes girls) monotone_andSome

/-- The domains of *any boys* in (29). -/
def path29 : PolarityItem.Path (Finset (Fin 4)) (Set (Finset (Fin 4))) :=
  negated (conj wroteTogether girls) monotone_andSome

/-- The domains of *any paper* in (32a). -/
def path32a : PolarityItem.Path (Set (Fin 2)) (Set (Finset (Fin 4 × Fin 2))) :=
  negated (numeral readPaper 1) (monotone_someN 1)

/-- The domains of *any paper* in (32b). -/
def path32b : PolarityItem.Path (Set (Fin 2)) (Set (Finset (Fin 4 × Fin 2))) :=
  negated (numeral readPaper 4) (monotone_someN 4)

/-- The domains of *any paper* in (32c). -/
def path32c : PolarityItem.Path (Set (Fin 2)) (Set (Finset (Fin 4) × Fin 2)) :=
  negated (numeral wrotePaperTogether 4) (monotone_someN 4)

/-- The domains of *any homework* in (37a). -/
def path37a : PolarityItem.Path (Set (Fin 2)) (Set (Finset (Fin 4 × Fin 2))) :=
  negated (every didHomework univ) (monotone_every _ _)

open WithAlternatives (alternatives)

theorem licensed_path26_iff :
    Licensed path26 (alternatives ∘ conj haveBlueEyes girls) boys ↔
      LicensingCondition sentence26 boys :=
  licensed_negated_iff_of_eq_empty (andSome_bot _ _) ⟨.univ, by
    simp only [conj, andSome, haveBlueEyes, girls, boys, mem_ofPred_eq]; decide⟩

theorem licensed_path29_iff :
    Licensed path29 (alternatives ∘ conj wroteTogether girls) boys ↔
      LicensingCondition sentence29 boys :=
  licensed_negated_iff_of_eq_empty (andSome_bot _ _) ⟨girls ∪ {2}, by
    simp only [conj, andSome, wroteTogether, girls, boys, mem_ofPred_eq]; decide⟩

theorem licensed_path32a_iff :
    Licensed path32a (alternatives ∘ numeral readPaper 1) univ ↔
      LicensingCondition sentence32a univ :=
  licensed_negated_iff_of_eq_empty (someN_empty _ _)
    ⟨{(0, 0)}, {0}, rfl, 0, trivial, by simp [readPaper]⟩

theorem licensed_path32b_iff :
    Licensed path32b (alternatives ∘ numeral readPaper 4) univ ↔
      LicensingCondition sentence32b univ :=
  licensed_negated_iff_of_eq_empty (someN_empty _ _)
    ⟨.univ, .univ, by simp, 0, trivial, by simp [readPaper]⟩

theorem licensed_path32c_iff :
    Licensed path32c (alternatives ∘ numeral wrotePaperTogether 4) univ ↔
      LicensingCondition sentence32c univ :=
  licensed_negated_iff_of_eq_empty (someN_empty _ _)
    ⟨(.univ, 0), .univ, by simp, 0, trivial, rfl⟩

theorem licensed_path37a_iff :
    Licensed path37a (alternatives ∘ every didHomework univ) univ ↔
      LicensingCondition sentence37a univ :=
  licensed_negated_iff_of_eq_empty
    (eq_empty_of_forall_notMem fun _ hw ↦ by simpa using hw (mem_univ 0))
    ⟨.univ, fun x _ ↦ ⟨0, trivial, by simp [didHomework]⟩⟩

/-! ### Chierchia's Strong Application and exhaustification -/

open WithStrong (doubt mem_doubt_strongApply_strong)

theorem strongApply_doubt_toWithAlternatives (x : WithStrong (Set W)) :
    (doubt.strongApply x).toWithAlternatives = compl <$> x.toWithAlternatives := by
  rw [WithStrong.strongApply_of_antitone (compl_antitone _)]
  refine WithAlternatives.ext rfl ?_
  rw [alternatives_compl]
  exact WithStrong.appAlternatives_of_given (F := doubt.toWithAlternatives) rfl

/-- Under *doubt*, the sentence is a strongest of its alternatives exactly when Chierchia's Strong
Application gives it no implicature, provided no alternative is trivial. -/
theorem minimal_iff_strongApply_doubt {x : WithStrong (Set W)}
    (hx : x.ordinary ∈ x.alternatives) (hne : ∀ a ∈ x.alternatives, a ≠ univ) :
    Minimal (· ∈ (compl <$> x.toWithAlternatives).alternatives) x.ordinaryᶜ ↔
      (doubt.strongApply x).strong = x.ordinaryᶜ := by
  rw [alternatives_compl]
  refine ⟨fun hmin ↦ ?_, fun hs ↦ ⟨mem_image_of_mem _ hx, ?_⟩⟩
  · ext v
    rw [mem_doubt_strongApply_strong]
    exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun a ha hlt ↦ (hlt.2 (compl_subset_compl.1
      (hmin.2 (mem_image_of_mem _ ha) (compl_subset_compl.2 hlt.1)))).elim⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ hle
    by_contra hna
    have hlt : x.ordinary ⊂ a := ⟨compl_subset_compl.1 hle, fun h ↦ hna (compl_subset_compl.2 h)⟩
    refine hne a ha (eq_univ_of_forall fun v ↦ ?_)
    by_cases hv : v ∈ x.ordinary
    · exact hlt.1 hv
    · exact (mem_doubt_strongApply_strong.1 (hs ▸ hv : v ∈ (doubt.strongApply x).strong)).2 a ha hlt

/-- The node *`g` and some `n` `VP`* with the scale of *and*, before any implicature. -/
def andNode [SemilatticeSup α] [OrderBot α] (VP : α → Set W) (g n : α) :
    WithStrong (Set W) :=
  { conj VP g n with strong := andSome VP g n }

-- (49)
theorem exh_conj [SemilatticeSup α] [OrderBot α] {VP : α → Set W} {g n : α}
    (h : ¬orSome VP g n ⊆ andSome VP g n) :
    Exhaustification.exh {(orSome VP g n)ᶜ} (andSome VP g n)ᶜ =
      (andSome VP g n)ᶜ ∩ orSome VP g n := by
  rw [Exhaustification.exh_singleton_of_not_subset (mt compl_subset_compl.1 h), sdiff_compl]

theorem strongApply_andNode_wroteTogether_eq {n : Finset (Fin 4)}
    (h : LicensingCondition (compl <$> conj wroteTogether girls ·) n)
    (hand : ∅ ∉ andSome wroteTogether girls n) (hor : ∅ ∉ orSome wroteTogether girls n) :
    (doubt.strongApply (andNode wroteTogether girls n)).strong =
      (andSome wroteTogether girls n)ᶜ :=
  (minimal_iff_strongApply_doubt (x := andNode wroteTogether girls n) (Or.inl rfl) (by
    rintro a (rfl | rfl) ha
    exacts [hand (ha ▸ mem_univ _), hor (ha ▸ mem_univ _)])).1 h.minimal

/-- Under negation, strengthening *any boys* to *boy `2`* in *the girls and any boys wrote a paper
together* weakens the sentence under Chierchia's Strong Application, which adds no implicature, but
not under exhaustification against every alternative the sentence does not entail, whose
implicature that the girls or some boys wrote one destroys the downward entailment ((49)). -/
theorem strongApply_andNode_wroteTogether :
    (doubt.strongApply (andNode wroteTogether girls boys)).strong ⊆
        (doubt.strongApply (andNode wroteTogether girls {2})).strong ∧
      ¬Exhaustification.exh {(orSome wroteTogether girls boys)ᶜ}
          (andSome wroteTogether girls boys)ᶜ ⊆
        Exhaustification.exh {(orSome wroteTogether girls {2})ᶜ}
          (andSome wroteTogether girls {2})ᶜ := by
  have h2 : ({2} : Finset (Fin 4)) ≤ boys := by decide
  have hLC2 : LicensingCondition (compl <$> conj wroteTogether girls ·) {2} :=
    licensingCondition_conj_iff.2 fun h ↦ absurd (h (a := girls ∪ {2}) (by
      simp only [andSome, wroteTogether, girls, mem_ofPred_eq]; decide)) (by
      simp only [orSome, wroteTogether, girls, mem_union, mem_ofPred_eq]; decide)
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [strongApply_andNode_wroteTogether_eq licensingCondition_sentence29
        (by simp only [andSome, wroteTogether, girls, boys, mem_ofPred_eq]; decide)
        (by simp only [orSome, wroteTogether, girls, boys, mem_union, mem_ofPred_eq]; decide),
      strongApply_andNode_wroteTogether_eq hLC2
        (by simp only [andSome, wroteTogether, girls, mem_ofPred_eq]; decide)
        (by simp only [orSome, wroteTogether, girls, mem_union, mem_ofPred_eq]; decide)]
    exact compl_subset_compl.2 (monotone_andSome h2)
  · rw [exh_conj (by
        intro h'
        exact absurd (h' (a := girls) (Or.inl rfl)) (by
          simp only [andSome, wroteTogether, girls, boys, mem_ofPred_eq]; decide)),
      exh_conj (by
        intro h'
        exact absurd (h' (a := girls) (Or.inl rfl)) (by
          simp only [andSome, wroteTogether, girls, mem_ofPred_eq]; decide))] at h
    -- boy `3` alone wrote a paper
    exact absurd (h (a := {3}) (by
      simp only [andSome, orSome, wroteTogether, girls, boys, mem_inter_iff, mem_compl_iff,
        mem_union, mem_ofPred_eq]; decide)) (by
      simp only [andSome, orSome, wroteTogether, girls, mem_inter_iff, mem_compl_iff, mem_union,
        mem_ofPred_eq]; decide)

/-! ### From the text of a row to its derivation -/

section Derivation

open ManySorted ManySorted.Language Interpreter NaturalLogic

/-- The atomic syntactic categories: sentences, noun phrases and nouns. -/
inductive Atom
  | s | np | n
  deriving DecidableEq, Repr

/-- The semantic type of a category: a slash of either direction is a function type. -/
def catTy : CCG.Cat Atom → Ty Base
  | .atom .s => .t
  | .atom .np => .e
  | .atom .n => .et
  | .slash _ x _ y => catTy y ⇒ catTy x

/-- Application of a category to the category it looks for, on the side it looks to. -/
inductive DApp : CCG.Cat Atom → CCG.Cat Atom → CCG.Cat Atom → Type
  /-- Forward application. -/
  | fa (x y : CCG.Cat Atom) (m : CCG.Modality) : DApp (.slash .right x m y) y x
  /-- Backward application. -/
  | ba (x y : CCG.Cat Atom) (m : CCG.Modality) : DApp y (.slash .left x m y) x

/-- Directional application, as a language of rules over the categories. -/
@[reducible] def dapplication : ManySorted.Language (CCG.Cat Atom) := .mk₂ (fun _ _ ↦ PEmpty) DApp

/-- The rules that apply to two categories. -/
def DApp.rules (l r : CCG.Cat Atom) : List (Σ c, DApp l r c) :=
  (match l with
    | .slash .right x m y => if h : y = r then
        [Eq.rec (motive := fun z _ ↦ Σ c, DApp (.slash .right x m y) z c) ⟨x, .fa x y m⟩ h]
      else []
    | _ => []) ++
  (match r with
    | .slash .left x m y => if h : y = l then
        [Eq.rec (motive := fun z _ ↦ Σ c, DApp z (.slash .left x m y) c) ⟨x, .ba x y m⟩ h]
      else []
    | _ => [])

theorem DApp.mem_rules {l r c : CCG.Cat Atom} (f : DApp l r c) : ⟨c, f⟩ ∈ DApp.rules l r := by
  cases f <;> simp [DApp.rules]

instance : dapplication.LocallyFinite :=
  .mk₂ (fun _ ↦ []) DApp.rules nofun DApp.mem_rules

/-- The type of a coordinator of a noun phrase with a quantifier. -/
abbrev coordTy : Ty Base := .e ⇒ .ett ⇒ .ett

/-- The lexical items of the conjunction sentences. -/
inductive Item : Ty Base → Type
  | girls : Item .e
  | some : Item .det
  | and : Item coordTy
  | or : Item coordTy
  | blue : Item .et
  | wrote : Item .et
  | not : Item (.t ⇒ .t)

/-- The classes an item is in, in its successive arguments. -/
def Item.signatures : {a : Ty Base} → Item a → List ProjectivitySignature
  | _, .some => [.mono, .mono]
  | _, .and => [⊤, .mono]
  | _, .or => [⊤, .mono]
  | _, .not => [.anti]
  | _, _ => []

/-- The index of the trace that stands for the noun of the item is of the type of nouns. -/
abbrev Γ : ℕ → Ty Base := fun _ ↦ .et

/-- The domains: pluralities of the four individuals. -/
abbrev Dom : Base → Type := Base.Dom (Finset (Fin 4)) Unit

/-- The value of an item at a world. -/
def Item.val (w : Finset (Fin 4)) : {a : Ty Base} → Item a → a.Dom Dom
  | _, .girls => BuccolaCrnic2021.girls
  | _, .some => fun N P ↦ ∃ y, N y ∧ P y
  | _, .and => fun x Q P ↦ Q fun y ↦ P (x ⊔ y)
  | _, .or => fun x Q P ↦ P x ∨ Q P
  | _, .blue => fun X ↦ w ∈ haveBlueEyes X
  | _, .wrote => fun X ↦ w ∈ wroteTogether X
  | _, .not => Not

theorem Item.signed (w : Finset (Fin 4)) :
    ∀ {a : Ty Base} (x : Item a), Signed Dom x.signatures a (x.val w)
  | _, .girls | _, .blue | _, .wrote => trivial
  | _, .not => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_anti_iff.2 fun _ _ h hb ha ↦ hb (h ha),
      fun _ ↦ trivial⟩
  | _, .some => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h _ ⟨y, hy, hp⟩ ↦ ⟨y, h y hy, hp⟩,
      fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h ⟨y, hy, hp⟩ ↦ ⟨y, hy, h y hp⟩, fun _ ↦ trivial⟩⟩
  | _, .and => ⟨fun ha ↦ ha.elim, fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h _ hq ↦ h _ hq, fun _ ↦ trivial⟩⟩
  | _, .or => ⟨fun ha ↦ ha.elim, fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h P hq ↦ hq.imp_right (h P), fun _ ↦ trivial⟩⟩

/-- A derivation of a sentence by application, over the items and the trace. -/
abbrev Der : Type := Deriv (application (B := Base)) (Leaf Item Γ) .t

/-- `[not [[[girls c] [some t₁]] vp]]`: the sentence of a coordinator and a predicate, with a
trace for the noun of the item. -/
def negCoord (c : Item coordTy) (vp : Item .et) : Der :=
  .binary .fa (.leaf (.word .not))
    (.binary .fa
      (.binary .fa (.binary .ba (.leaf (.word .girls)) (.leaf (.word c)))
        (.binary .fa (.leaf (.word .some)) (.leaf (.trace 1))))
      (.leaf (.word vp)))

/-- The value of a derivation, as a function of the noun of the item. -/
def valueOf (d : Der) (N : Finset (Fin 4) → Prop) : Set (Finset (Fin 4)) :=
  {w | d.realize inferInstance fun {_} l ↦
    Leaf.val (D := Dom) (fun x _ ↦ x.val w) l (Function.update (fun _ _ ↦ False) 1 N)}

theorem antitone_valueOf (d : Der)
    (h : @Eq Marking (marking Item.signatures 1 d) (.marked .anti)) : Antitone (valueOf d) :=
  fun N N' hN w ↦ by
    have hs := marking_sound (D := Dom) (sigs := Item.signatures) (n := 1) (Γ := Γ)
      (ρ := fun x _ ↦ x.val w) (fun _ _ ↦ False) trivial (fun x _ ↦ Item.signed w x)
      (fun _ _ ↦ rfl) d
    rw [h] at hs
    exact ProjectivitySignature.holdsFor_anti_iff.1 (hs trivial) hN

theorem marking_negCoord (c : Item coordTy) (vp : Item .et) (hc : c = .and ∨ c = .or) :
    @Eq Marking (marking Item.signatures 1 (negCoord c vp)) (.marked .anti) := by
  rcases hc with rfl | rfl <;> rfl

/-! The alternatives of a derivation: scale-mates at its leaves. -/

/-- The scale-mates of an item, itself first. -/
def Item.scale : {a : Ty Base} → Item a → List (Item a)
  | _, .and => [.and, .or]
  | _, .or => [.or, .and]
  | _, x => [x]

/-- The derivations obtained by replacing words with scale-mates. -/
def alternativesOf {L : ManySorted.Language (Ty Base)} :
    {σ : Signature (Ty Base)} → L.Term (Leaf Item Γ) σ → List (L.Term (Leaf Item Γ) σ)
  | _, .var (.word x) => x.scale.map fun y ↦ .var (.word y)
  | _, .var (.trace n) => [.var (.trace n)]
  | _, .func f r => (alternativesOf r).map (.func f)
  | _, .prod a b => (alternativesOf a).flatMap fun a' ↦ (alternativesOf b).map (.prod a')
  | _, .nil => [.nil]

/-- The sentence of a derivation with the alternatives the derivation has, as a function of the
noun of the item. -/
def withAlternativesOf (d : Der) (N : Finset (Fin 4) → Prop) :
    WithAlternatives (Set (Finset (Fin 4))) :=
  ⟨valueOf d N, {p | ∃ d' ∈ alternativesOf d, valueOf d' N = p}⟩

/-- The noun *boys* restricted to a plurality: its nonempty parts. -/
def nounOf (n : Finset (Fin 4)) : Finset (Fin 4) → Prop := fun y ↦ y ≤ n ∧ y ≠ ⊥

/-- The predicate of pluralities that an item of the type of predicates denotes. -/
def Item.pred : Item .et → Finset (Fin 4) → Set (Finset (Fin 4))
  | .blue => haveBlueEyes
  | .wrote => wroteTogether

theorem valueOf_negCoord_and (vp : Item .et) (n : Finset (Fin 4)) :
    valueOf (negCoord .and vp) (nounOf n) = (andSome vp.pred girls n)ᶜ := by
  ext w
  rw [mem_compl_iff]
  cases vp
  · show (¬∃ y, nounOf n y ∧ w ∈ haveBlueEyes (girls ⊔ y)) ↔ _
    exact not_congr ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩
  · show (¬∃ y, nounOf n y ∧ w ∈ wroteTogether (girls ⊔ y)) ↔ _
    exact not_congr ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩

theorem valueOf_negCoord_or (vp : Item .et) (n : Finset (Fin 4)) :
    valueOf (negCoord .or vp) (nounOf n) = (orSome vp.pred girls n)ᶜ := by
  ext w
  rw [mem_compl_iff]
  cases vp
  · show (¬(w ∈ haveBlueEyes girls ∨ ∃ y, nounOf n y ∧ w ∈ haveBlueEyes y)) ↔ _
    exact not_congr (or_congr Iff.rfl ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩)
  · show (¬(w ∈ wroteTogether girls ∨ ∃ y, nounOf n y ∧ w ∈ wroteTogether y)) ↔ _
    exact not_congr (or_congr Iff.rfl ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩)

theorem withAlternativesOf_negCoord_and (vp : Item .et) (n : Finset (Fin 4)) :
    withAlternativesOf (negCoord .and vp) (nounOf n) = compl <$> conj vp.pred girls n := by
  refine WithAlternatives.ext (valueOf_negCoord_and vp n) ?_
  rw [alternatives_compl]
  ext p
  cases vp <;>
  · show (∃ d' ∈ [negCoord .and _, negCoord .or _], valueOf d' (nounOf n) = p) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      valueOf_negCoord_and, valueOf_negCoord_or, conj, mem_image, mem_insert_iff,
      mem_singleton_iff, Item.pred]

/-! The derivations over the text of a row. -/

/-- The words of the conjunction sentences. `hole` is the noun of the item. -/
inductive Word
  | not | girls | and | or | any | hole | blue | wrote
  deriving DecidableEq, Repr

/-- The words by their written forms. -/
def forms : List (List String × Word) :=
  [(["i", "don't", "think", "that"], .not), (["the", "girls"], .girls), (["and"], .and),
    (["or"], .or), (["any"], .any), (["boys"], .hole), (["have", "blue", "eyes"], .blue),
    (["have", "ever", "written", "a", "paper", "together"], .wrote)]

/-- The words of a text: at each point the first form that is a prefix of what is left. -/
def segment : ℕ → List String → Option (List Word)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, ws =>
    match forms.find? fun p ↦ p.1.isPrefixOf ws with
    | some p => (segment fuel (ws.drop p.1.length)).map (p.2 :: ·)
    | none => none

/-- The words of an example. -/
def words (x : Examples.Example) : Option (List Word) :=
  let ws := (Datum.wordsOf x.datum.primaryText).map String.ofList
  segment ws.length ws

/-- A leaf at a category: an item or a trace of the type of the category. -/
abbrev DLeaf (c : CCG.Cat Atom) : Type := Leaf Item Γ (catTy c)

/-- The verb phrase category. -/
abbrev vpCat : CCG.Cat Atom := .slash .left (.atom .s) .dot (.atom .np)

/-- The category of a quantified subject. -/
abbrev qCat : CCG.Cat Atom := .slash .right (.atom .s) .dot vpCat

/-- The lexicon: the category and the item of each word, the noun of the item a trace. -/
def lexicon : Word → List (Sigma DLeaf)
  | .not => [⟨.slash .right (.atom .s) .dot (.atom .s), .word .not⟩]
  | .girls => [⟨.atom .np, .word .girls⟩]
  | .and => [⟨.slash .left (.slash .right qCat .dot qCat) .dot (.atom .np), .word .and⟩]
  | .or => [⟨.slash .left (.slash .right qCat .dot qCat) .dot (.atom .np), .word .or⟩]
  | .any => [⟨.slash .right qCat .dot (.atom .n), .word .some⟩]
  | .hole => [⟨.atom .n, .trace 1⟩]
  | .blue => [⟨vpCat, .word .blue⟩]
  | .wrote => [⟨vpCat, .word .wrote⟩]

/-- The derivation by application that a directional derivation is. -/
def toApplication : {σ : Signature (CCG.Cat Atom)} → dapplication.Term DLeaf σ →
    (application (B := Base)).Term (Leaf Item Γ) (Signature.map catTy σ)
  | _, .var x => .var x
  | _, .func (σ := .prod (.of _) (.of _)) f r =>
    match f with
    | .fa _ _ _ => .func Application.fa (toApplication r)
    | .ba _ _ _ => .func Application.ba (toApplication r)
  | _, .func (σ := .nil) f _ => nomatch f
  | _, .func (σ := .of _) f _ => nomatch f
  | _, .func (σ := .prod .nil _) f _ => nomatch f
  | _, .func (σ := .prod (.prod _ _) _) f _ => nomatch f
  | _, .func (σ := .prod (.of _) .nil) f _ => nomatch f
  | _, .func (σ := .prod (.of _) (.prod _ _)) f _ => nomatch f
  | _, .prod a b => .prod (toApplication a) (toApplication b)
  | _, .nil => .nil

/-- The derivations of a sentence over a string of words. -/
def derivationsOf (ws : List Word) : List Der :=
  (parses (L := dapplication) lexicon ws).filterMap fun
    | ⟨.atom .s, d⟩ => some (toApplication d)
    | _ => none

/-- The derivations of a sentence over the text of an example. -/
def derivations (x : Examples.Example) : List Der :=
  (words x).toList.flatMap derivationsOf

theorem words_ex26 : words .ex26 = some [.not, .girls, .and, .any, .hole, .blue] := by
  decide +kernel

theorem words_ex29 : words .ex29 = some [.not, .girls, .and, .any, .hole, .wrote] := by
  decide +kernel

theorem derivationsOf_and_blue :
    derivationsOf [.not, .girls, .and, .any, .hole, .blue] = [negCoord .and .blue] := by
  rfl

theorem derivationsOf_and_wrote :
    derivationsOf [.not, .girls, .and, .any, .hole, .wrote] = [negCoord .and .wrote] := by
  rfl

theorem derivations_ex26 : derivations .ex26 = [negCoord .and .blue] := by
  rw [derivations, words_ex26]
  exact (List.flatMap_singleton ..).trans derivationsOf_and_blue

theorem derivations_ex29 : derivations .ex29 = [negCoord .and .wrote] := by
  rw [derivations, words_ex29]
  exact (List.flatMap_singleton ..).trans derivationsOf_and_wrote

/-- (26) and (29), from their text: each has one derivation of a sentence, it is downward entailing
in the noun of the item, and the example is acceptable exactly when the sentence the derivation
gives, with the alternatives the derivation has, meets the Revised NPI Licensing Condition. -/
theorem derivations_licensing :
    (∀ d ∈ derivations .ex26, Antitone (valueOf d) ∧
      ((Examples.Example.ex26).datum.judgment.band = .accepted ↔
        LicensingCondition (fun n ↦ withAlternativesOf d (nounOf n)) boys)) ∧
    ∀ d ∈ derivations .ex29, Antitone (valueOf d) ∧
      ((Examples.Example.ex29).datum.judgment.band = .accepted ↔
        LicensingCondition (fun n ↦ withAlternativesOf d (nounOf n)) boys) := by
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · rw [derivations_ex26, List.mem_singleton] at hd
    subst hd
    refine ⟨antitone_valueOf _ (marking_negCoord _ _ (.inl rfl)), iff_of_false (by decide) ?_⟩
    rw [funext (withAlternativesOf_negCoord_and .blue)]
    exact not_licensingCondition_sentence26
  · rw [derivations_ex29, List.mem_singleton] at hd
    subst hd
    refine ⟨antitone_valueOf _ (marking_negCoord _ _ (.inl rfl)), iff_of_true (by decide) ?_⟩
    rw [funext (withAlternativesOf_negCoord_and .wrote)]
    exact licensingCondition_sentence29

end Derivation

/-! ### The judgments -/

/-- The Revised NPI Licensing Condition for the model of an example, read from its intervener, the
number of its conjoined DPs and the class of its predicate, for the sentences the models
instantiate. -/
def licensing? (x : Examples.Example) : Option Prop :=
  match x.coordination, x.number, x.numeral, x.quantifier, x.predicate with
  | some .and, some .plural, none, none, some .distributive =>
      some (Licensed path26 (alternatives ∘ conj haveBlueEyes girls) boys)
  | some .and, some .plural, none, none, some .collective =>
      some (Licensed path29 (alternatives ∘ conj wroteTogether girls) boys)
  | none, none, some .one, none, some .distributive =>
      some (Licensed path32a (alternatives ∘ numeral readPaper 1) univ)
  | none, none, some .four, none, some .distributive =>
      some (Licensed path32b (alternatives ∘ numeral readPaper 4) univ)
  | none, none, some .four, none, some .collective =>
      some (Licensed path32c (alternatives ∘ numeral wrotePaperTogether 4) univ)
  | none, none, none, some .all, none =>
      some (Licensed path37a (alternatives ∘ every didHomework univ) univ)
  | _, _, _, _, _ => none

theorem rows_licensing (x : Examples.Example) : ∀ p ∈ licensing? x,
    (x.datum.judgment.band = .accepted ↔ p) := by
  cases x <;> rintro p ⟨⟩ <;>
    first
      | exact iff_of_false (by decide) (licensed_path26_iff.not.2 not_licensingCondition_sentence26)
      | exact iff_of_true rfl (licensed_path29_iff.2 licensingCondition_sentence29)
      | exact iff_of_true rfl (licensed_path32a_iff.2 licensingCondition_sentence32a)
      | exact iff_of_false (by decide)
          (licensed_path32b_iff.not.2 not_licensingCondition_sentence32b)
      | exact iff_of_true rfl (licensed_path32c_iff.2 licensingCondition_sentence32c)
      | exact iff_of_false (by decide)
          (licensed_path37a_iff.not.2 not_licensingCondition_sentence37a)

theorem filter_isSome_licensing? :
    Examples.Example.all.filter (fun x ↦ (licensing? x).isSome) =
      [.ex26, .ex29, .ex32a, .ex32b, .ex32c, .ex37a] := by
  decide

/-- The entailment from the premise to the hypothesis of an inference judgment in the models, for
the sentences the models instantiate. -/
def entailment? : Examples.Inference → Option Prop
  | .inf23 => some ((haveBlueEyes girls ∪ haveBlueEyes boys)ᶜ ⊆ (haveBlueEyes (girls ∪ boys))ᶜ)
  | .inf24 => some ((wroteTogether girls ∪ wroteTogether boys)ᶜ ⊆ (wroteTogether (girls ∪ boys))ᶜ)
  | .inf27 => some ((sentence26 boys).ordinary ⊆ (sentence26 {2}).ordinary)
  | .inf28 =>
      some ((orSome haveBlueEyes girls boys)ᶜ ⊆ (andSome haveBlueEyes girls boys)ᶜ)
  | .inf30 => some ((sentence29 boys).ordinary ⊆ (sentence29 {2}).ordinary)
  | .inf31 =>
      some ((orSome wroteTogether girls boys)ᶜ ⊆ (andSome wroteTogether girls boys)ᶜ)
  | .inf33 => some ((sentence32b univ).ordinary ⊆ (sentence32b {0}).ordinary)
  | .inf34 => some ((someN readPaper 3 univ)ᶜ ⊆ (someN readPaper 4 univ)ᶜ)
  | .inf35 => some ((sentence32c univ).ordinary ⊆ (sentence32c {0}).ordinary)
  | .inf36 =>
      some ((someN wrotePaperTogether 3 univ)ᶜ ⊆ (someN wrotePaperTogether 4 univ)ᶜ)
  | .inf38met | .inf38collaborated => none

theorem inferences_entailment (i : Examples.Inference) : ∀ p ∈ entailment? i,
    (i.row.label = .entailment ↔ p) := by
  have h2 : ({2} : Finset (Fin 4)) ≤ boys := by decide
  cases i <;> rintro p ⟨⟩
  · exact iff_of_true rfl (compl_subset_compl.2 fun _ hw ↦
      Or.inl (antitone_haveBlueEyes Finset.subset_union_left hw))
  · refine iff_of_false (by decide) fun h ↦ h (a := girls ∪ boys) ?_ rfl
    simp only [wroteTogether, girls, boys, mem_compl_iff, mem_union, mem_ofPred_eq]; decide
  · exact iff_of_true rfl (compl_subset_compl.2 (monotone_andSome h2))
  · exact iff_of_true rfl (compl_subset_compl.2 (andSome_subset_orSome antitone_haveBlueEyes))
  · exact iff_of_true rfl (compl_subset_compl.2 (monotone_andSome h2))
  · exact iff_of_false (by decide) fun h ↦
      h univ_notMem_orSome_wroteTogether univ_mem_andSome_wroteTogether
  · exact iff_of_true rfl (compl_subset_compl.2 (monotone_someN 4 (subset_univ _)))
  · exact iff_of_true rfl (compl_subset_compl.2
      (someN_subset (fun y ↦ antitone_iff_forall_div.2 (div_readPaper y)) (by norm_num)))
  · exact iff_of_true rfl (compl_subset_compl.2 (monotone_someN 4 (subset_univ _)))
  · refine iff_of_false (by decide) fun h ↦
      h (a := (.univ, 0)) ?_ ⟨.univ, by simp, 0, trivial, rfl⟩
    rintro ⟨X, hX, y, -, hw⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj (hw : ((.univ : Finset (Fin 4)), (0 : Fin 2)) = (X, y))
    simp at hX

end BuccolaCrnic2021
