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

The judged examples with plural conjunctions, with numerals and with a universal quantifier are
read from their text. The words of an example are found by their written forms, each word has a
directional category and an item of the semantic type of that category, and the derivations over
the words are listed by the rules of application. Each of these examples has one derivation of a
sentence. Its value as a function of the noun of the item is downward entailing because of the
classes of its words, and with the alternatives got by replacing a word with a scale-mate it is
the model of the sentence given below with its scalar alternatives.

## Main definitions

* `BuccolaCrnic2021.LicensingCondition`: the Revised NPI Licensing Condition at a restrictor of the
  item.
* `BuccolaCrnic2021.Licensed`: some domain of the item meets the condition.
* `BuccolaCrnic2021.conj`, `BuccolaCrnic2021.numeral`, `BuccolaCrnic2021.every`: a conjunction, a
  numeral sentence and a universal sentence over the restrictor of the item, each with its scalar
  alternatives.
* `BuccolaCrnic2021.derivationsOf`: the derivations of a sentence over a string of words.
* `BuccolaCrnic2021.withAlternativesOf`: the sentence of a derivation with the alternatives the
  derivation has.
* `BuccolaCrnic2021.clauses`: the clauses of a derivation that contain the noun of the item.
* `BuccolaCrnic2021.Predicted`: some clause that contains the item, in some derivation over the
  text of an example, meets the condition.
* `BuccolaCrnic2021.entailment?`: the entailment in the models for an inference judgment.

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
  alternatives of the clause. A clause that is upward entailing in the restrictor and not
  constant does not meet the condition, so under negation it falls on the negated sentence. For
  a derived example the condition is evaluated of each clause of the derivation that contains
  the noun of the item: the clause below the negation is upward entailing by the classes of its
  words and fails it, and the negated sentence is the model.
* The condition is necessary for acceptability; the paper also reasons from its satisfaction to
  acceptability, and the models are paired with the judgments in both directions.
* Negation is complementation. A numeral sentence asserts a plurality of exactly that many, and a
  numeral's alternatives are the numerals of a scale, in the models *one* to *four*, the number
  of individuals. The universal and existential determiners are the substrate's.
* The models instantiate the conjunctions of plural DPs. In the inference judgments the tall
  boys are boy `2` and the long papers are paper `0`.
* In the derivations a trace stands for the noun of the item, so that a value is a function of
  the noun, and the world is a parameter of the values of the words. The categories are those of
  a categorial grammar with application alone, as sorts of a language of rules whose semantic
  types forget the direction. The written forms, the categories, the values of the words with
  their classes and the scale-mates are given by hand. An example is read when one of the two
  lexica has a form for each stretch of its text. The numeral and universal sentences have
  worlds with two components, and a derived sentence is its model at one of them.

## TODO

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

-- a sentence and its alternatives pulled back along a surjection meet the condition together
theorem licensingCondition_preimage {W' : Type u} [Preorder α] {π : W' → W}
    (hπ : Function.Surjective π) {S : α → WithAlternatives (Set W)} {n : α} :
    LicensingCondition (fun x ↦ (π ⁻¹' ·) <$> S x) n ↔ LicensingCondition S n := by
  have hmin : Minimal (· ∈ ((π ⁻¹' ·) <$> S n).alternatives) ((π ⁻¹' ·) <$> S n).ordinary ↔
      Minimal (· ∈ (S n).alternatives) (S n).ordinary := by
    have ha : ((π ⁻¹' ·) <$> S n).alternatives = (π ⁻¹' ·) '' (S n).alternatives := by
      ext; simp
    simp only [ha, WithAlternatives.ordinary_map, Minimal, hπ.preimage_injective.mem_set_image,
      forall_mem_image, hπ.preimage_subset_preimage_iff]
  exact ⟨fun ⟨hde, hm⟩ ↦ ⟨fun _ h ↦ hπ.preimage_subset_preimage_iff.1 (hde h), hmin.1 hm⟩,
    fun ⟨hde, hm⟩ ↦ ⟨fun _ h ↦ preimage_mono (hde h), hmin.2 hm⟩⟩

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

/-- *`n` individuals `R` some `N`* with the numerals of the scale `K` as alternatives. -/
def numeral (K : Set ℕ) (R : Finset E → P → Set W) (n : ℕ) (N : Set P) :
    WithAlternatives (Set W) :=
  ⟨someN R n N, (someN R · N) '' K⟩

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
theorem not_licensingCondition_numeral {K : Set ℕ} (h1 : 1 ∈ K)
    (hR : ∀ y w, Mereology.DIV {x | w ∈ R x y}) (hn : 1 ≤ n)
    (hne : ¬someN R 1 N ⊆ someN R n N) : ¬LicensingCondition (compl <$> numeral K R n ·) N :=
  fun h ↦ hne ((licensingCondition_compl_iff.1 h).2.2 ⟨1, h1, rfl⟩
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
  compl <$> numeral {1, 2, 3, 4} readPaper 1 N

/-- (32b) *I don't have four colleagues who have read any paper of mine*. -/
def sentence32b (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4 × Fin 2))) :=
  compl <$> numeral {1, 2, 3, 4} readPaper 4 N

/-- (32c) *I don't have four colleagues who have written any paper together*. -/
def sentence32c (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4) × Fin 2)) :=
  compl <$> numeral {1, 2, 3, 4} wrotePaperTogether 4 N

/-- (37a) *Not all students did any homework*. -/
def sentence37a (N : Set (Fin 2)) : WithAlternatives (Set (Finset (Fin 4 × Fin 2))) :=
  compl <$> every didHomework univ N

theorem div_readPaper (y : Fin 2) (w : Finset (Fin 4 × Fin 2)) :
    Mereology.DIV {x | w ∈ readPaper x y} :=
  fun _ _ hba ha x hx ↦ ha x (hba hx)

-- (32b), (33)–(34)
theorem not_licensingCondition_sentence32b : ¬LicensingCondition sentence32b univ :=
  not_licensingCondition_numeral (by simp) div_readPaper (by norm_num) fun h ↦ by
    obtain ⟨X, hX, y, -, hw⟩ := h (a := {(0, 0)}) ⟨{0}, rfl, 0, trivial, by simp [readPaper]⟩
    have hX0 : X ⊆ {0} := fun x hx ↦
      Finset.mem_singleton.2 (Prod.ext_iff.1 (Finset.mem_singleton.1 (hw x hx))).1
    have := Finset.card_le_card hX0
    simp [hX] at this

-- (32a)
theorem licensingCondition_sentence32a : LicensingCondition sentence32a univ := by
  refine licensingCondition_compl_iff.2
    ⟨fun _ h ↦ monotone_someN 1 h, ⟨⟨1, by simp, rfl⟩, ?_⟩⟩
  rintro _ ⟨k, hk, rfl⟩ -
  refine someN_subset (fun y ↦ antitone_iff_forall_div.2 (div_readPaper y)) ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hk
  omega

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

/-- The atomic syntactic categories: sentences, noun phrases, nouns and quantified objects. -/
inductive Atom
  | s | np | n | q
  deriving DecidableEq, Repr

/-- The semantic type of a category: a slash of either direction is a function type. -/
def catTy : CCG.Cat Atom → Ty Base
  | .atom .s => .t
  | .atom .np => .e
  | .atom .n => .et
  | .atom .q => .ett
  | .slash _ x _ y => catTy y ⇒ catTy x

/-- Application of a category to the category it looks for, on the side it looks to. -/
inductive DApp : CCG.Cat Atom → CCG.Cat Atom → CCG.Cat Atom → Type
  /-- Forward application. -/
  | fa (x y : CCG.Cat Atom) (m : CCG.Modality) : DApp (.slash .right x m y) y x
  /-- Backward application. -/
  | ba (x y : CCG.Cat Atom) (m : CCG.Modality) : DApp y (.slash .left x m y) x

/-- Directional application, as a language of rules over the categories. -/
@[reducible] def dapplication : ManySorted.Language (CCG.Cat Atom) :=
  .mk₂ (fun _ _ ↦ PEmpty) DApp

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

/-- The index of the trace that stands for the noun of the item is of the type of nouns. -/
abbrev Γ : ℕ → Ty Base := fun _ ↦ .et

/-- The category of a verb phrase. -/
abbrev vpCat : CCG.Cat Atom := .slash .left (.atom .s) .dot (.atom .np)

/-- The category of a quantified subject. -/
abbrev subjCat : CCG.Cat Atom := .slash .right (.atom .s) .dot vpCat

section Generic

variable {Item : Ty Base → Type} {Ent W Word : Type}

/-- A derivation of a sentence by application, over items and the trace. -/
abbrev Der (Item : Ty Base → Type) : Type :=
  Deriv (application (B := Base)) (Leaf Item Γ) .t

/-- The value of a derivation, as a function of the noun of the item, the world a parameter of
the values of the items. -/
def valueOf (val : W → ∀ {a : Ty Base}, Item a → a.Dom (Base.Dom Ent Unit)) (d : Der Item)
    (N : Ent → Prop) : Set W :=
  {w | d.realize inferInstance fun {_} l ↦
    Leaf.val (D := Base.Dom Ent Unit) (fun x _ ↦ val w x) l
      (Function.update (fun _ _ ↦ False) 1 N)}

/-- The values of the leaves at a world, a trace beside the item being empty. -/
def leafVal (val : W → ∀ {a : Ty Base}, Item a → a.Dom (Base.Dom Ent Unit)) (w : W)
    {a : Ty Base} (l : Leaf Item Γ a) : a.Dom (Base.Dom Ent Unit) :=
  Leaf.val (D := Base.Dom Ent Unit) (fun x _ ↦ val w x) l fun _ _ ↦ False

/-- A context of the noun of the item in a sentence. -/
abbrev Ctx (Item : Ty Base → Type) : Type :=
  Context (application (B := Base)) (Leaf Item Γ) .et .t

-- a derivation is downward entailing in the noun of the item when the context of the noun is
-- of the antitone class
theorem antitone_valueOf {val : W → ∀ {a : Ty Base}, Item a → a.Dom (Base.Dom Ent Unit)}
    {sigs : ∀ {a : Ty Base}, Item a → List ProjectivitySignature}
    (hs : ∀ (w : W) {a : Ty Base} (x : Item a), Signed (Base.Dom Ent Unit) (sigs x) a (val w x))
    (d : Der Item) (C : Ctx Item)
    (hd : ∀ N, valueOf val d N = {w | Context.realize inferInstance (leafVal val w) C N})
    (h : contextClass sigs C = .anti) : Antitone (valueOf val d) := fun N N' hN w ↦ by
  have hm := contextClass_sound (D := Base.Dom Ent Unit) (sigs := sigs) (ρ := leafVal val w)
    (fun x ↦ hs w x) (s := .et) trivial C trivial
  rw [h] at hm
  rw [hd N, hd N']
  exact ProjectivitySignature.holdsFor_anti_iff.1 hm hN

-- and upward entailing when the context is of the monotone class
theorem monotone_valueOf {val : W → ∀ {a : Ty Base}, Item a → a.Dom (Base.Dom Ent Unit)}
    {sigs : ∀ {a : Ty Base}, Item a → List ProjectivitySignature}
    (hs : ∀ (w : W) {a : Ty Base} (x : Item a), Signed (Base.Dom Ent Unit) (sigs x) a (val w x))
    (d : Der Item) (C : Ctx Item)
    (hd : ∀ N, valueOf val d N = {w | Context.realize inferInstance (leafVal val w) C N})
    (h : contextClass sigs C = .mono) : Monotone (valueOf val d) := fun N N' hN w ↦ by
  have hm := contextClass_sound (D := Base.Dom Ent Unit) (sigs := sigs) (ρ := leafVal val w)
    (fun x ↦ hs w x) (s := .et) trivial C trivial
  rw [h] at hm
  rw [hd N, hd N']
  exact ProjectivitySignature.holdsFor_mono_iff.1 hm hN

/-- The contexts of the noun of the item in a derivation. -/
def itemContexts (d : Der Item) : List (Ctx Item) :=
  d.leafContexts.filterMap fun
    | ⟨_, .trace n, C⟩ => if n = 1 then some C else none
    | _ => none

/-- The clauses of a derivation that contain the noun of the item, innermost first: the
sentences made by the initial segments of its context. -/
def clauses (d : Der Item) : List (Der Item) :=
  (itemContexts d).flatMap fun C ↦ C.prefixes.filterMap fun
    | ⟨.t, P⟩ => some (Context.plug P (.var (.trace 1)))
    | _ => none

/-- The derivations obtained by replacing words with scale-mates. -/
def alternativesOf (scale : ∀ {a : Ty Base}, Item a → List (Item a))
    {L : ManySorted.Language (Ty Base)} :
    {σ : Signature (Ty Base)} → L.Term (Leaf Item Γ) σ → List (L.Term (Leaf Item Γ) σ)
  | _, .var (.word x) => (scale x).map fun y ↦ .var (.word y)
  | _, .var (.trace n) => [.var (.trace n)]
  | _, .func f r => (alternativesOf scale r).map (.func f)
  | _, .prod a b =>
    (alternativesOf scale a).flatMap fun a' ↦ (alternativesOf scale b).map (.prod a')
  | _, .nil => [.nil]

/-- The sentence of a derivation with the alternatives the derivation has, as a function of the
noun of the item. -/
def withAlternativesOf (val : W → ∀ {a : Ty Base}, Item a → a.Dom (Base.Dom Ent Unit))
    (scale : ∀ {a : Ty Base}, Item a → List (Item a)) (d : Der Item) (N : Ent → Prop) :
    WithAlternatives (Set W) :=
  ⟨valueOf val d N, {p | ∃ d' ∈ alternativesOf scale d, valueOf val d' N = p}⟩

/-- A leaf at a category: an item or a trace of the type of the category. -/
abbrev DLeaf (Item : Ty Base → Type) (c : CCG.Cat Atom) : Type := Leaf Item Γ (catTy c)

/-- The derivation by application that a directional derivation is. -/
def toApplication : {σ : Signature (CCG.Cat Atom)} → dapplication.Term (DLeaf Item) σ →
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
def derivationsOf (lexicon : Word → List (Sigma (DLeaf Item))) (ws : List Word) :
    List (Der Item) :=
  (parses (L := dapplication) lexicon ws).filterMap fun
    | ⟨.atom .s, d⟩ => some (toApplication d)
    | _ => none

/-- The words of a text: at each point the first form that is a prefix of what is left. -/
def segment (forms : List (List String × Word)) : ℕ → List String → Option (List Word)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, ws =>
    match forms.find? fun p ↦ p.1.isPrefixOf ws with
    | some p => (segment forms fuel (ws.drop p.1.length)).map (p.2 :: ·)
    | none => none

/-- The words of an example, by their written forms. -/
def wordsOf (forms : List (List String × Word)) (x : Examples.Example) : Option (List Word) :=
  let ws := (Datum.wordsOf x.datum.primaryText).map String.ofList
  segment forms ws.length ws

end Generic

/-! #### Conjunctions -/

namespace Coord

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

/-- The scale-mates of an item, itself first. -/
def Item.scale : {a : Ty Base} → Item a → List (Item a)
  | _, .and => [.and, .or]
  | _, .or => [.or, .and]
  | _, x => [x]

/-- `[[[girls c] [some t₁]] vp]`: the clause of a coordinator and a predicate, with a trace for
the noun of the item. -/
def coord (c : Item coordTy) (vp : Item .et) : Der Item :=
  .binary .fa
    (.binary .fa (.binary .ba (.leaf (.word .girls)) (.leaf (.word c)))
      (.binary .fa (.leaf (.word .some)) (.leaf (.trace 1))))
    (.leaf (.word vp))

/-- `[not [[[girls c] [some t₁]] vp]]`: the clause under negation. -/
def negCoord (c : Item coordTy) (vp : Item .et) : Der Item :=
  .binary .fa (.leaf (.word .not)) (coord c vp)

theorem clauses_negCoord (c : Item coordTy) (vp : Item .et) :
    clauses (negCoord c vp) = [coord c vp, negCoord c vp] := rfl

/-- The context of the noun of the item in the clause. -/
def coordCtx (c : Item coordTy) (vp : Item .et) : Ctx Item :=
  (((Quiver.Path.nil : Context (application (B := Base)) (Leaf Item Γ) .et .et).cons
    (fnLeft (Deriv.leaf (.word .some)))).cons
    (fnLeft (Deriv.binary .ba (Deriv.leaf (.word .girls)) (Deriv.leaf (.word c))))).cons
    (argRight (Deriv.leaf (.word vp)))

/-- A context under negation. -/
def negCtx (C : Ctx Item) : Ctx Item :=
  Quiver.Path.cons C (fnLeft (a := .t) (b := .t) (Deriv.leaf (.word Item.not)))

theorem contextClass_negCtx (C : Ctx Item) :
    contextClass Item.signatures (negCtx C) =
      .anti * contextClass Item.signatures C := rfl

/-- The context of the noun of the item in the clause under negation. -/
def negCoordCtx (c : Item coordTy) (vp : Item .et) : Ctx Item :=
  negCtx (coordCtx c vp)

theorem contextClass_coordCtx (c : Item coordTy) (vp : Item .et) (hc : c = .and ∨ c = .or) :
    contextClass Item.signatures (coordCtx c vp) = .mono := by
  rcases hc with rfl | rfl <;> rfl

theorem contextClass_negCoordCtx (c : Item coordTy) (vp : Item .et) (hc : c = .and ∨ c = .or) :
    contextClass Item.signatures (negCoordCtx c vp) = .anti := by
  rw [negCoordCtx, contextClass_negCtx, contextClass_coordCtx c vp hc]
  rfl

/-- The noun *boys* restricted to a plurality: its nonempty parts. -/
def nounOf (n : Finset (Fin 4)) : Finset (Fin 4) → Prop := fun y ↦ y ≤ n ∧ y ≠ ⊥

/-- The predicate of pluralities that an item of the type of predicates denotes. -/
def Item.pred : Item .et → Finset (Fin 4) → Set (Finset (Fin 4))
  | .blue => haveBlueEyes
  | .wrote => wroteTogether

theorem valueOf_negCoord_and (vp : Item .et) (n : Finset (Fin 4)) :
    valueOf Item.val (negCoord .and vp) (nounOf n) = (andSome vp.pred girls n)ᶜ := by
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
    valueOf Item.val (negCoord .or vp) (nounOf n) = (orSome vp.pred girls n)ᶜ := by
  ext w
  rw [mem_compl_iff]
  cases vp
  · show (¬(w ∈ haveBlueEyes girls ∨ ∃ y, nounOf n y ∧ w ∈ haveBlueEyes y)) ↔ _
    exact not_congr (or_congr Iff.rfl ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩)
  · show (¬(w ∈ wroteTogether girls ∨ ∃ y, nounOf n y ∧ w ∈ wroteTogether y)) ↔ _
    exact not_congr (or_congr Iff.rfl ⟨fun ⟨y, ⟨hy, hne⟩, h⟩ ↦ ⟨y, hy, hne, h⟩,
      fun ⟨y, hy, hne, h⟩ ↦ ⟨y, ⟨hy, hne⟩, h⟩⟩)

theorem monotone_nounOf : Monotone nounOf := fun _ _ h _ hy ↦ ⟨hy.1.trans h, hy.2⟩

-- the clause without the negation is upward entailing and not constant, so it does not meet the
-- condition
theorem not_licensingCondition_coord (vp : Item .et) :
    ¬LicensingCondition
      (fun n ↦ withAlternativesOf Item.val Item.scale (coord .and vp) (nounOf n)) boys := by
  refine not_licensingCondition_of_monotone
    ((monotone_valueOf Item.signed _ (coordCtx .and vp) (fun _ ↦ rfl)
      (contextClass_coordCtx .and vp (.inl rfl))).comp monotone_nounOf)
    (bot_le : (⊥ : Finset (Fin 4)) ≤ boys) fun he ↦ ?_
  cases vp
  · have hw : (Finset.univ : Finset (Fin 4)) ∈
        valueOf Item.val (coord .and .blue) (nounOf boys) :=
      show ∃ y, nounOf boys y ∧ Finset.univ ∈ haveBlueEyes (girls ⊔ y) from
        ⟨{2}, ⟨by decide, by decide⟩, by simp [haveBlueEyes]⟩
    have he' : valueOf Item.val (coord .and .blue) (nounOf ⊥) =
        valueOf Item.val (coord .and .blue) (nounOf boys) := he
    rw [← he'] at hw
    obtain ⟨y, ⟨hy, hne⟩, -⟩ :
        ∃ y, nounOf ⊥ y ∧ Finset.univ ∈ haveBlueEyes (girls ⊔ y) := hw
    exact hne (le_bot_iff.1 hy)
  · have hw : (girls ∪ {2} : Finset (Fin 4)) ∈
        valueOf Item.val (coord .and .wrote) (nounOf boys) :=
      show ∃ y, nounOf boys y ∧ (girls ∪ {2} : Finset (Fin 4)) ∈ wroteTogether (girls ⊔ y) from
        ⟨{2}, ⟨by decide, by decide⟩, rfl⟩
    have he' : valueOf Item.val (coord .and .wrote) (nounOf ⊥) =
        valueOf Item.val (coord .and .wrote) (nounOf boys) := he
    rw [← he'] at hw
    obtain ⟨y, ⟨hy, hne⟩, -⟩ :
        ∃ y, nounOf ⊥ y ∧ (girls ∪ {2} : Finset (Fin 4)) ∈ wroteTogether (girls ⊔ y) := hw
    exact hne (le_bot_iff.1 hy)

-- the sentence a derivation gives is the negated conjunction with its *or*-alternative
theorem withAlternativesOf_negCoord_and (vp : Item .et) (n : Finset (Fin 4)) :
    withAlternativesOf Item.val Item.scale (negCoord .and vp) (nounOf n) =
      compl <$> conj vp.pred girls n := by
  refine WithAlternatives.ext (valueOf_negCoord_and vp n) ?_
  rw [alternatives_compl]
  ext p
  cases vp <;>
  · show (∃ d' ∈ [negCoord .and _, negCoord .or _], valueOf Item.val d' (nounOf n) = p) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      valueOf_negCoord_and, valueOf_negCoord_or, conj, mem_image, mem_insert_iff,
      mem_singleton_iff, Item.pred]

theorem antitone_valueOf_negCoord (c : Item coordTy) (vp : Item .et) (hc : c = .and ∨ c = .or) :
    Antitone (valueOf Item.val (negCoord c vp)) :=
  antitone_valueOf Item.signed _ (negCoordCtx c vp) (fun _ ↦ rfl)
    (contextClass_negCoordCtx c vp hc)

/-- The words of the conjunction sentences. `hole` is the noun of the item. -/
inductive Word
  | not | girls | and | or | any | hole | blue | wrote
  deriving DecidableEq, Repr

/-- The words by their written forms. -/
def forms : List (List String × Word) :=
  [(["i", "don't", "think", "that"], .not), (["the", "girls"], .girls), (["and"], .and),
    (["or"], .or), (["any"], .any), (["boys"], .hole), (["have", "blue", "eyes"], .blue),
    (["have", "ever", "written", "a", "paper", "together"], .wrote)]

/-- The lexicon: the category and the item of each word, the noun of the item a trace. -/
def lexicon : Word → List (Sigma (DLeaf Item))
  | .not => [⟨.slash .right (.atom .s) .dot (.atom .s), .word .not⟩]
  | .girls => [⟨.atom .np, .word .girls⟩]
  | .and => [⟨.slash .left (.slash .right subjCat .dot subjCat) .dot (.atom .np), .word .and⟩]
  | .or => [⟨.slash .left (.slash .right subjCat .dot subjCat) .dot (.atom .np), .word .or⟩]
  | .any => [⟨.slash .right subjCat .dot (.atom .n), .word .some⟩]
  | .hole => [⟨.atom .n, .trace 1⟩]
  | .blue => [⟨vpCat, .word .blue⟩]
  | .wrote => [⟨vpCat, .word .wrote⟩]

/-- The derivations of a sentence over the text of an example. -/
def derivations (x : Examples.Example) : List (Der Item) :=
  (wordsOf forms x).toList.flatMap (derivationsOf lexicon)

theorem wordsOf_ex26 :
    wordsOf forms .ex26 = some [.not, .girls, .and, .any, .hole, .blue] := by
  decide +kernel

theorem wordsOf_ex29 :
    wordsOf forms .ex29 = some [.not, .girls, .and, .any, .hole, .wrote] := by
  decide +kernel

theorem derivations_ex26 : derivations .ex26 = [negCoord .and .blue] := by
  rw [derivations, wordsOf_ex26]
  exact (List.flatMap_singleton ..).trans (by rfl)

theorem derivations_ex29 : derivations .ex29 = [negCoord .and .wrote] := by
  rw [derivations, wordsOf_ex29]
  exact (List.flatMap_singleton ..).trans (by rfl)

/-- A conjunction is predicted acceptable when some clause that contains the item, in some
derivation of its text, meets the Revised NPI Licensing Condition at the noun *boys*. -/
def Predicted (x : Examples.Example) : Prop :=
  ∃ d ∈ derivations x, ∃ d' ∈ clauses d,
    LicensingCondition (fun n ↦ withAlternativesOf Item.val Item.scale d' (nounOf n)) boys

end Coord

/-! #### Numerals and the universal quantifier -/

namespace Quant

/-- Entities: pluralities of the four individuals, and two papers or pieces of homework. -/
abbrev Ent : Type := Finset (Fin 4) ⊕ Fin 2

/-- A world: who read or did what, and the plurality that wrote a paper together with the
paper. -/
abbrev World : Type := Finset (Fin 4 × Fin 2) × (Finset (Fin 4) × Fin 2)

/-- The domains. -/
abbrev Dom : Base → Type := Base.Dom Ent Unit

/-- The type of a verb that takes a quantified object. -/
abbrev verbTy : Ty Base := .ett ⇒ .et

/-- The lexical items of the numeral sentences and the universal sentence. -/
inductive Item : Ty Base → Type
  | not : Item (.t ⇒ .t)
  | num (k : ℕ) : Item .det
  | every : Item .det
  | someQ : Item .det
  | colleagues : Item .et
  | students : Item .et
  | read : Item verbTy
  | wrote : Item verbTy
  | did : Item verbTy
  | together : Item (.et ⇒ .et)
  | any : Item .det

/-- The classes an item is in, in its successive arguments. -/
def Item.signatures : {a : Ty Base} → Item a → List ProjectivitySignature
  | _, .not => [.anti]
  | _, .num _ => [.mono, .mono]
  | _, .every => [.anti, .mono]
  | _, .someQ => [.mono, .mono]
  | _, .any => [.mono, .mono]
  | _, .read => [.mono]
  | _, .wrote => [.mono]
  | _, .did => [.mono]
  | _, .together => [.mono]
  | _, .colleagues => []
  | _, .students => []

/-- The value of an item at a world. -/
def Item.val (w : World) : {a : Ty Base} → Item a → a.Dom Dom
  | _, .not => Not
  | _, .num k => fun N P ↦ ∃ X : Finset (Fin 4), X.card = k ∧ N (.inl X) ∧ P (.inl X)
  | _, .every => fun R P ↦ ∀ e, R e → P e
  | _, .someQ => fun R P ↦ ∃ e, R e ∧ P e
  | _, .colleagues => fun _ ↦ True
  | _, .students => fun e ↦ ∃ x : Fin 4, e = .inl {x}
  | _, .read => fun Q e ↦ Q fun y ↦ ∃ X p, e = .inl X ∧ y = .inr p ∧ w.1 ∈ readPaper X p
  | _, .wrote => fun Q e ↦ Q fun y ↦
      ∃ X p, e = .inl X ∧ y = .inr p ∧ w.2 ∈ wrotePaperTogether X p
  | _, .did => fun Q e ↦ Q fun y ↦ ∃ x p, e = .inl {x} ∧ y = .inr p ∧ w.1 ∈ didHomework x p
  | _, .together => id
  | _, .any => fun N P ↦ ∃ y, N y ∧ P y

theorem Item.signed (w : World) :
    ∀ {a : Ty Base} (x : Item a), Signed Dom x.signatures a (x.val w)
  | _, .colleagues | _, .students => trivial
  | _, .not => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_anti_iff.2 fun _ _ h hb ha ↦ hb (h ha),
      fun _ ↦ trivial⟩
  | _, .any => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h _ ⟨y, hy, hp⟩ ↦ ⟨y, h y hy, hp⟩,
      fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h ⟨y, hy, hp⟩ ↦ ⟨y, hy, h y hp⟩, fun _ ↦ trivial⟩⟩
  | _, .someQ => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h _ ⟨y, hy, hp⟩ ↦ ⟨y, h y hy, hp⟩,
      fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h ⟨y, hy, hp⟩ ↦ ⟨y, hy, h y hp⟩, fun _ ↦ trivial⟩⟩
  | _, .num _ => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h _ ⟨X, hX, hN, hP⟩ ↦ ⟨X, hX, h _ hN, hP⟩,
      fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h ⟨X, hX, hN, hP⟩ ↦ ⟨X, hX, hN, h _ hP⟩, fun _ ↦ trivial⟩⟩
  | _, .every => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_anti_iff.2
        fun _ _ h _ hall e hr ↦ hall e (h e hr),
      fun _ ↦ ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2
        fun _ _ h hall e hr ↦ h e (hall e hr), fun _ ↦ trivial⟩⟩
  | _, .read => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2 fun _ _ h _ hq ↦ h _ hq,
      fun _ ↦ trivial⟩
  | _, .wrote => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2 fun _ _ h _ hq ↦ h _ hq,
      fun _ ↦ trivial⟩
  | _, .did => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2 fun _ _ h _ hq ↦ h _ hq,
      fun _ ↦ trivial⟩
  | _, .together => ⟨fun _ _ ↦ ProjectivitySignature.holdsFor_mono_iff.2 fun _ _ h ↦ h,
      fun _ ↦ trivial⟩

/-- The scale-mates of an item: a numeral competes with the numerals from one to four, and
*every* with the existential determiner. -/
def Item.scale : {a : Ty Base} → Item a → List (Item a)
  | _, .num _ => [.num 1, .num 2, .num 3, .num 4]
  | _, .every => [.every, .someQ]
  | _, .someQ => [.someQ, .every]
  | _, x => [x]

/-- `[[q n] [v [any t₁]]]`: a determiner with its noun, a verb, and the item as its object, with
a trace for the noun of the item. -/
def subj (q : Item .det) (n : Item .et) (v : Item verbTy) : Der Item :=
  .binary .fa (.binary .fa (.leaf (.word q)) (.leaf (.word n)))
    (.binary .fa (.leaf (.word v)) (.binary .fa (.leaf (.word .any)) (.leaf (.trace 1))))

/-- `[[q n] [[v [any t₁]] together]]`. -/
def subjTogether (q : Item .det) (n : Item .et) (v : Item verbTy) : Der Item :=
  .binary .fa (.binary .fa (.leaf (.word q)) (.leaf (.word n)))
    (.binary .ba
      (.binary .fa (.leaf (.word v)) (.binary .fa (.leaf (.word .any)) (.leaf (.trace 1))))
      (.leaf (.word .together)))

/-- `[not [[q n] [v [any t₁]]]]`: the clause under negation. -/
def negSubj (q : Item .det) (n : Item .et) (v : Item verbTy) : Der Item :=
  .binary .fa (.leaf (.word .not)) (subj q n v)

/-- `[not [[q n] [[v [any t₁]] together]]]`. -/
def negSubjTogether (q : Item .det) (n : Item .et) (v : Item verbTy) : Der Item :=
  .binary .fa (.leaf (.word .not)) (subjTogether q n v)

theorem clauses_negSubj (q : Item .det) (n : Item .et) (v : Item verbTy) :
    clauses (negSubj q n v) = [subj q n v, negSubj q n v] := rfl

theorem clauses_negSubjTogether (q : Item .det) (n : Item .et) (v : Item verbTy) :
    clauses (negSubjTogether q n v) = [subjTogether q n v, negSubjTogether q n v] := rfl

/-- The noun of the item restricted to a set of papers or pieces of homework. -/
def nounOf (S : Set (Fin 2)) : Ent → Prop := fun e ↦ ∃ p ∈ S, e = .inr p

theorem valueOf_read (k : ℕ) (S : Set (Fin 2)) :
    valueOf Item.val (negSubj (.num k) .colleagues .read) (nounOf S) =
      Prod.fst ⁻¹' (someN readPaper k S)ᶜ := by
  ext w
  show (¬∃ X : Finset (Fin 4), X.card = k ∧ True ∧ ∃ y, nounOf S y ∧ ∃ X' p,
    (Sum.inl X : Ent) = Sum.inl X' ∧ y = Sum.inr p ∧ w.1 ∈ readPaper X' p) ↔
      w.1 ∈ (someN readPaper k S)ᶜ
  rw [mem_compl_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨X, hX, -, _, ⟨q, hq, rfl⟩, X', p, hXX', hp, h⟩
    obtain rfl := Sum.inl.inj hXX'
    obtain rfl := Sum.inr.inj hp
    exact ⟨X, hX, q, hq, h⟩
  · rintro ⟨X, hX, p, hp, h⟩
    exact ⟨X, hX, trivial, .inr p, ⟨p, hp, rfl⟩, X, p, rfl, rfl, h⟩

theorem valueOf_wrote (k : ℕ) (S : Set (Fin 2)) :
    valueOf Item.val (negSubjTogether (.num k) .colleagues .wrote) (nounOf S) =
      Prod.snd ⁻¹' (someN wrotePaperTogether k S)ᶜ := by
  ext w
  show (¬∃ X : Finset (Fin 4), X.card = k ∧ True ∧ ∃ y, nounOf S y ∧ ∃ X' p,
    (Sum.inl X : Ent) = Sum.inl X' ∧ y = Sum.inr p ∧ w.2 ∈ wrotePaperTogether X' p) ↔
      w.2 ∈ (someN wrotePaperTogether k S)ᶜ
  rw [mem_compl_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨X, hX, -, _, ⟨q, hq, rfl⟩, X', p, hXX', hp, h⟩
    obtain rfl := Sum.inl.inj hXX'
    obtain rfl := Sum.inr.inj hp
    exact ⟨X, hX, q, hq, h⟩
  · rintro ⟨X, hX, p, hp, h⟩
    exact ⟨X, hX, trivial, .inr p, ⟨p, hp, rfl⟩, X, p, rfl, rfl, h⟩

open Quantifier in
theorem valueOf_every (S : Set (Fin 2)) :
    valueOf Item.val (negSubj .every .students .did) (nounOf S) =
      Prod.fst ⁻¹' {w | Det.every univ {x | ∃ y ∈ S, w ∈ didHomework x y}}ᶜ := by
  ext w
  show (¬∀ e : Ent, (∃ x : Fin 4, e = .inl {x}) → ∃ y, nounOf S y ∧ ∃ x p,
    e = Sum.inl {x} ∧ y = Sum.inr p ∧ w.1 ∈ didHomework x p) ↔ _
  rw [mem_preimage, mem_compl_iff]
  refine not_congr ⟨fun h x _ ↦ ?_, fun h e ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, x', p, hx', hp, hw⟩ := h (.inl {x}) ⟨x, rfl⟩
    obtain rfl := Finset.singleton_injective (Sum.inl.inj hx')
    obtain rfl := Sum.inr.inj hp
    exact ⟨q, hq, hw⟩
  · obtain ⟨y, hy, hw⟩ := h (mem_univ x)
    exact ⟨.inr y, ⟨y, hy, rfl⟩, x, y, hx, rfl, hw⟩

open Quantifier in
theorem valueOf_someQ (S : Set (Fin 2)) :
    valueOf Item.val (negSubj .someQ .students .did) (nounOf S) =
      Prod.fst ⁻¹' {w | Det.some univ {x | ∃ y ∈ S, w ∈ didHomework x y}}ᶜ := by
  ext w
  show (¬∃ e : Ent, (∃ x : Fin 4, e = .inl {x}) ∧ ∃ y, nounOf S y ∧ ∃ x p,
    e = Sum.inl {x} ∧ y = Sum.inr p ∧ w.1 ∈ didHomework x p) ↔ _
  rw [mem_preimage, mem_compl_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨q, hq, rfl⟩, x', p, hx', hp, hw⟩
    obtain rfl := Finset.singleton_injective (Sum.inl.inj hx')
    obtain rfl := Sum.inr.inj hp
    exact ⟨x, mem_univ x, q, hq, hw⟩
  · rintro ⟨x, -, y, hy, hw⟩
    exact ⟨.inl {x}, ⟨x, rfl⟩, .inr y, ⟨y, hy, rfl⟩, x, y, rfl, rfl, hw⟩

/-- A context under negation. -/
def negCtx (C : Ctx Item) : Ctx Item :=
  Quiver.Path.cons C (fnLeft (a := .t) (b := .t) (Deriv.leaf (.word Item.not)))

theorem contextClass_negCtx (C : Ctx Item) :
    contextClass Item.signatures (negCtx C) =
      .anti * contextClass Item.signatures C := rfl

theorem contextClass_negCtx_of_mono {C : Ctx Item}
    (h : contextClass Item.signatures C = .mono) :
    contextClass Item.signatures (negCtx C) = .anti := by
  rw [contextClass_negCtx, h]
  rfl

/-- The context of the noun of the item below a subject and a verb. -/
def subjCtx (q : Item .det) (n : Item .et) (v : Item verbTy) : Ctx Item :=
  (((Quiver.Path.nil : Context (application (B := Base)) (Leaf Item Γ) .et .et).cons
    (fnLeft (Deriv.leaf (.word .any)))).cons (fnLeft (Deriv.leaf (.word v)))).cons
    (fnLeft (Deriv.binary .fa (Deriv.leaf (.word q)) (Deriv.leaf (.word n))))

/-- The context of the noun of the item below a subject, a verb and *together*. -/
def subjTogetherCtx (q : Item .det) (n : Item .et) (v : Item verbTy) : Ctx Item :=
  ((((Quiver.Path.nil : Context (application (B := Base)) (Leaf Item Γ) .et .et).cons
    (fnLeft (Deriv.leaf (.word .any)))).cons (fnLeft (Deriv.leaf (.word v)))).cons
    (fnRight (Deriv.leaf (.word .together)))).cons
    (fnLeft (Deriv.binary .fa (Deriv.leaf (.word q)) (Deriv.leaf (.word n))))

theorem contextClass_subjCtx (k : ℕ) :
    contextClass Item.signatures (subjCtx (.num k) .colleagues .read) = .mono ∧
    contextClass Item.signatures (subjTogetherCtx (.num k) .colleagues .wrote) = .mono ∧
    contextClass Item.signatures (subjCtx .every .students .did) = .mono :=
  ⟨rfl, rfl, rfl⟩

theorem antitone_valueOf_negSubj (k : ℕ) :
    Antitone (valueOf Item.val (negSubj (.num k) .colleagues .read)) ∧
    Antitone (valueOf Item.val (negSubjTogether (.num k) .colleagues .wrote)) ∧
    Antitone (valueOf Item.val (negSubj .every .students .did)) :=
  ⟨antitone_valueOf Item.signed _ (negCtx (subjCtx (.num k) .colleagues .read)) (fun _ ↦ rfl)
      (contextClass_negCtx_of_mono (contextClass_subjCtx k).1),
    antitone_valueOf Item.signed _ (negCtx (subjTogetherCtx (.num k) .colleagues .wrote))
      (fun _ ↦ rfl) (contextClass_negCtx_of_mono (contextClass_subjCtx k).2.1),
    antitone_valueOf Item.signed _ (negCtx (subjCtx .every .students .did)) (fun _ ↦ rfl)
      (contextClass_negCtx_of_mono (contextClass_subjCtx k).2.2)⟩

theorem monotone_nounOf : Monotone nounOf := fun _ _ h _ ⟨p, hp, he⟩ ↦ ⟨p, h hp, he⟩

-- the clauses without the negation are upward entailing and not constant, so they do not meet
-- the condition
theorem not_licensingCondition_subj_read :
    ¬LicensingCondition (fun S ↦ withAlternativesOf Item.val Item.scale
      (subj (.num 4) .colleagues .read) (nounOf S)) univ := by
  refine not_licensingCondition_of_monotone
    ((monotone_valueOf Item.signed _ (subjCtx (.num 4) .colleagues .read) (fun _ ↦ rfl)
      (contextClass_subjCtx 4).1).comp monotone_nounOf) (empty_subset univ) fun he ↦ ?_
  have hw : ((Finset.univ, (∅, 0)) : World) ∈
      valueOf Item.val (subj (.num 4) .colleagues .read) (nounOf univ) :=
    show ∃ X : Finset (Fin 4), X.card = 4 ∧ True ∧ ∃ y, nounOf univ y ∧ ∃ X' p,
      (Sum.inl X : Ent) = Sum.inl X' ∧ y = Sum.inr p ∧
        (Finset.univ : Finset (Fin 4 × Fin 2)) ∈ readPaper X' p from
      ⟨.univ, by simp, trivial, .inr 0, ⟨0, trivial, rfl⟩, .univ, 0, rfl, rfl, by simp [readPaper]⟩
  have he' : valueOf Item.val (subj (.num 4) .colleagues .read) (nounOf ∅) =
      valueOf Item.val (subj (.num 4) .colleagues .read) (nounOf univ) := he
  rw [← he'] at hw
  obtain ⟨_, -, -, _, ⟨_, hp, -⟩, -⟩ :
      ∃ X : Finset (Fin 4), X.card = 4 ∧ True ∧ ∃ y, nounOf ∅ y ∧ ∃ X' p,
        (Sum.inl X : Ent) = Sum.inl X' ∧ y = Sum.inr p ∧
          (Finset.univ : Finset (Fin 4 × Fin 2)) ∈ readPaper X' p := hw
  exact hp

theorem not_licensingCondition_subj_every :
    ¬LicensingCondition (fun S ↦ withAlternativesOf Item.val Item.scale
      (subj .every .students .did) (nounOf S)) univ := by
  refine not_licensingCondition_of_monotone
    ((monotone_valueOf Item.signed _ (subjCtx .every .students .did) (fun _ ↦ rfl)
      (contextClass_subjCtx 4).2.2).comp monotone_nounOf) (empty_subset univ) fun he ↦ ?_
  have hw : ((Finset.univ, (∅, 0)) : World) ∈
      valueOf Item.val (subj .every .students .did) (nounOf univ) :=
    show ∀ e : Ent, (∃ x : Fin 4, e = .inl {x}) → ∃ y, nounOf univ y ∧ ∃ x p,
      e = Sum.inl {x} ∧ y = Sum.inr p ∧
        (Finset.univ : Finset (Fin 4 × Fin 2)) ∈ didHomework x p from
      fun _ ⟨x, hx⟩ ↦ ⟨.inr 0, ⟨0, trivial, rfl⟩, x, 0, hx, rfl, by simp [didHomework]⟩
  have he' : valueOf Item.val (subj .every .students .did) (nounOf ∅) =
      valueOf Item.val (subj .every .students .did) (nounOf univ) := he
  rw [← he'] at hw
  obtain ⟨_, ⟨_, hp, -⟩, -⟩ := (show ∀ e : Ent, (∃ x : Fin 4, e = .inl {x}) → ∃ y,
    nounOf ∅ y ∧ ∃ x p, e = Sum.inl {x} ∧ y = Sum.inr p ∧
      (Finset.univ : Finset (Fin 4 × Fin 2)) ∈ didHomework x p from hw) (.inl {0}) ⟨0, rfl⟩
  exact hp

-- the sentences the derivations give are the models above, at the first or the second
-- component of a world
theorem withAlternativesOf_read (k : ℕ) (S : Set (Fin 2)) :
    withAlternativesOf Item.val Item.scale (negSubj (.num k) .colleagues .read) (nounOf S) =
      (Prod.fst ⁻¹' ·) <$> (compl <$> numeral {1, 2, 3, 4} readPaper k S) := by
  refine WithAlternatives.ext (valueOf_read k S) ?_
  ext p
  show (∃ d' ∈ [negSubj (.num 1) .colleagues .read, negSubj (.num 2) .colleagues .read,
    negSubj (.num 3) .colleagues .read, negSubj (.num 4) .colleagues .read],
      valueOf Item.val d' (nounOf S) = p) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    valueOf_read, WithAlternatives.mem_alternatives_map, numeral, mem_image, mem_insert_iff,
    mem_singleton_iff, exists_exists_and_eq_and]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩,
    by rintro ⟨a, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp⟩

theorem withAlternativesOf_wrote (k : ℕ) (S : Set (Fin 2)) :
    withAlternativesOf Item.val Item.scale (negSubjTogether (.num k) .colleagues .wrote)
        (nounOf S) =
      (Prod.snd ⁻¹' ·) <$> (compl <$> numeral {1, 2, 3, 4} wrotePaperTogether k S) := by
  refine WithAlternatives.ext (valueOf_wrote k S) ?_
  ext p
  show (∃ d' ∈ [negSubjTogether (.num 1) .colleagues .wrote,
    negSubjTogether (.num 2) .colleagues .wrote, negSubjTogether (.num 3) .colleagues .wrote,
    negSubjTogether (.num 4) .colleagues .wrote], valueOf Item.val d' (nounOf S) = p) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    valueOf_wrote, WithAlternatives.mem_alternatives_map, numeral, mem_image, mem_insert_iff,
    mem_singleton_iff, exists_exists_and_eq_and]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩,
    by rintro ⟨a, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp⟩

theorem withAlternativesOf_every (S : Set (Fin 2)) :
    withAlternativesOf Item.val Item.scale (negSubj .every .students .did) (nounOf S) =
      (Prod.fst ⁻¹' ·) <$> (compl <$> every didHomework univ S) := by
  refine WithAlternatives.ext (valueOf_every S) ?_
  ext p
  show (∃ d' ∈ [negSubj .every .students .did, negSubj .someQ .students .did],
    valueOf Item.val d' (nounOf S) = p) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    valueOf_every, valueOf_someQ, WithAlternatives.mem_alternatives_map, every, mem_insert_iff,
    mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  exact ⟨by rintro (rfl | rfl) <;> exact ⟨_, by simp, rfl⟩,
    by rintro ⟨a, (rfl | rfl), rfl⟩ <;> simp⟩

/-- The words of the numeral sentences and the universal sentence. `hole` is the noun of the
item. -/
inductive Word
  | not | num (k : ℕ) | all | colleagues | students | read | wrote | did | together | any | hole
  deriving DecidableEq, Repr

/-- The words by their written forms. -/
def forms : List (List String × Word) :=
  [(["i", "don't", "have"], .not), (["not"], .not), (["one"], .num 1), (["four"], .num 4),
    (["all"], .all), (["colleague", "who", "has"], .colleagues),
    (["colleagues", "who", "have"], .colleagues), (["students"], .students), (["read"], .read),
    (["written"], .wrote), (["did"], .did), (["together"], .together), (["any"], .any),
    (["paper", "of", "mine"], .hole), (["paper"], .hole), (["homework"], .hole)]

/-- The lexicon: the category and the item of each word, the noun of the item a trace. -/
def lexicon : Word → List (Sigma (DLeaf Item))
  | .not => [⟨.slash .right (.atom .s) .dot (.atom .s), .word .not⟩]
  | .num k => [⟨.slash .right subjCat .dot (.atom .n), .word (.num k)⟩]
  | .all => [⟨.slash .right subjCat .dot (.atom .n), .word .every⟩]
  | .colleagues => [⟨.atom .n, .word .colleagues⟩]
  | .students => [⟨.atom .n, .word .students⟩]
  | .read => [⟨.slash .right vpCat .dot (.atom .q), .word .read⟩]
  | .wrote => [⟨.slash .right vpCat .dot (.atom .q), .word .wrote⟩]
  | .did => [⟨.slash .right vpCat .dot (.atom .q), .word .did⟩]
  | .together => [⟨.slash .left vpCat .dot vpCat, .word .together⟩]
  | .any => [⟨.slash .right (.atom .q) .dot (.atom .n), .word .any⟩]
  | .hole => [⟨.atom .n, .trace 1⟩]

/-- The derivations of a sentence over the text of an example. -/
def derivations (x : Examples.Example) : List (Der Item) :=
  (wordsOf forms x).toList.flatMap (derivationsOf lexicon)

theorem wordsOf_ex32a :
    wordsOf forms .ex32a = some [.not, .num 1, .colleagues, .read, .any, .hole] := by
  decide +kernel

theorem wordsOf_ex32b :
    wordsOf forms .ex32b = some [.not, .num 4, .colleagues, .read, .any, .hole] := by
  decide +kernel

theorem wordsOf_ex32c :
    wordsOf forms .ex32c =
      some [.not, .num 4, .colleagues, .wrote, .any, .hole, .together] := by
  decide +kernel

theorem wordsOf_ex37a :
    wordsOf forms .ex37a = some [.not, .all, .students, .did, .any, .hole] := by
  decide +kernel

theorem derivations_ex32a : derivations .ex32a = [negSubj (.num 1) .colleagues .read] := by
  rw [derivations, wordsOf_ex32a]
  exact (List.flatMap_singleton ..).trans (by rfl)

theorem derivations_ex32b : derivations .ex32b = [negSubj (.num 4) .colleagues .read] := by
  rw [derivations, wordsOf_ex32b]
  exact (List.flatMap_singleton ..).trans (by rfl)

theorem derivations_ex32c :
    derivations .ex32c = [negSubjTogether (.num 4) .colleagues .wrote] := by
  rw [derivations, wordsOf_ex32c]
  exact (List.flatMap_singleton ..).trans (by rfl)

theorem derivations_ex37a : derivations .ex37a = [negSubj .every .students .did] := by
  rw [derivations, wordsOf_ex37a]
  exact (List.flatMap_singleton ..).trans (by rfl)

/-- A numeral or universal sentence is predicted acceptable when some clause that contains the
item, in some derivation of its text, meets the Revised NPI Licensing Condition at the
unrestricted noun. -/
def Predicted (x : Examples.Example) : Prop :=
  ∃ d ∈ derivations x, ∃ d' ∈ clauses d,
    LicensingCondition (fun S ↦ withAlternativesOf Item.val Item.scale d' (nounOf S)) univ

end Quant

end Derivation



/-! ### The judgments -/

/-- An example is predicted acceptable when some clause that contains the item, in some
derivation of its text, meets the Revised NPI Licensing Condition. -/
def Predicted (x : Examples.Example) : Prop := Coord.Predicted x ∨ Quant.Predicted x

/-- The examples whose text one of the two lexica reads. -/
def covered (x : Examples.Example) : Bool :=
  (wordsOf Coord.forms x).isSome || (wordsOf Quant.forms x).isSome

theorem filter_covered :
    Examples.Example.all.filter covered = [.ex26, .ex29, .ex32a, .ex32b, .ex32c, .ex37a] := by
  decide +kernel

theorem Coord.not_predicted_ex26 : ¬Coord.Predicted .ex26 := fun ⟨d, hd, d', hd', h⟩ ↦ by
  rw [Coord.derivations_ex26, List.mem_singleton] at hd
  subst hd
  rw [Coord.clauses_negCoord] at hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl
  · exact Coord.not_licensingCondition_coord .blue h
  · rw [funext (Coord.withAlternativesOf_negCoord_and .blue)] at h
    exact not_licensingCondition_sentence26 h

theorem Coord.predicted_ex29 : Coord.Predicted .ex29 :=
  ⟨_, by rw [Coord.derivations_ex29]; exact List.mem_singleton_self _,
    Coord.negCoord .and .wrote, by rw [Coord.clauses_negCoord]; simp, by
    rw [funext (Coord.withAlternativesOf_negCoord_and .wrote)]
    exact licensingCondition_sentence29⟩

theorem Quant.predicted_ex32a : Quant.Predicted .ex32a :=
  ⟨_, by rw [Quant.derivations_ex32a]; exact List.mem_singleton_self _,
    Quant.negSubj (.num 1) .colleagues .read, by rw [Quant.clauses_negSubj]; simp, by
    rw [funext (Quant.withAlternativesOf_read 1)]
    exact (licensingCondition_preimage Prod.fst_surjective).2 licensingCondition_sentence32a⟩

theorem Quant.not_predicted_ex32b : ¬Quant.Predicted .ex32b := fun ⟨d, hd, d', hd', h⟩ ↦ by
  rw [Quant.derivations_ex32b, List.mem_singleton] at hd
  subst hd
  rw [Quant.clauses_negSubj] at hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl
  · exact Quant.not_licensingCondition_subj_read h
  · rw [funext (Quant.withAlternativesOf_read 4)] at h
    exact not_licensingCondition_sentence32b
      ((licensingCondition_preimage Prod.fst_surjective).1 h)

theorem Quant.predicted_ex32c : Quant.Predicted .ex32c :=
  ⟨_, by rw [Quant.derivations_ex32c]; exact List.mem_singleton_self _,
    Quant.negSubjTogether (.num 4) .colleagues .wrote,
    by rw [Quant.clauses_negSubjTogether]; simp, by
    rw [funext (Quant.withAlternativesOf_wrote 4)]
    exact (licensingCondition_preimage Prod.snd_surjective).2 licensingCondition_sentence32c⟩

theorem Quant.not_predicted_ex37a : ¬Quant.Predicted .ex37a := fun ⟨d, hd, d', hd', h⟩ ↦ by
  rw [Quant.derivations_ex37a, List.mem_singleton] at hd
  subst hd
  rw [Quant.clauses_negSubj] at hd'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
  rcases hd' with rfl | rfl
  · exact Quant.not_licensingCondition_subj_every h
  · rw [funext Quant.withAlternativesOf_every] at h
    exact not_licensingCondition_sentence37a
      ((licensingCondition_preimage Prod.fst_surjective).1 h)

/-- An example whose text the lexica read is acceptable exactly when some clause that contains the
item, in some derivation over its text, meets the Revised NPI Licensing Condition: the
conjunctions (26) and (29), the numerals (32a), (32b) and (32c), and the universal (37a). -/
theorem derivations_licensing (x : Examples.Example) (h : covered x = true) :
    x.datum.judgment.band = .accepted ↔ Predicted x := by
  have hq26 : Quant.derivations .ex26 = [] := by
    rw [Quant.derivations, show wordsOf Quant.forms .ex26 = none by decide +kernel]; rfl
  have hc32b : Coord.derivations .ex32b = [] := by
    rw [Coord.derivations, show wordsOf Coord.forms .ex32b = none by decide +kernel]; rfl
  have hc37a : Coord.derivations .ex37a = [] := by
    rw [Coord.derivations, show wordsOf Coord.forms .ex37a = none by decide +kernel]; rfl
  cases x <;> try exact absurd h (by decide +kernel)
  · exact iff_of_false (by decide) fun hp ↦ hp.elim Coord.not_predicted_ex26
      fun ⟨_, hd, _⟩ ↦ by rw [hq26] at hd; exact absurd hd List.not_mem_nil
  · exact iff_of_true (by decide) (.inl Coord.predicted_ex29)
  · exact iff_of_true (by decide) (.inr Quant.predicted_ex32a)
  · exact iff_of_false (by decide) fun hp ↦ hp.elim
      (fun ⟨_, hd, _⟩ ↦ by rw [hc32b] at hd; exact List.not_mem_nil hd)
      Quant.not_predicted_ex32b
  · exact iff_of_true (by decide) (.inr Quant.predicted_ex32c)
  · exact iff_of_false (by decide) fun hp ↦ hp.elim
      (fun ⟨_, hd, _⟩ ↦ by rw [hc37a] at hd; exact List.not_mem_nil hd)
      Quant.not_predicted_ex37a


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
