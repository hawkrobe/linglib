module

public import Linglib.Logic.Assignment
public import Linglib.Semantics.Reference.Definiteness
public import Linglib.Semantics.Reference.Iota
public import Linglib.Semantics.Reference.Definite
public import Linglib.Semantics.Possession.Quantifier
public import Linglib.Semantics.Presupposition.Strawson

/-!
# Definite descriptions

A definite description denotes `iota` of a restrictor at a context and a situation: the only
member of the restrictor there, and nothing when there is none or several. The
[uniqueness definite](##Definite.unique) is the weak article of Schwarz and the covert iota of a
bare noun over a restrictor of atoms. The [anaphoric definite](##Definite.anaphoric), his strong
article, narrows the
restrictor to the value of an index, so that [the index selects the referent and the situation
only decides definedness](##Definite.mem_anaphoric), whereas the uniqueness definite's referent
covaries with the situation. The [possessive](##Definite.possessive) is the iota over the
restrictor relationalized by the possession relation, Barker's `Possession.π`, at the possessor,
and [anaphora is the possessive over identity to the
antecedent](##Definite.anaphoric_eq_possessive). An article strength [realizes one of the
two](##Definite.ofStrength). On individuals ordered by part-of, the maximal definite
`Definite.maximal` denotes the largest member of the restrictor, the uniqueness definite of the
set of largest members. It is the uniqueness definite on a restrictor of atoms
(`Definite.maximal_eq_unique_of_forall_isMin`), and it is what an article of uniqueness strength
denotes, so that a plural definite denotes the sum of its restrictor.

Predicating a scope of the uniqueness or the anaphoric definite gives [the same value at
comparable restrictors wherever both values are
defined](##Definite.isStrawsonUE_and_isStrawsonDE_unique_toTrivalent), so the restrictor of either
is a Strawson upward and Strawson downward entailing position.

## Implementation notes

The resource situation is a Reader argument of the denotation, as the assignment is: a situation
pronoun binding it, as Hanink proposes, is composition above the description,
`fun gs ↦ Definite.unique R g (gs n)`, not part of it. A bare noun read by the covert iota and a
noun with the weak article differ in form and not in meaning, as do a demonstrative and the strong
article, so each pair is one definite here; which forms a language has is a fact about its
determiner inventory. Indefinites do not denote a partial individual and are not descriptions. A
demonstrative's deictic content belongs to the determiner (`DemonstrativeDeterminer.denote`).

## References

* [schwarz-2009]
* [patel-grosz-grosz-2017]
* [hanink-2021]
* [moroney-2021]
* [russell-1905]
* [sharvy-1980]
* [barker-2011]
* [peters-westerstahl-2006]
-/

@[expose] public section

namespace Definite

variable {Ctx W E ι : Type*} {R : Ctx → W → Set E} {c : Ctx} {s : W} {x : E}

/-! ### The uniqueness definite -/

/-- The uniqueness definite over a restrictor denotes the only member of the restrictor at the
context and the situation: the Russellian iota, the weak article of [schwarz-2009]. -/
noncomputable def unique (R : Ctx → W → Set E) : Definite Ctx W E := fun c s ↦ iota (R c s)

/-- The uniqueness definite denotes `x` iff `x` is the unique satisfier of the restrictor at the
situation. -/
@[simp] theorem mem_unique : x ∈ unique R c s ↔ x ∈ R c s ∧ ∀ y ∈ R c s, y = x :=
  mem_iota

/-- The uniqueness definite is defined iff the restrictor has a unique satisfier at the
situation. -/
theorem unique_dom : (unique R c s).Dom ↔ ∃! x, x ∈ R c s :=
  iota_dom

/-- The uniqueness definite is undefined where the restrictor has two satisfiers. -/
theorem unique_eq_none_of_ne {y : E} (hx : x ∈ R c s) (hy : y ∈ R c s) (hne : x ≠ y) :
    unique R c s = Part.none :=
  iota_eq_none_of_ne hx hy hne

/-! ### The maximal definite -/

section Maximal

variable [PartialOrder E]

/-- The maximal definite over a restrictor denotes the largest member of the restrictor at the
context and the situation, the article of [sharvy-1980]: *the dogs* is the sum of the dogs. -/
noncomputable def maximal (R : Ctx → W → Set E) : Definite Ctx W E :=
  fun c s ↦ iota {x | IsGreatest (R c s) x}

@[simp] theorem mem_maximal : x ∈ maximal R c s ↔ IsGreatest (R c s) x :=
  mem_iota_isGreatest

theorem maximal_dom : (maximal R c s).Dom ↔ ∃ d, IsGreatest (R c s) d :=
  iota_isGreatest_dom

/-- Where no member of the restrictor is part of another, the maximal definite is the
uniqueness definite. -/
theorem maximal_eq_unique_of_isAntichain (h : IsAntichain (· ≤ ·) (R c s)) :
    maximal R c s = unique R c s :=
  h.iota_isGreatest

/-- On a restrictor of atoms the maximal definite is the uniqueness definite: *the dog* is the
only dog. -/
theorem maximal_eq_unique_of_forall_isMin (h : ∀ x ∈ R c s, IsMin x) :
    maximal R c s = unique R c s :=
  maximal_eq_unique_of_isAntichain fun _ _ _ hb hne hab ↦ hne (hab.antisymm (h _ hb hab))

end Maximal

/-! ### The anaphoric definite -/

section Anaphoric

variable {R : (ι → E) → W → Set E} {d : ι} {g : ι → E}

/-- The anaphoric definite is the uniqueness definite over the restrictor narrowed to the value of
the index `d`, the strong article of [schwarz-2009]. -/
noncomputable def anaphoric (R : (ι → E) → W → Set E) (d : ι) : Definite (ι → E) W E :=
  unique fun g s ↦ R g s ∩ {g d}

/-- The anaphoric definite denotes `x` iff `x` is its antecedent and the restrictor holds of the
antecedent at the situation, so the index selects and the situation only decides definedness. -/
@[simp] theorem mem_anaphoric : x ∈ anaphoric R d g s ↔ g d ∈ R g s ∧ x = g d :=
  (Set.Subsingleton.mem_iota (s := R g s ∩ {g d}) fun _ ha _ hb ↦ ha.2.trans hb.2.symm).trans
    ⟨fun ⟨h, hx⟩ ↦ ⟨hx ▸ h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨hx ▸ h, hx⟩⟩

/-- The anaphoric definite is defined iff the restrictor holds of its antecedent at the
situation. -/
theorem anaphoric_dom : (anaphoric R d g s).Dom ↔ g d ∈ R g s := by
  rw [Part.dom_iff_mem]
  simp only [mem_anaphoric, exists_eq_right]

/-- Wherever the anaphoric definite is defined its referent is the antecedent, so the referent
does not covary with the situation. -/
theorem anaphoric_rigid {s' : W} {x' : E} (h : x ∈ anaphoric R d g s)
    (h' : x' ∈ anaphoric R d g s') : x = x' :=
  (mem_anaphoric.1 h).2.trans (mem_anaphoric.1 h').2.symm

/-- Where the antecedent is the only satisfier of the restrictor, the anaphoric definite denotes
as the uniqueness definite. -/
theorem anaphoric_eq_unique_of_forall_eq (h : ∀ y ∈ R g s, y = g d) :
    anaphoric R d g s = unique R g s :=
  congrArg iota <| Set.inter_eq_left.2 h

/-- An article strength realizes the maximal definite over a restrictor for uniqueness, which on
a restrictor of atoms is the uniqueness definite, and the anaphoric definite for familiarity,
`idx` being the anaphoric index. -/
noncomputable def ofStrength [PartialOrder E] (p : Strength) (R : (ι → E) → W → Set E)
    (idx : ι) : Definite (ι → E) W E :=
  match p with
  | .uniqueness => maximal R
  | .familiarity => anaphoric R idx

@[simp] theorem ofStrength_uniqueness [PartialOrder E] (idx : ι) :
    ofStrength .uniqueness R idx = maximal R := rfl

@[simp] theorem ofStrength_familiarity [PartialOrder E] (idx : ι) :
    ofStrength .familiarity R idx = anaphoric R idx := rfl

end Anaphoric

/-! ### The possessive -/

section Possessive

variable {possessor : Ctx → W → E} {rel : Ctx → W → E → E → Prop}

/-- The possessive is the uniqueness definite over the satisfiers of the restrictor that stand in
`rel` to the `possessor`. -/
noncomputable def possessive (R : Ctx → W → Set E) (possessor : Ctx → W → E)
    (rel : Ctx → W → E → E → Prop) : Definite Ctx W E :=
  unique fun c s ↦ Possession.π (R c s) (fun x ↦ {y | rel c s x y}) (possessor c s)

/-- The possessive denotes `x` iff `x` is the unique satisfier of the restrictor that stands in the
possession relation to the possessor. -/
theorem mem_possessive :
    x ∈ possessive R possessor rel c s ↔
      (x ∈ R c s ∧ rel c s (possessor c s) x) ∧
        ∀ y, y ∈ R c s ∧ rel c s (possessor c s) y → y = x :=
  mem_iota

/-- The possessive is defined iff exactly one satisfier of the restrictor stands in the
possession relation to the possessor. -/
theorem possessive_dom :
    (possessive R possessor rel c s).Dom ↔ ∃! x, x ∈ R c s ∧ rel c s (possessor c s) x :=
  iota_dom

theorem possNP_iff_exists_mem_possessive (B : Set E) :
    Possession.PossNP (Quantifier.individual (possessor c s)) Quantifier.Det.the (rel c s)
        (R c s) B ↔ ∃ x ∈ possessive R possessor rel c s, x ∈ B := by
  rw [Possession.possNP_individual_the, Quantifier.Det.the_iff_exists_mem_iota]
  rfl

/-- The anaphoric definite is the possessive whose possessor is the antecedent and whose relation
is identity, so anaphora is relational anaphora to the referent itself. -/
theorem anaphoric_eq_possessive (R : (ι → E) → W → Set E) (d : ι) :
    anaphoric R d = possessive R (fun g _ ↦ g d) fun _ _ y x ↦ x = y := rfl

end Possessive

/-! ### Strawson monotonicity in the restrictor -/

section Strawson

open Presupposition

variable {α : Type*} [Preorder α] {nd : α → Definite Ctx W E} {scope : E → W → Prop}

/-- Predication of a family of definites whose referents agree at comparable parameters is
Strawson upward and Strawson downward entailing in the parameter. -/
theorem isStrawsonUE_and_isStrawsonDE_toTrivalent
    (h : ∀ ⦃a b⦄, a ≤ b → ∀ ⦃w x y⦄, x ∈ nd a c w → y ∈ nd b c w → x = y) :
    IsStrawsonUE (fun a ↦ (nd a).toTrivalent scope c) ∧
      IsStrawsonDE fun a ↦ (nd a).toTrivalent scope c := by
  refine isStrawsonUE_and_isStrawsonDE_iff.2 fun a b hab w ha hb ↦ ?_
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 ha))
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (not_not.1 (mt toTrivalent_eq_undefined_iff.2 hb))
  rw [toTrivalent, presupOfReferent_of_mem hx, toTrivalent, presupOfReferent_of_mem hy,
    h hab hx hy]

/-- Predication of the uniqueness definite is Strawson upward and Strawson downward entailing in
the restrictor: where a restrictor and a larger one each have one member, it is the same one. -/
theorem isStrawsonUE_and_isStrawsonDE_unique_toTrivalent (scope : E → W → Prop) (c : Ctx) :
    IsStrawsonUE (fun R : Ctx → W → Set E ↦ (unique R).toTrivalent scope c) ∧
      IsStrawsonDE fun R : Ctx → W → Set E ↦ (unique R).toTrivalent scope c :=
  isStrawsonUE_and_isStrawsonDE_toTrivalent fun _ _ hab _ _ _ hx hy ↦
    (mem_unique.1 hy).2 _ (hab _ _ (mem_unique.1 hx).1)

/-- Predication of the anaphoric definite is Strawson upward and Strawson downward entailing in
the restrictor, its referent being the antecedent whatever the restrictor. -/
theorem isStrawsonUE_and_isStrawsonDE_anaphoric_toTrivalent (scope : E → W → Prop) (d : ι)
    (g : ι → E) :
    IsStrawsonUE (fun R : (ι → E) → W → Set E ↦ (anaphoric R d).toTrivalent scope g) ∧
      IsStrawsonDE fun R : (ι → E) → W → Set E ↦ (anaphoric R d).toTrivalent scope g :=
  isStrawsonUE_and_isStrawsonDE_toTrivalent fun _ _ _ _ _ _ hx hy ↦
    (mem_anaphoric.1 hx).2.trans (mem_anaphoric.1 hy).2.symm

end Strawson

/-! ### The quantifier of a definite -/

/-- The quantifier of a definite holds of the sets its referent belongs to, and of none where it
has no referent: the individual of the referent. -/
def quantifier (nd : Definite Ctx W E) (c : Ctx) (s : W) : Quantifier E :=
  fun V ↦ ∃ x ∈ nd c s, x ∈ V

theorem quantifier_injective :
    Function.Injective (quantifier : Definite Ctx W E → Ctx → W → Quantifier E) :=
  fun nd nd' h ↦ funext fun c ↦ funext fun s ↦ Part.ext fun x ↦ by
    have := congrFun (congrFun (congrFun h c) s) {x}
    simpa [quantifier] using this

end Definite
