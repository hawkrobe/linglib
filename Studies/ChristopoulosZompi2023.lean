module

public import Linglib.Languages.Latvian.Pronouns
public import Linglib.Morphology.Exponence.SubsetRule
public import Mathlib.Data.Finset.Grade

/-!
# Christopoulos and Zompì (2023): Weak Case Containment

A decomposition assigns the nominative, the accusative and the dative each a set of privative case
features, and rules of exponence compete under the Subset Principle. Strong Case Containment is the
chain $\varnothing \subset \{k_1\} \subset \{k_1, k_2\}$, No Case Containment makes the three sets
pairwise incomparable, and Weak Case Containment keeps the accusative inside the dative and gives
the nominative a feature of its own. A decomposition excludes ABA when no rule set without gaps or
homophonous rules realizes the nominative and the dative alike and the accusative otherwise.

A context pairs the case features with the features of the other categories, in the product order,
so that a prediction relating two contexts is the exclusion of ABA for a triple of cells in two
rows of a paradigm. The stems of the Latvian emphatic pronoun *pats*, one in the nominative
singular and another in every other cell, are the worked case.

## Implementation notes

* The paper treats only the three cases, so a decomposition has three fields and says nothing of
  the others.
* Rule sets are antihomophonous where the paper sets accidental homophony aside. A homophonous pair
  of rules is its disjunctive rule, which it excludes as a matter of method.
* The features of the other categories are any meet-semilattice. The paper assumes that the
  singular is not contained in the other numbers; here that is derived from the Latvian stems.

## TODO

* The exhaustive lists of derivations under each decomposition, and the multiplicity of
  derivations of each pattern.
* The surface containment hypothesis and its predictions.
* The markedness features of [mcfadden-2018], which the paper rejects on Latvian and Tocharian.

## References

* [christopoulos-zompi-2023]
* [halle-1997]
* [kalnaca-lokmane-2021]
* [mcfadden-2018]
-/

@[expose] public section

namespace ChristopoulosZompi2023

open Morphology
open SubsetRule (card)

/-- The privative case features. -/
inductive K | k0 | k1 | k2 | k3
  deriving DecidableEq, Repr

/-- A decomposition gives the case features of the nominative, the accusative and the dative. -/
structure Decomposition where
  /-- The features of the nominative. -/
  nom : Finset K
  /-- The features of the accusative. -/
  acc : Finset K
  /-- The features of the dative. -/
  dat : Finset K

/-- Strong Case Containment: each case contains the features of the one before. -/
def scc : Decomposition := ⟨∅, {.k1}, {.k1, .k2}⟩

/-- No Case Containment: `k0` is the nominative's own feature, and `k3` is shared by the nominative
and the accusative. -/
def ncc : Decomposition := ⟨{.k0, .k3}, {.k1, .k3}, {.k1, .k2}⟩

/-- Weak Case Containment: the dative contains the accusative, and the nominative has its own
feature. -/
def wcc : Decomposition := ⟨{.k0}, {.k1}, {.k1, .k2}⟩

variable {E : Type*}

/-! ### ABA -/

/-- A decomposition excludes ABA when every rule set without gaps or homophonous rules that
realizes the nominative and the dative alike realizes the accusative as it does them, under the
count of features. -/
def Decomposition.ExcludesABA (D : Decomposition) (E : Type*) : Prop :=
  ∀ v : RuleSet (SubsetRule (Finset K) E), v.Antihomophonous →
    (∀ c, (v.realize card c).isSome) → v.realize card D.nom = v.realize card D.dat →
      v.realize card D.nom = v.realize card D.acc

/-- A decomposition excludes ABA exactly when the accusative has every feature that the nominative
and the dative share and is contained in one of them. -/
theorem excludesABA_iff [Nontrivial E] {D : Decomposition} :
    D.ExcludesABA E ↔ D.nom ∩ D.dat ⊆ D.acc ∧ (D.acc ⊆ D.nom ∨ D.acc ⊆ D.dat) :=
  SubsetRule.forall_realize_eq_iff grade_strictMono

theorem scc_excludesABA [Nontrivial E] : scc.ExcludesABA E := excludesABA_iff.2 (by decide)

theorem wcc_excludesABA [Nontrivial E] : wcc.ExcludesABA E := excludesABA_iff.2 (by decide)

theorem not_ncc_excludesABA [Nontrivial E] : ¬ ncc.ExcludesABA E :=
  fun h ↦ absurd (excludesABA_iff.1 h) (by decide)

-- Table 11, row 2: an elsewhere rule beside a rule for the features of the accusative
theorem ncc_aba :
    [ncc.nom, ncc.acc, ncc.dat].map
        (RuleSet.realize [(⟨∅, 0⟩ : SubsetRule (Finset K) (Fin 2)), ⟨{.k1, .k3}, 1⟩] card) =
      [some 0, some 1, some 0] := by
  decide

/-! ### Predictions across contexts -/

section Contexts

variable {Q α : Type*} [SemilatticeInf Q] [DecidableLE (Finset K × Q)] [LinearOrder α]
  {v : RuleSet (SubsetRule (Finset K × Q) E)} {f : SubsetRule (Finset K × Q) E → α}
  {o o' : Q} {φ : E}

/-- Under Strong Case Containment, an exponent of the accusative that the nominative of the same
context lacks is in no nominative. -/
theorem scc_nom_ne (hv : v.Antihomophonous) (hacc : v.realize f (scc.acc, o) = some φ)
    (hnom : v.realize f (scc.nom, o) ≠ some φ) : v.realize f (scc.nom, o') ≠ some φ :=
  SubsetRule.realize_ne_of_inf_le_of_le (x := (scc.nom, o')) (y := (scc.nom, o))
    (z := (scc.acc, o)) hv ⟨inf_le_left, inf_le_right⟩ ⟨Finset.empty_subset _, le_rfl⟩ hacc hnom

/-- Under Weak Case Containment, an exponent of the dative that the accusative of the same context
lacks is in no nominative and no accusative. -/
theorem wcc_nom_ne_and_acc_ne (hv : v.Antihomophonous)
    (hdat : v.realize f (wcc.dat, o) = some φ) (hacc : v.realize f (wcc.acc, o) ≠ some φ) :
    v.realize f (wcc.nom, o') ≠ some φ ∧ v.realize f (wcc.acc, o') ≠ some φ :=
  have hsub : wcc.acc ⊆ wcc.dat := by decide
  ⟨SubsetRule.realize_ne_of_inf_le_of_le (x := (wcc.nom, o')) (y := (wcc.acc, o))
      (z := (wcc.dat, o)) hv ⟨(by decide : wcc.nom ∩ wcc.dat ⊆ wcc.acc), inf_le_right⟩
      ⟨hsub, le_rfl⟩ hdat hacc,
    SubsetRule.realize_ne_of_inf_le_of_le (x := (wcc.acc, o')) (y := (wcc.acc, o))
      (z := (wcc.dat, o)) hv ⟨inf_le_left, inf_le_right⟩ ⟨hsub, le_rfl⟩ hdat hacc⟩

end Contexts

/-! ### The stems of Latvian *pats* -/

/-- The stem of *pats* in a case, number and gender. -/
def stem (c : Latvian.Case) (n : Number) (g : UD.Gender) : Option Morph :=
  (Latvian.Pronouns.pats c n g).bind List.head?

/-- The case features of a Latvian case, for the three cases a decomposition covers. -/
def Decomposition.bundle? (D : Decomposition) : Latvian.Case → Option (Finset K)
  | .nom => some D.nom
  | .acc => some D.acc
  | .dat => some D.dat
  | _ => none

section Latvian

variable {Q α : Type*} [SemilatticeInf Q] [DecidableLE (Finset K × Q)] [LinearOrder α]
  {D : Decomposition} {num : Number → Q} {v : RuleSet (SubsetRule (Finset K × Q) Morph)}

/-- A rule set derives the stems of *pats* under a decomposition of case and of number when it
realizes the stem in every cell of the three cases where the pronoun has a form. -/
def Derives (D : Decomposition) (num : Number → Q) (v : RuleSet (SubsetRule (Finset K × Q) Morph))
    (f : SubsetRule (Finset K × Q) Morph → α) : Prop :=
  ∀ c b, D.bundle? c = some b → ∀ n g, (stem c n g).isSome → v.realize f (b, num n) = stem c n g

theorem Derives.not_subset {f : SubsetRule (Finset K × Q) Morph → α} (hv : v.Antihomophonous)
    (h : Derives D num v f) :
    ¬ D.nom ⊆ D.acc ∧ ¬ D.nom ⊆ D.dat ∧ ¬ num .singular ≤ num .plural := by
  have hns := h .nom _ rfl .singular .Masc rfl
  have hnp := h .nom _ rfl .plural .Masc rfl
  have has := h .acc _ rfl .singular .Masc rfl
  have hds := h .dat _ rfl .singular .Masc rfl
  have hne : v.realize f (D.nom, num .singular) ≠ some (.root "paš") := by rw [hns]; decide
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · exact SubsetRule.realize_ne_of_inf_le_of_le (x := (D.nom, num .plural))
      (y := (D.nom, num .singular)) (z := (D.acc, num .singular)) hv
      ⟨inf_le_left, inf_le_right⟩ ⟨hs, le_rfl⟩ has hne hnp
  · exact SubsetRule.realize_ne_of_inf_le_of_le (x := (D.nom, num .plural))
      (y := (D.nom, num .singular)) (z := (D.dat, num .singular)) hv
      ⟨inf_le_left, inf_le_right⟩ ⟨hs, le_rfl⟩ hds hne hnp
  · exact SubsetRule.realize_ne_of_inf_le_of_le (x := (D.acc, num .singular))
      (y := (D.nom, num .singular)) (z := (D.nom, num .plural)) hv
      ⟨inf_le_right, inf_le_left⟩ ⟨le_rfl, hs⟩ hnp hne has

/-- Strong Case Containment derives the stems of *pats* under no decomposition of number. -/
theorem not_derives_scc {f : SubsetRule (Finset K × Q) Morph → α} (hv : v.Antihomophonous) :
    ¬ Derives scc num v f :=
  fun h ↦ (h.not_subset hv).1 (Finset.empty_subset _)

variable [OrderBot Q] [GradeOrder ℕ Q]

/-- (7): the stem *pat-* in the contexts with the features of the nominative and the singular, and
*paš-* elsewhere. -/
def rules (D : Decomposition) (num : Number → Q) : RuleSet (SubsetRule (Finset K × Q) Morph) :=
  [⟨(D.nom, num .singular), .root "pat"⟩, ⟨⊥, .root "paš"⟩]

omit [DecidableLE (Finset K × Q)] [GradeOrder ℕ Q] in
theorem antihomophonous_rules : (rules D num).Antihomophonous := by
  simp [rules, RuleSet.Antihomophonous, Set.InjOn, Morph.root]

theorem derives_rules (h₁ : ¬ D.nom ⊆ D.acc) (h₂ : ¬ D.nom ⊆ D.dat)
    (h₃ : ¬ num .singular ≤ num .plural) : Derives D num (rules D num) card := by
  have hb : (⊥ : Finset K × Q) < (D.nom, num .singular) :=
    bot_lt_iff_ne_bot.2 fun h0 ↦ h₁ <| by
      rw [show D.nom = ∅ from congrArg Prod.fst h0]
      exact Finset.empty_subset _
  intro c b hc n g hs
  rw [rules, SubsetRule.realize_pair_bot grade_strictMono hb]
  cases c <;> simp only [Decomposition.bundle?, Option.some.injEq, reduceCtorEq] at hc <;>
    subst hc <;> cases n <;> cases g <;> first
      | exact absurd hs (by decide)
      | simp [stem, Latvian.Pronouns.pats, Prod.le_def, h₁, h₂, h₃]

/-- The stems of *pats* are derived under the count of features exactly when the nominative is
contained in neither the accusative nor the dative and the singular is not contained in the
plural. -/
theorem exists_derives_iff :
    (∃ v : RuleSet (SubsetRule (Finset K × Q) Morph), v.Antihomophonous ∧ Derives D num v card) ↔
      ¬ D.nom ⊆ D.acc ∧ ¬ D.nom ⊆ D.dat ∧ ¬ num .singular ≤ num .plural :=
  ⟨fun ⟨_, hv, h⟩ ↦ h.not_subset hv,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨_, antihomophonous_rules, derives_rules h₁ h₂ h₃⟩⟩

-- Weak and No Case Containment derive the stems once the singular has a feature of its own
theorem exists_derives_wcc_iff :
    (∃ v : RuleSet (SubsetRule (Finset K × Q) Morph), v.Antihomophonous ∧
        Derives wcc num v card) ↔ ¬ num .singular ≤ num .plural := by
  rw [exists_derives_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by decide, by decide, h⟩⟩

end Latvian

end ChristopoulosZompi2023
