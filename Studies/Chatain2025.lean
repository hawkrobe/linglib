module

public import Mathlib.Logic.Equiv.Basic
public import Linglib.Data.Examples.Chatain2025
public import Linglib.Logic.Trivalent.UniversalInference
public import Linglib.Semantics.Dynamic.FileChange
public import Linglib.Semantics.Presupposition.QuantifiedLocalContext
public import Linglib.Semantics.Reference.ChoiceFunction

/-!
# Chatain (2025): Reducing pronoun accessibility to presupposition satisfaction

A discourse pronoun denotes the pick of a choice function from a witness set and is undefined
where the set is empty, and an indexed indefinite asserts that its witness set is nonempty, so a
pronoun is accessible where an existence presupposition is satisfied. Under Middle Kleene *and*
and *or*, Strong Kleene *but* and universally projecting determiners, the presupposition is
filtered after the antecedent, in a bathroom disjunction and in a donkey sentence, and projects
when the pronoun comes first or follows a disjunct that asserts its antecedent.

A sentence is judged true where it is true under every choice function and false where it is false
under every one. The judgment of a donkey sentence is the Strong Kleene universal, over its
restrictor, of the supervaluation of its scope over each witness set: true on the universal
reading, false where the existential reading fails, and undefined in between. Restricting the
witness set to the local context of its indefinite gives the subordination constraint: after
*every tourist bought a ticket*, a pronoun under a second quantifier is defined exactly where that
quantifier's restrictor lies within the tourists.

File change semantics instead lets a pronoun use a card that an indefinite has added to the file.
Negation adds no card, and conjunction, *and* or *but*, updates from left to right. So the pronoun
of a bathroom sentence finds no card in any local context of its disjunct, and a pronoun before
its antecedent in a *but* sentence makes the antecedent's card old. Both sentences are defined at
every point here.

## Implementation notes

A point of evaluation `S` is a world, or a world with an assignment once binders are present, and
a binder is the family `b : α → S` of points at which its variable takes each value. The
constraint on indexing fixes the witness set of an indefinite's index and the expressivity
constraint leaves its choice function free, so the definitions take a witness set and a choice
function rather than an index, and a judgment over the admissible parameters at an index is a
supervaluation over choice functions. The sentences judged here are defined under every choice
function, so their judgment is the supervaluation of their truth.

*But* is Strong Kleene conjunction, so either conjunct may filter the presupposition of the
other.

An example is acceptable where its sentence is defined at every point whatever the witness set,
that is, where the pronoun's presupposition is filtered. The paper gives no denotation for *if*,
and its generalization is silent on a pronoun without an antecedent, so the conditional examples
and the marble example are not derived.

## TODO

* The constraint on choice-function variation, which bars a choice function from varying with a
  binder that its witness set is constant in, and the expressivity constraint weakened to match
  are not formalized: `IsExpressive` and the judgment quantify over unrestricted families.

## References

* [chatain-2025]
* [heim-1982]
* [heim-1983]
* [schlenker-2009]
-/

@[expose] public section

namespace Chatain2025

open Trivalent Quantifier Presupposition Bilattice

variable {ι α S E : Type*}

/-! ### Pronouns and their antecedents -/

/-- The discourse pronoun on the witness set `G` and the choice function `f`: at each point of
evaluation the pick of `f` from `G`, undefined where `G` is empty. -/
def pro (G : S → Set E) (f : S → ChoiceFunction E) (s : S) : Part E :=
  ⟨(G s).Nonempty, fun _ ↦ f s (G s)⟩

/-- The clause that predicates `VP` of the pronoun, undefined where the pronoun is. -/
noncomputable def clause (G : S → Set E) (f : S → ChoiceFunction E) (VP : S → E → Prop) (s : S) :
    Trivalent :=
  ofPart ((pro G f s).map (VP s))

open Classical in
/-- The indefinite sentence with witness set `G`. The constraint on indexing gives an indefinite
an index whose witness set is the intersection of its restrictor and its scope, so the sentence
asserts that the witness set is nonempty. -/
noncomputable def antecedent (G : S → Set E) (s : S) : Trivalent :=
  ofProp (G s).Nonempty

variable {G : S → Set E} {f : S → ChoiceFunction E} {VP : S → E → Prop} {s : S}

@[simp]
theorem clause_eq_undefined_iff : clause G f VP s = .undefined ↔ ¬ (G s).Nonempty :=
  ofPart_eq_undefined_iff

@[simp]
theorem clause_eq_true_iff :
    clause G f VP s = .true ↔ (G s).Nonempty ∧ VP s (f s (G s)) := by
  simp only [clause, ofPart_eq_true_iff, Part.mem_map_iff, pro, Part.mem_mk_iff]
  exact ⟨fun ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, ha⟩⟩

@[simp]
theorem clause_eq_false_iff :
    clause G f VP s = .false ↔ (G s).Nonempty ∧ ¬ VP s (f s (G s)) := by
  simp only [clause, ofPart_eq_false_iff, Part.mem_map_iff, pro, Part.mem_mk_iff]
  exact ⟨fun ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, ha⟩⟩

@[simp]
theorem antecedent_eq_true_iff : antecedent G s = .true ↔ (G s).Nonempty := by
  simp [antecedent]

@[simp]
theorem antecedent_eq_false_iff : antecedent G s = .false ↔ ¬ (G s).Nonempty := by
  simp [antecedent]

@[simp]
theorem antecedent_ne_undefined : antecedent G s ≠ .undefined := by
  simp [antecedent]

/-! ### Filtering by the connectives

The pronoun's presupposition is filtered after its antecedent (*there is a phone-book and it is in
the cabinet*), in a bathroom disjunction and by a *but* in either order. It projects when the
pronoun comes first, where the antecedent is then redundant, and when the antecedent is a first
disjunct, which is then settled; after a negated antecedent the conjunction is defined only where
it is false. -/

theorem meetMiddle_antecedent_clause_ne_undefined :
    meetMiddle (antecedent G s) (clause G f VP s) ≠ .undefined := by
  simp

theorem meetMiddle_antecedent_clause_eq_true_iff :
    meetMiddle (antecedent G s) (clause G f VP s) = .true ↔
      (G s).Nonempty ∧ VP s (f s (G s)) := by
  simp

theorem meetMiddle_compl_antecedent_clause_eq_undefined_iff :
    meetMiddle (antecedent G s)ᶜ (clause G f VP s) = .undefined ↔ ¬ (G s).Nonempty := by
  simp

theorem meetMiddle_compl_antecedent_clause_ne_true :
    meetMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .true := by
  simp only [ne_eq, meetMiddle_eq_true_iff, compl_eq_true_iff, antecedent_eq_false_iff,
    clause_eq_true_iff]
  tauto

theorem joinMiddle_compl_antecedent_clause_ne_undefined :
    joinMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .undefined := by
  simp

theorem joinMiddle_compl_antecedent_clause_eq_true_iff :
    joinMiddle (antecedent G s)ᶜ (clause G f VP s) = .true ↔
      ¬ (G s).Nonempty ∨ VP s (f s (G s)) := by
  simp only [joinMiddle_eq_true_iff, compl_eq_true_iff, compl_eq_false_iff,
    antecedent_eq_false_iff, antecedent_eq_true_iff, clause_eq_true_iff]
  tauto

theorem joinMiddle_antecedent_clause_eq_undefined_iff :
    joinMiddle (antecedent G s) (clause G f VP s) = .undefined ↔ ¬ (G s).Nonempty := by
  simp

theorem antecedent_eq_true_of_joinMiddle_antecedent_clause_ne_undefined
    (h : joinMiddle (antecedent G s) (clause G f VP s) ≠ .undefined) :
    antecedent G s = .true := by
  simpa using h

theorem meetMiddle_clause_antecedent_eq_undefined_iff :
    meetMiddle (clause G f VP s) (antecedent G s) = .undefined ↔ ¬ (G s).Nonempty := by
  simp

theorem antecedent_eq_true_of_meetMiddle_clause_ne_undefined
    (h : meetMiddle (clause G f VP s) (antecedent G s) ≠ .undefined) :
    antecedent G s = .true := by
  simpa using h

theorem clause_inf_antecedent_ne_undefined : clause G f VP s ⊓ antecedent G s ≠ .undefined := by
  simp

/-! ### Pronouns under quantifiers

Determiners project universally: a quantified sentence is undefined unless its scope is defined
wherever its restrictor is true. This is the strongest rule of projection, so a presupposition it
lets through is let through by the weaker rules as well, deployment among them. After *every
tourist bought a ticket*, a pronoun under a second quantifier over the tourists presupposes what
the first sentence asserts. -/

variable {Q : Det α} {p : α → Trivalent} {b : α → S}

theorem universalProjection_clause_eq_undefined_iff :
    Det.universalProjection Q p (fun y ↦ clause G f VP (b y)) = .undefined ↔
      ¬ ∀ y, p y = .true → (G (b y)).Nonempty := by
  simp

/-- *Every tourist who bought a ticket has already used it*: the indefinite in the restrictor
filters the presupposition of the pronoun in the scope, whatever the determiner. -/
theorem universalProjection_antecedent_clause_ne_undefined :
    Det.universalProjection Q (fun y ↦ p y ⊓ antecedent G (b y)) (fun y ↦ clause G f VP (b y)) ≠
      .undefined := by
  classical
  simp

theorem universalProjection_every_antecedent_clause_eq_true_iff :
    Det.universalProjection Det.every (fun y ↦ p y ⊓ antecedent G (b y))
        (fun y ↦ clause G f VP (b y)) = .true ↔
      ∀ y, p y = .true → (G (b y)).Nonempty → VP (b y) (f (b y) (G (b y))) := by
  classical
  simp only [Det.universalProjection_eq_true_iff, inf_eq_true_iff, antecedent_eq_true_iff,
    ne_eq, clause_eq_undefined_iff, not_not, and_imp, Det.every, Set.subset_def, mem_posExt,
    clause_eq_true_iff]
  exact ⟨fun h y hy hG ↦ (h.2 y hy hG).2, fun h ↦ ⟨fun _ _ hG ↦ hG, fun y hy hG ↦ ⟨hG, h y hy hG⟩⟩⟩

theorem deployQuantifier_clause_ne_undefined {Q : Quantifier α}
    (hQ : Set.DependsOn Q {y | (G (b y)).Nonempty}) :
    deployQuantifier Q (fun y ↦ clause G f VP (b y)) ≠ .undefined := by
  classical
  rw [deployQuantifier_of_dependsOn hQ fun y hy ↦ by simpa using hy]
  exact ofProp_ne_undefined

theorem meetMiddle_every_antecedent_clause_ne_undefined :
    meetMiddle (Det.universalProjection Det.every p fun y ↦ antecedent G (b y))
      (Det.universalProjection Q p fun y ↦ clause G f VP (b y)) ≠ .undefined := by
  classical
  simp [Det.every, Set.subset_def]

/-! ### Existential and universal readings

Quantifying universally over the choice function gives the universal reading of a donkey
sentence, and quantifying existentially the existential one. The choice function varies with the
point of evaluation, so each value of a bound variable gets its own pick. -/

theorem forall_donkey_eq_true_iff [Nonempty E] :
    (∀ f : S → ChoiceFunction E, Det.universalProjection Det.every
        (fun y ↦ p y ⊓ antecedent G (b y)) (fun y ↦ clause G f VP (b y)) = .true) ↔
      ∀ y, p y = .true → ∀ x ∈ G (b y), VP (b y) x := by
  simp only [universalProjection_every_antecedent_clause_eq_true_iff]
  refine ⟨fun h y hy x hx ↦ ?_, fun h f y hy hG ↦ h y hy _ ((f (b y)).apply_mem hG)⟩
  obtain ⟨g, hg⟩ := ChoiceFunction.exists_apply_eq (A := G (b y)) hx
  exact hg ▸ h (fun _ ↦ g) y hy ⟨x, hx⟩

theorem exists_donkey_eq_true_iff [Nonempty E] :
    (∃ f : S → ChoiceFunction E, Det.universalProjection Det.every
        (fun y ↦ p y ⊓ antecedent G (b y)) (fun y ↦ clause G f VP (b y)) = .true) ↔
      ∀ y, p y = .true → (G (b y)).Nonempty → ∃ x ∈ G (b y), VP (b y) x := by
  simp only [universalProjection_every_antecedent_clause_eq_true_iff]
  refine ⟨fun ⟨f, h⟩ y hy hG ↦ ⟨_, (f (b y)).apply_mem hG, h y hy hG⟩, fun h ↦ ?_⟩
  obtain ⟨F, hF⟩ := Classical.skolem.1 fun s ↦
    show ∃ g : ChoiceFunction E, (∃ x ∈ G s, VP s x) → VP s (g (G s)) from
      (em (∃ x ∈ G s, VP s x)).elim
        (fun hs ↦ ((ChoiceFunction.exists_apply_iff_of_nonempty (hs.imp fun _ h ↦ h.1)
          (VP s)).2 hs).imp fun _ h _ ↦ h)
        fun hs ↦ ⟨.epsilon, fun h ↦ (hs h).elim⟩
  exact ⟨F, fun y hy hG ↦ hF (b y) (h y hy hG)⟩

/-! ### Indices -/

/-- The expressivity constraint: every witness set and choice function is named by an index. -/
def IsExpressive (G : ι → S → Set E) (f : ι → S → ChoiceFunction E) : Prop :=
  Function.Surjective fun i ↦ (G i, f i)

/-- The pairs of a witness set and a choice function index themselves expressively. -/
example : IsExpressive (ι := (S → Set E) × (S → ChoiceFunction E)) Prod.fst Prod.snd :=
  fun x ↦ ⟨x, rfl⟩

theorem image_isExpressive
    (h : ∃ (G : ι → S → Set E) (f : ι → S → ChoiceFunction E), IsExpressive G f) (i : ι)
    (W : S → Set E) :
    (fun Gf : (ι → S → Set E) × (ι → S → ChoiceFunction E) ↦ Gf.2 i) ''
      {Gf | IsExpressive Gf.1 Gf.2 ∧ Gf.1 i = W} = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun γ ↦ ?_
  obtain ⟨G, f, hGf⟩ := h
  obtain ⟨j, hj⟩ := hGf (W, γ)
  obtain ⟨hG, hf⟩ : G j = W ∧ f j = γ := Prod.mk.inj hj
  have hi : Equiv.swap i j i = j := Equiv.swap_apply_left i j
  exact ⟨(G ∘ Equiv.swap i j, f ∘ Equiv.swap i j),
    ⟨hGf.comp (Equiv.swap i j).surjective, by simp [hi, hG]⟩, by simp [hi, hf]⟩

/-! ### The judgment

A sentence is judged true where it is true under every admissible witness set and choice function,
and false where it is false under every one. At an index whose witness set the constraint on
indexing fixes, the admissible choice functions are all of them. A conjunction or a bathroom
disjunction is then judged with its pronoun's clause replaced by the supervaluation of the
predicate over the witness set: true where every witness satisfies it, false where none does, and
undefined where only some do. A donkey sentence is judged by the Strong Kleene universal of these
supervaluations over its restrictor, which is false as soon as one of them is. -/

theorem supervaluationOn_isExpressive
    (h : ∃ (G : ι → S → Set E) (f : ι → S → ChoiceFunction E), IsExpressive G f) (i : ι)
    (W : S → Set E) (φ : (S → ChoiceFunction E) → Prop) :
    supervaluationOn {Gf : (ι → S → Set E) × (ι → S → ChoiceFunction E) |
        IsExpressive Gf.1 Gf.2 ∧ Gf.1 i = W} (fun Gf ↦ φ (Gf.2 i)) =
      supervaluationOn Set.univ φ := by
  rw [← image_isExpressive h i W, supervaluationOn_image]
  rfl

theorem supervaluationOn_clause (hG : (G s).Nonempty) :
    supervaluationOn Set.univ (fun f ↦ clause G f VP s = .true) =
      supervaluationOn (G s) (VP s) := calc
  _ = supervaluationOn Set.univ (VP s ∘ fun F : S → ChoiceFunction E ↦ F s (G s)) :=
    supervaluationOn_congr fun f _ ↦ by simp [hG]
  _ = _ := by
    rw [← supervaluationOn_image, Set.image_univ, ChoiceFunction.range_pi_apply_of_nonempty s hG]

theorem supervaluationOn_meetMiddle [Nonempty E] :
    supervaluationOn Set.univ
        (fun f ↦ meetMiddle (antecedent G s) (clause G f VP s) = .true) =
      meetMiddle (antecedent G s) (supervaluationOn (G s) (VP s)) := by
  by_cases hG : (G s).Nonempty
  · simp only [antecedent_eq_true_iff.2 hG, meetMiddle_true_left, supervaluationOn_clause hG]
  · simp only [antecedent_eq_false_iff.2 hG, meetMiddle_false_left, supervaluationOn_eq_false_iff]
    simp

theorem supervaluationOn_joinMiddle :
    supervaluationOn Set.univ
        (fun f ↦ joinMiddle (antecedent G s)ᶜ (clause G f VP s) = .true) =
      joinMiddle (antecedent G s)ᶜ (supervaluationOn (G s) (VP s)) := by
  by_cases hG : (G s).Nonempty
  · simp only [compl_eq_false_iff.2 (antecedent_eq_true_iff.2 hG), joinMiddle_false_left,
      supervaluationOn_clause hG]
  · simp only [compl_eq_true_iff.2 (antecedent_eq_false_iff.2 hG), joinMiddle_true_left,
      supervaluationOn_eq_true_iff]
    simp

/-- *Every tourist who bought a ticket has already used it*, judged: the Strong Kleene universal,
over the tourists, of the supervaluation of *used* over each tourist's tickets. -/
theorem supervaluationOn_donkey [Nonempty E] :
    supervaluationOn Set.univ (fun f ↦ Det.universalProjection Det.every
        (fun y ↦ p y ⊓ antecedent G (b y)) (fun y ↦ clause G f VP (b y)) = .true) =
      forallStrong fun y : {y // p y = .true} ↦ supervaluationOn (G (b y)) (VP (b y)) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [supervaluationOn_eq_true_iff, forallStrong_eq_true_iff]
    simp only [Set.mem_univ, forall_const, forall_donkey_eq_true_iff,
      supervaluationOn_eq_true_iff, Subtype.forall]
  · rw [supervaluationOn_eq_false_iff, forallStrong_eq_false_iff]
    have := (exists_donkey_eq_true_iff (p := p) (G := G) (b := b) (VP := VP)).not
    simp only [not_exists] at this
    simp only [Set.univ_nonempty, Set.mem_univ, forall_const, true_and, this,
      supervaluationOn_eq_false_iff, Subtype.exists, not_forall, not_exists, not_and, exists_prop]

theorem supervaluationOn_donkey_eq_undefined_iff [Nonempty E] :
    supervaluationOn Set.univ (fun f ↦ Det.universalProjection Det.every
        (fun y ↦ p y ⊓ antecedent G (b y)) (fun y ↦ clause G f VP (b y)) = .true) = .undefined ↔
      (∀ y, p y = .true → (G (b y)).Nonempty → ∃ x ∈ G (b y), VP (b y) x) ∧
        ¬ ∀ y, p y = .true → ∀ x ∈ G (b y), VP (b y) x := by
  rw [supervaluationOn_eq_undefined_iff, ← exists_donkey_eq_true_iff, ← forall_donkey_eq_true_iff]
  simp

/-! ### The subordination constraint

With the witness set restricted to the local context of its indefinite, a pronoun under a second
quantifier presupposes that the second restrictor lies within the first (*every tourist bought a
ticket. # Most locals have already used it*). -/

/-- The witness set of an indefinite in the local context `R`: empty at the points outside
it. -/
def restrict (R : Set S) (G : S → Set E) (s : S) : Set E :=
  {x | s ∈ R ∧ x ∈ G s}

@[simp]
theorem restrict_nonempty_iff {R : Set S} : (restrict R G s).Nonempty ↔ s ∈ R ∧ (G s).Nonempty := by
  simp [restrict, Set.Nonempty]

theorem universalProjection_clause_restrict_eq_undefined_iff {R : Set S} :
    Det.universalProjection Q p (fun y ↦ clause (restrict R G) f VP (b y)) = .undefined ↔
      ¬ ∀ y, p y = .true → b y ∈ R ∧ (G (b y)).Nonempty := by
  simp

section Subordination

variable {W : Type*} [Finite E] {A : W → Set E} {C : Set W} {R : Set (W × E)}
  {G : W × E → Set E} {f : W × E → ChoiceFunction E} {VP : W × E → E → Prop} {Q : Det E}
  {p : E → Trivalent} {w : W}

/-- *Every tourist bought a ticket. # Most locals have already used it*: with the witness set
restricted to the local context that *every* gives its scope, a pronoun under a second quantifier
is defined at a world of the context exactly where every member of the second restrictor is in
the first and has a nonempty witness set. -/
theorem subordination_constraint (hR : IsLocalContext C {scopeTruth NumberTree.all A} R)
    (hw : w ∈ C) :
    Det.universalProjection Q p (fun y ↦ clause (restrict R G) f VP (w, y)) ≠ .undefined ↔
      ∀ y, p y = .true → y ∈ A w ∧ (G (w, y)).Nonempty := by
  rw [ne_eq, universalProjection_clause_restrict_eq_undefined_iff, not_not,
    hR.unique (isLocalContext_scopeTruth _ A C)]
  refine forall₂_congr fun y _ ↦ ?_
  simp only [Set.mem_ofPred_eq, NumberTree.not_constantOnRow_all_iff, hw, true_and]
  exact ⟨fun ⟨⟨hy, _⟩, hG⟩ ↦ ⟨hy, hG⟩, fun ⟨hy, hG⟩ ↦ ⟨⟨hy, Set.ncard_ne_zero_of_mem hy⟩, hG⟩⟩

open Classical in
theorem meetMiddle_restrict_ne_undefined_iff
    (hR : IsLocalContext C {scopeTruth NumberTree.all A} R) (hw : w ∈ C) :
    meetMiddle (ofProp (w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty}))
        (Det.universalProjection Q p fun y ↦ clause (restrict R G) f VP (w, y)) ≠ .undefined ↔
      (w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty} → ∀ y, p y = .true → y ∈ A w) := by
  have hT : w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty} ↔
      ∀ y ∈ A w, (G (w, y)).Nonempty := by
    simp [scopeTruth, NumberTree.toDet_all_iff, Set.subset_def]
  have hc := subordination_constraint (G := G) (Q := Q) (p := p) (f := f) (VP := VP) hR hw
  rw [ne_eq] at hc
  rw [ne_eq, meetMiddle_eq_undefined_iff, ofProp_eq_true_iff]
  simp only [ofProp_ne_undefined, false_or, not_and, hc]
  exact ⟨fun h hw' y hy ↦ (h hw' y hy).1, fun h hw' y hy ↦ ⟨h hw' y hy, hT.1 hw' y (h hw' y hy)⟩⟩

open Classical Examples in
theorem row_subordinate (hR : IsLocalContext C {scopeTruth NumberTree.all A} R) (hw : w ∈ C)
    (hp : ∀ y, p y = .true → y ∈ A w) :
    meetMiddle (ofProp (w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty}))
        (Det.universalProjection Q p fun y ↦ clause (restrict R G) f VP (w, y)) ≠ .undefined ↔
      ex_113b.judgment = .acceptable :=
  iff_of_true ((meetMiddle_restrict_ne_undefined_iff hR hw).2 fun _ ↦ hp) rfl

open Classical Examples in
theorem row_notSubordinate (hR : IsLocalContext C {scopeTruth NumberTree.all A} R) (hw : w ∈ C)
    (h : w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty}) {y : E} (hy : p y = .true)
    (hyA : y ∉ A w) :
    meetMiddle (ofProp (w ∈ scopeTruth NumberTree.all A {x | (G x).Nonempty}))
        (Det.universalProjection Q p fun y ↦ clause (restrict R G) f VP (w, y)) ≠ .undefined ↔
      ex_113c.judgment = .acceptable :=
  iff_of_false (fun hd ↦ hyA ((meetMiddle_restrict_ne_undefined_iff hR hw).1 hd h y hy))
    (by decide)

end Subordination

/-! ### The examples

An example is acceptable where its sentence is defined at every point, whatever the witness set,
the choice function and the predicate; an unacceptable one is undefined where the witness set is
empty. -/

section Examples

open Examples

theorem rows_conjunction : ∀ d ∈ [ex_3a, ex_3b],
    ((∀ (G : S → Set E) f VP s, meetMiddle (antecedent G s) (clause G f VP s) ≠ .undefined) ↔
      d.judgment = .acceptable) :=
  fun d hd ↦ iff_of_true (fun _ _ _ _ ↦ meetMiddle_antecedent_clause_ne_undefined)
    (by revert d; decide)

theorem row_bathroom :
    (∀ (G : S → Set E) f VP s, joinMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .undefined) ↔
      ex_3c.judgment = .acceptable :=
  iff_of_true (fun _ _ _ _ ↦ joinMiddle_compl_antecedent_clause_ne_undefined) rfl

theorem row_but :
    (∀ (G : S → Set E) f VP s, clause G f VP s ⊓ antecedent G s ≠ .undefined) ↔
      ex_55d.judgment = .acceptable :=
  iff_of_true (fun _ _ _ _ ↦ clause_inf_antecedent_ne_undefined) rfl

theorem row_modalSubordination :
    (∀ (R : S → Trivalent) (G : S → Set E) f VP, Det.universalProjection Det.every
        (fun s ↦ R s ⊓ antecedent G s) (fun s ↦ clause G f VP s) ≠ .undefined) ↔
      ex_55c.judgment = .acceptable :=
  iff_of_true (fun _ _ _ _ ↦ universalProjection_antecedent_clause_ne_undefined (b := id)) rfl

theorem row_donkey :
    (∀ (Q : Det α) (p : α → Trivalent) (b : α → S) (G : S → Set E) f VP,
      Det.universalProjection Q (fun y ↦ p y ⊓ antecedent G (b y))
        (fun y ↦ clause G f VP (b y)) ≠ .undefined) ↔
      ex_79b.judgment = .acceptable :=
  iff_of_true (fun _ _ _ _ _ _ ↦ universalProjection_antecedent_clause_ne_undefined) rfl

theorem row_quantificationalSubordination :
    (∀ (Q : Det α) (p : α → Trivalent) (b : α → S) (G : S → Set E) f VP,
      meetMiddle (Det.universalProjection Det.every p fun y ↦ antecedent G (b y))
        (Det.universalProjection Q p fun y ↦ clause G f VP (b y)) ≠ .undefined) ↔
      ex_79a.judgment = .acceptable :=
  iff_of_true (fun _ _ _ _ _ _ ↦ meetMiddle_every_antecedent_clause_ne_undefined) rfl

variable [Nonempty S] [Nonempty E]

theorem row_negatedAntecedent :
    (∀ (G : S → Set E) f VP s, meetMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .undefined) ↔
      ex_2a.judgment = .acceptable :=
  iff_of_false (fun h ↦ h (fun _ ↦ ∅) (fun _ ↦ .epsilon) (fun _ _ ↦ True) (Classical.arbitrary S)
    (by simp)) (by decide)

theorem row_cataphora :
    (∀ (G : S → Set E) f VP s, meetMiddle (clause G f VP s) (antecedent G s) ≠ .undefined) ↔
      ex_3e.judgment = .acceptable :=
  iff_of_false (fun h ↦ h (fun _ ↦ ∅) (fun _ ↦ .epsilon) (fun _ _ ↦ True) (Classical.arbitrary S)
    (by simp)) (by decide)

theorem row_disjunction :
    (∀ (G : S → Set E) f VP s, joinMiddle (antecedent G s) (clause G f VP s) ≠ .undefined) ↔
      ex_3f.judgment = .acceptable :=
  iff_of_false (fun h ↦ h (fun _ ↦ ∅) (fun _ ↦ .epsilon) (fun _ _ ↦ True) (Classical.arbitrary S)
    (by simp)) (by decide)

end Examples

/-! ### File change semantics

A pronoun is a definite, felicitous on the files that have its card and entail its content, and
the clause it is the subject of updates after it. An indefinite is felicitous on the files that
lack its card, and its content adds the card. A disjunction updates its second disjunct on its
input, on the output of its first disjunct or on the output of the first disjunct's negation,
according to the dynamic disjunction chosen. *And* and *but* are one conjunction, updating from
left to right, so a pronoun before its antecedent is not felicitous with either. -/

section FileChange

open DynamicSemantics

variable {W V M : Type*} {x : V} {φ ψ χ : FCP W V M}

/-- *Either there isn't a phone-book or it is in the cabinet* is defined at every point, while in
file change semantics, wherever the first disjunct is felicitous, the second is felicitous neither
on the input file, nor after the first disjunct, nor after its negation. -/
theorem bathroom_fileChange :
    (∀ (G : S → Set E) f VP s, joinMiddle (antecedent G s)ᶜ (clause G f VP s) ≠ .undefined) ∧
      ∀ F : File W V M, (PartialUpdate.neg (FCP.indefinite x φ)).Admits F →
        ¬ ((FCP.definite x ψ).seq χ).Admits F ∧
        (∀ F' ∈ PartialUpdate.neg (FCP.indefinite x φ) F, ¬ ((FCP.definite x ψ).seq χ).Admits F') ∧
        ∀ F' ∈ PartialUpdate.neg (PartialUpdate.neg (FCP.indefinite x φ)) F,
          ¬ ((FCP.definite x ψ).seq χ).Admits F' := by
  refine ⟨fun _ _ _ _ ↦ joinMiddle_compl_antecedent_clause_ne_undefined, fun F h ↦ ?_⟩
  have hx : x ∉ F.dom := (FCP.admits_indefinite.1 h).1
  exact ⟨fun ⟨hd, _⟩ ↦ hx (FCP.admits_definite.1 hd).1,
    fun _ h' ⟨hd, _⟩ ↦ FCP.not_admits_definite_of_mem_neg hx h' hd,
    fun _ h' ⟨hd, _⟩ ↦ FCP.not_admits_definite_of_mem_neg hx h' hd⟩

/-- *It's not available at the library now but there is a phone-book* is defined at every point,
while in file change semantics, whose one conjunction is both *and* and *but*, it is felicitous on
no file. -/
theorem but_fileChange :
    (∀ (G : S → Set E) f VP s, clause G f VP s ⊓ antecedent G s ≠ .undefined) ∧
      ∀ F : File W V M, ¬ ((PartialUpdate.neg ((FCP.definite x ψ).seq χ)).seq
        (FCP.indefinite x φ)).Admits F :=
  ⟨fun _ _ _ _ ↦ clause_inf_antecedent_ne_undefined, fun F ⟨hd, hi⟩ ↦
    (FCP.isEliminative_neg _).not_admits_indefinite
      (FCP.admits_definite.1 ((PartialUpdate.admits_seq (FCP.definite x ψ) χ F).1 hd).1).1
      (Part.get_mem hd) hi⟩

theorem cataphora_fileChange (hψ : ψ.IsEliminative) (hχ : χ.IsEliminative) (F : File W V M) :
    ¬ (((FCP.definite x ψ).seq χ).seq (FCP.indefinite x φ)).Admits F := fun ⟨hd, hi⟩ ↦
  ((hψ.definite x).seq hχ).not_admits_indefinite
    (FCP.admits_definite.1 ((PartialUpdate.admits_seq (FCP.definite x ψ) χ F).1 hd).1).1
    (Part.get_mem hd) hi

theorem conjunction_fileChange {F : File W V M} {N : W → M → Prop} {B : File W V M}
    (hx : x ∉ F.dom) :
    ((FCP.indefinite x (FCP.ofFile (File.atomAt x N))).seq
      ((FCP.definite x (FCP.ofFile ⊤)).seq (FCP.ofFile B))).Admits F := by
  have h₁ : (FCP.indefinite x (FCP.ofFile (File.atomAt x N))).Admits F :=
    FCP.admits_indefinite.2 ⟨hx, FCP.admits_ofFile _ _⟩
  obtain ⟨-, hF'⟩ := FCP.mem_indefinite.1 (Part.get_mem h₁)
  refine ⟨h₁, FCP.admits_definite.2 ⟨?_, File.entails_ofFile.2 fun _ _ ↦ trivial⟩,
    FCP.admits_ofFile _ _⟩
  rw [FCP.mem_ofFile.1 hF']
  simp

end FileChange

end Chatain2025
