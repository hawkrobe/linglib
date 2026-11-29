module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Presupposition.Formula
public import Linglib.Semantics.Presupposition.LocalContext.Dependence

/-!
# Syntactic environments

A *syntactic environment* `a _ b` is a formula with a gap, the position of a trigger. It is
represented by the steps from the gap to the root, innermost first: the argument of a negation, or
the first or the second argument of a binary connective whose other argument is given. Filling the
gap gives a formula, and the meaning of the environment is the function from the gap's truth set
to the formula's.

A *good final* of an environment keeps the material before the gap and replaces what follows it.
The connective after a first conjunct or disjunct follows the gap and may be replaced; *if*
precedes its antecedent and may not. The meanings of the good finals are the continuations of the
gap for a hearer who has processed the sentence up to it.

Karttunen's table assigns the gap a local context, computed from the root: the second argument of
a connective is evaluated in the context updated as the table prescribes, and any other gap in the
context itself. This local context is the least restriction of the gap that is transparent for
every good final. A presupposition of the gap is satisfied in a context iff the context entails
that it holds wherever the local context does. In the example, the presupposition that projects
from *my sister* is conditional: if I go to London, I have a sister.

Examples [beaver-2001]: E52

The filtering evaluation of a formula is defined at a world iff every trigger's presupposition
holds there whenever the world is in the trigger's local context, and the Weak Kleene evaluation
iff every trigger's presupposition holds there.

## Main definitions

* `SyntacticEnvironment`: a formula with a gap.
* `SyntacticEnvironment.fill K X`: the formula that fills the gap of `K` with `X`.
* `SyntacticEnvironment.truth I K`: the meaning of `K`, as a function of the gap's truth set.
* `SyntacticEnvironment.localContext I K C`: Karttunen's local context of the gap in `C`.
* `SyntacticEnvironment.SameInitialString K K'`: `K'` keeps the material of `K` before the gap.
* `SyntacticEnvironment.goodFinals I K`: the meanings of the good finals of `K`.
* `Formula.triggers F`: the triggers of `F` with their environments.

## Main results

* `SyntacticEnvironment.isLocalContext_localContext`: Karttunen's local context is the least
  restriction of the gap that is transparent for every good final.
* `SyntacticEnvironment.satisfied_goodFinals_iff`: the presupposition that projects from the gap is
  conditional on its local context.
* `Formula.middleKleene_ne_undefined_iff`: the filtering evaluation is defined where every
  trigger's presupposition holds in its local context.
* `Formula.weakKleene_ne_undefined_iff`: the Weak Kleene evaluation is defined where every
  trigger's presupposition holds.

## References

* [schlenker-2009]
* [karttunen-1974-presupposition]
* [peters-1979]
* [langendoen-savin-1971]
* [karttunen-1973]
* [geurts-1996]
* [beaver-2001]
-/

@[expose] public section

namespace Presupposition

open Propositional (Connective)

variable {Atom W : Type*}

/-! ### Environments -/

/-- One step from a gap to the root is the argument of a negation, or the first (`left`) or second
(`right`) argument of a binary connective whose other argument is given. -/
inductive SyntacticEnvironment.Step (Atom : Type*) where
  | not
  | left (c : Connective) (G : Formula Atom)
  | right (c : Connective) (F : Formula Atom)
  deriving DecidableEq

/-- A syntactic environment `a _ b` is a formula with a gap, given as the steps from the gap to
the root, innermost first. -/
abbrev SyntacticEnvironment (Atom : Type*) := List (SyntacticEnvironment.Step Atom)

namespace SyntacticEnvironment

namespace Step

/-- The formula that fills the gap of a step with a formula. -/
def fill : Step Atom → Formula Atom → Formula Atom
  | not, X => .not X
  | left c G, X => .bin c X G
  | right c F, X => .bin c F X

/-- The meaning of a step as a function of the gap's truth set. -/
def truth (I : Atom → Set W) : Step Atom → Set W → Set W
  | not, d => dᶜ
  | left c G, d => {w | c.eval (w ∈ d) (w ∈ G.truth I)}
  | right c F, d => {w | c.eval (w ∈ F.truth I) (w ∈ d)}

/-- In [karttunen-1974-presupposition]'s local context of the gap of a step in the context `C`,
the second argument of a binary connective is evaluated in `C` updated as
`Connective.localContext` prescribes, and any other gap in `C` itself. -/
def localContext (I : Atom → Set W) : Step Atom → Set W → Set W
  | right c F, C => c.localContext C (F.truth I)
  | _, C => C

theorem truth_fill (I : Atom → Set W) (s : Step Atom) (X : Formula Atom) :
    (s.fill X).truth I = s.truth I (X.truth I) := by
  cases s <;> rfl

theorem localContext_eq_inter (I : Atom → Set W) (s : Step Atom) (C : Set W) :
    s.localContext I C = C ∩ s.localContext I Set.univ := by
  cases s with
  | right c F => cases c <;> simp [localContext, Connective.localContext]
  | _ => simp [localContext]

end Step

/-- The formula that fills the gap of an environment with a formula. -/
def fill : SyntacticEnvironment Atom → Formula Atom → Formula Atom
  | [], X => X
  | s :: K, X => fill K (s.fill X)

/-- The meaning of an environment as a function of the gap's truth set. -/
def truth (I : Atom → Set W) : SyntacticEnvironment Atom → Set W → Set W
  | [], d => d
  | s :: K, d => truth I K (s.truth I d)

/-- [karttunen-1974-presupposition]'s local context of the gap of an environment, computed from
the root. -/
def localContext (I : Atom → Set W) (K : SyntacticEnvironment Atom) (C : Set W) : Set W :=
  K.foldr (fun s C ↦ s.localContext I C) C

@[simp] theorem fill_nil (X : Formula Atom) : fill [] X = X := rfl

@[simp] theorem fill_cons (s : Step Atom) (K : SyntacticEnvironment Atom) (X : Formula Atom) :
    fill (s :: K) X = fill K (s.fill X) := rfl

theorem fill_append (K K' : SyntacticEnvironment Atom) (X : Formula Atom) :
    fill (K ++ K') X = fill K' (fill K X) := by
  induction K generalizing X with
  | nil => rfl
  | cons s K ih => exact ih _

theorem truth_append (I : Atom → Set W) (K K' : SyntacticEnvironment Atom) (d : Set W) :
    truth I (K ++ K') d = truth I K' (truth I K d) := by
  induction K generalizing d with
  | nil => rfl
  | cons s K ih => exact ih _

theorem truth_fill (I : Atom → Set W) (K : SyntacticEnvironment Atom) (X : Formula Atom) :
    (K.fill X).truth I = K.truth I (X.truth I) := by
  induction K generalizing X with
  | nil => rfl
  | cons s K ih => rw [fill_cons, ih, Step.truth_fill]; rfl

@[simp] theorem localContext_nil (I : Atom → Set W) (C : Set W) :
    localContext I [] C = C := rfl

@[simp] theorem localContext_cons (I : Atom → Set W) (s : Step Atom)
    (K : SyntacticEnvironment Atom) (C : Set W) :
    localContext I (s :: K) C = s.localContext I (localContext I K C) := rfl

theorem localContext_append (I : Atom → Set W) (K K' : SyntacticEnvironment Atom) (C : Set W) :
    localContext I (K ++ K') C = localContext I K (localContext I K' C) :=
  List.foldr_append

theorem localContext_eq_inter (I : Atom → Set W) (K : SyntacticEnvironment Atom) (C : Set W) :
    localContext I K C = C ∩ localContext I K Set.univ := by
  induction K with
  | nil => simp
  | cons s K ih =>
    rw [localContext_cons, localContext_cons, Step.localContext_eq_inter, ih,
      Step.localContext_eq_inter I s (localContext I K Set.univ), Set.inter_assoc]

/-- Two steps have the same initial string when a good final may turn one into the other, which it
does by replacing the second argument of a first argument, and the connective unless it is *if*,
which precedes its antecedent. -/
inductive Step.SameInitialString : Step Atom → Step Atom → Prop
  | not : Step.SameInitialString .not .not
  | right (c : Connective) (F : Formula Atom) : Step.SameInitialString (.right c F) (.right c F)
  | left {c c' : Connective} (hc : c = .cond ↔ c' = .cond) (G G' : Formula Atom) :
      Step.SameInitialString (.left c G) (.left c' G')

@[refl] theorem Step.SameInitialString.refl : ∀ s : Step Atom, s.SameInitialString s
  | .not => .not
  | .right c F => .right c F
  | .left _ G => .left Iff.rfl G G

/-- `SameInitialString K K'` holds when `K'` keeps the material of `K` before the gap and replaces
what follows it, so that it is `K` with another good final. -/
def SameInitialString (K K' : SyntacticEnvironment Atom) : Prop :=
  List.Forall₂ Step.SameInitialString K K'

@[refl] theorem SameInitialString.refl (K : SyntacticEnvironment Atom) : SameInitialString K K :=
  List.forall₂_same.2 fun s _ ↦ .refl s

theorem sameInitialString_append_singleton {K L : SyntacticEnvironment Atom} {s : Step Atom} :
    SameInitialString (K ++ [s]) L ↔
      ∃ K' s', L = K' ++ [s'] ∧ SameInitialString K K' ∧ s.SameInitialString s' := by
  induction K generalizing L with
  | nil =>
    simp only [List.nil_append, SameInitialString, List.forall₂_cons_left_iff,
      List.forall₂_nil_left_iff]
    constructor
    · rintro ⟨s', _, hs, rfl, rfl⟩; exact ⟨[], s', rfl, rfl, hs⟩
    · rintro ⟨K', s', rfl, rfl, hs⟩; exact ⟨s', [], hs, rfl, rfl⟩
  | cons t K ih =>
    simp only [List.cons_append, SameInitialString, List.forall₂_cons_left_iff] at ih ⊢
    constructor
    · rintro ⟨t', L', ht, hL, rfl⟩
      obtain ⟨K', s', rfl, hK, hs⟩ := ih.1 hL
      exact ⟨t' :: K', s', rfl, ⟨t', K', ht, hK, rfl⟩, hs⟩
    · rintro ⟨K', s', rfl, ⟨t', K'', ht, hK, rfl⟩, hs⟩
      exact ⟨t', K'' ++ [s'], ht, ih.2 ⟨K'', s', rfl, hK, hs⟩, rfl⟩

/-- The **good finals** of an environment, as functions of the gap: the meanings of the
environments that keep the material before the gap and replace what follows it. -/
def goodFinals (I : Atom → Set W) (K : SyntacticEnvironment Atom) : Set (Set W → Set W) :=
  (·.truth I) '' {K' | K.SameInitialString K'}

end SyntacticEnvironment

namespace Formula

open SyntacticEnvironment

/-- The triggers of a formula, each with its environment and its presupposition and assertion, so
that `K.fill (trigger p p') = F` for every `(K, p, p')` listed. -/
def triggers : Formula Atom → List (SyntacticEnvironment Atom × Atom × Atom)
  | atom _ => []
  | trigger p p' => [([], p, p')]
  | not F => (triggers F).map fun o ↦ (o.1 ++ [.not], o.2)
  | bin c F G => (triggers F).map (fun o ↦ (o.1 ++ [.left c G], o.2)) ++
      (triggers G).map fun o ↦ (o.1 ++ [.right c F], o.2)

@[simp] theorem triggers_accommodate (F : Formula Atom) : F.accommodate.triggers = [] := by
  induction F using Formula.induction with
  | atom => rfl
  | trigger => rfl
  | not F ih => simp [accommodate, triggers, ih]
  | bin c F G ihF ihG => simp [accommodate, triggers, ihF, ihG]

theorem fill_of_mem_triggers {F : Formula Atom} {o : SyntacticEnvironment Atom × Atom × Atom}
    (h : o ∈ F.triggers) : o.1.fill (trigger o.2.1 o.2.2) = F := by
  induction F using Formula.induction generalizing o with
  | atom => simp [triggers] at h
  | trigger p p' => simp only [triggers, List.mem_singleton] at h; subst h; rfl
  | not F ih =>
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    rw [fill_append, ih ho']; rfl
  | bin c F G ihF ihG =>
    rcases List.mem_append.1 h with h | h <;> obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    · rw [fill_append, ihF ho']; rfl
    · rw [fill_append, ihG ho']; rfl

/-- A trigger is a sentence letter of a formula exactly when it is one of its triggers. -/
theorem inr_mem_atoms_iff {F : Formula Atom} {p p' : Atom} :
    Sum.inr (p, p') ∈ Propositional.Formula.atoms F ↔ ∃ K, (K, p, p') ∈ F.triggers := by
  induction F using Formula.induction with
  | atom q => simp [triggers]
  | trigger q q' => simp [triggers]
  | not F ih => simp [triggers, ih]
  | bin c F G ihF ihG => simp [triggers, ihF, ihG, exists_or]

end Formula

/-! ### Local contexts of the connectives -/

namespace SyntacticEnvironment

variable (I : Atom → Set W)

theorem isTruthFunctional_truth (K : SyntacticEnvironment Atom) :
    IsTruthFunctional (K.truth I) := by
  induction K with
  | nil => exact fun _ _ _ h ↦ h
  | cons s K ih =>
    intro w d d' h
    refine ih w _ _ ?_
    cases s <;> simp [Step.truth, h]

theorem dependsAt_truth_cons {s : Step Atom} {K : SyntacticEnvironment Atom} {w : W} :
    DependsAt (truth I (s :: K)) w ↔ DependsAt (s.truth I) w ∧ DependsAt (K.truth I) w := by
  have hK := isTruthFunctional_truth I K
  change ¬ (w ∈ K.truth I (s.truth I Set.univ) ↔ w ∈ K.truth I (s.truth I ∅)) ↔ _
  unfold DependsAt
  by_cases ha : w ∈ s.truth I Set.univ <;> by_cases hb : w ∈ s.truth I ∅
  · rw [hK.mem_iff_of_mem ha, hK.mem_iff_of_mem hb]; tauto
  · rw [hK.mem_iff_of_mem ha, hK.mem_iff_of_notMem hb]; tauto
  · rw [hK.mem_iff_of_notMem ha, hK.mem_iff_of_mem hb]; tauto
  · rw [hK.mem_iff_of_notMem ha, hK.mem_iff_of_notMem hb]; tauto

theorem dependsAt_right_iff (c : Connective) (F : Formula Atom) (w : W) :
    DependsAt ((Step.right c F).truth I) w ↔ w ∈ (Step.right c F).localContext I Set.univ := by
  cases c <;> simp [DependsAt, Step.truth, Step.localContext, Connective.eval,
    Connective.localContext]

theorem exists_dependsAt_left [Nonempty Atom] (c : Connective) (w : W) :
    ∃ G, DependsAt ((Step.left c G).truth I) w := by
  let a := Classical.arbitrary Atom
  let taut : Formula Atom := .bin .cond (.atom a) (.atom a)
  cases c
  · exact ⟨taut, by simp [taut, DependsAt, Step.truth, Connective.eval, Formula.truth]⟩
  · exact ⟨.not taut, by simp [taut, DependsAt, Step.truth, Connective.eval, Formula.truth]⟩
  · exact ⟨.not taut, by simp [taut, DependsAt, Step.truth, Connective.eval, Formula.truth]⟩

private theorem mem_localContext_of_dependsAt {K K' : SyntacticEnvironment Atom}
    (h : SameInitialString K K') {w : W} (hw : DependsAt (K'.truth I) w) :
    w ∈ K.localContext I Set.univ := by
  induction h with
  | nil => trivial
  | cons hs _ ih =>
    obtain ⟨hs', hK⟩ := (dependsAt_truth_cons I).1 hw
    rw [localContext_cons, Step.localContext_eq_inter]
    refine ⟨ih hK, ?_⟩
    cases hs with
    | not => trivial
    | right c F => exact (dependsAt_right_iff I c F w).1 hs'
    | left => trivial

theorem exists_dependsAt_iff [Nonempty Atom] (K : SyntacticEnvironment Atom) (w : W) :
    (∃ K', SameInitialString K K' ∧ DependsAt (K'.truth I) w) ↔
      w ∈ K.localContext I Set.univ := by
  refine ⟨fun ⟨_, hK', hw⟩ ↦ mem_localContext_of_dependsAt I hK' hw, fun hw ↦ ?_⟩
  induction K with
  | nil => exact ⟨[], .nil, by simp [DependsAt, truth]⟩
  | cons s K ih =>
    rw [localContext_cons, Step.localContext_eq_inter] at hw
    obtain ⟨K', hK', hdep⟩ := ih hw.1
    cases s with
    | not =>
      exact ⟨.not :: K', .cons .not hK',
        (dependsAt_truth_cons I).2 ⟨by simp [DependsAt, Step.truth], hdep⟩⟩
    | right c F =>
      exact ⟨.right c F :: K', .cons (.right c F) hK',
        (dependsAt_truth_cons I).2 ⟨(dependsAt_right_iff I c F w).2 hw.2, hdep⟩⟩
    | left c G =>
      obtain ⟨G', hG'⟩ := exists_dependsAt_left I c w
      exact ⟨.left c G' :: K', .cons (.left Iff.rfl G G') hK',
        (dependsAt_truth_cons I).2 ⟨hG', hdep⟩⟩

/-- [karttunen-1974-presupposition]'s local context of the gap is the least restriction of the
gap that is transparent for every good final of the initial string. -/
theorem isLocalContext_localContext [Nonempty Atom] (K : SyntacticEnvironment Atom) (C : Set W) :
    IsLocalContext C (K.goodFinals I) (K.localContext I C) := by
  convert isLocalContext_of_isTruthFunctional (C := C) (env := K.goodFinals I)
    (by rintro _ ⟨K', -, rfl⟩; exact isTruthFunctional_truth I K') using 1
  rw [localContext_eq_inter, goodFinals]
  congr 1
  ext w
  rw [← exists_dependsAt_iff]
  simp

/-- The presupposition that projects from the gap is conditional on its local context: `P` is
satisfied in `C` iff `C` entails that `P` holds wherever the gap's local context does. For the
second argument of a conjunction or a conditional this is the conditional presupposition of the
satisfaction theory, whose weakness is the proviso problem of [geurts-1996]. -/
theorem satisfied_goodFinals_iff [Nonempty Atom] (K : SyntacticEnvironment Atom)
    (C P : Set W) :
    Satisfied C (K.goodFinals I) P ↔ C ⊆ K.localContext I Set.univ ⇨ P := by
  rw [(isLocalContext_localContext I K C).satisfied_iff, localContext_eq_inter]
  exact le_himp_iff.symm

end SyntacticEnvironment

theorem Formula.middleKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.middleKleene I w ≠ .undefined ↔
      ∀ o ∈ F.triggers, w ∈ o.1.localContext I Set.univ → w ∈ I o.2.1 := by
  open SyntacticEnvironment in
  induction F using Formula.induction with
  | atom p => simp [middleKleene, eval_atom, triggers]
  | trigger p p' => simp [middleKleene, eval_trigger, triggers]
  | not F ih =>
    simp only [middleKleene, eval_not, Pi.compl_apply, ne_eq, Trivalent.compl_eq_undefined_iff, triggers,
        List.forall_mem_map, localContext_append, localContext_cons, localContext_nil,
        Step.localContext]
    exact ih
  | bin c F G ihF ihG =>
    simp only [triggers, List.forall_mem_append, List.forall_mem_map, localContext_append,
      localContext_cons, localContext_nil, Step.localContext]
    rw [← ihF]
    have hG : (∀ o ∈ G.triggers, w ∈ o.1.localContext I (c.localContext Set.univ (F.truth I)) →
        w ∈ I o.2.1) ↔
        (w ∈ c.localContext Set.univ (F.truth I) → G.middleKleene I w ≠ .undefined) := by
      rw [ihG]
      refine ⟨fun h hc o ho hl ↦ h o ho ?_, fun h o ho hl ↦ ?_⟩
      · rw [localContext_eq_inter]; exact ⟨hc, hl⟩
      · rw [localContext_eq_inter] at hl; exact h hl.1 o ho hl.2
    rw [hG, middleKleene_bin_ne_undefined I]

/-- Under the Weak Kleene connectives every presupposition projects: a formula is defined at a world
iff the presupposition of each of its triggers holds there. This is the projection rule of
[langendoen-savin-1971], on which the presuppositions of a subordinate clause stand as
presuppositions of the complex sentence, which [karttunen-1973] reports under the name of the
cumulative hypothesis. -/
theorem Formula.weakKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.weakKleene I w ≠ .undefined ↔ ∀ o ∈ F.triggers, w ∈ I o.2.1 := by
  rw [Formula.weakKleene, Formula.eval, ne_eq,
    Propositional.Formula.eval_weakKleene_eq_undefined_iff, not_exists]
  refine ⟨fun h o ho ↦ by_contra fun hw ↦ h (.inr o.2)
      ⟨Formula.inr_mem_atoms_iff.2 ⟨o.1, ho⟩, by simp [Formula.model, Trivalent.condEvent, hw]⟩,
    ?_⟩
  rintro h (p | ⟨p, p'⟩) ⟨ha, hu⟩
  · simp [Formula.model] at hu
  · obtain ⟨K, hK⟩ := Formula.inr_mem_atoms_iff.1 ha
    simp [Formula.model, Trivalent.condEvent, h _ hK] at hu

/-- With every trigger locally accommodated, the filtering evaluation is defined everywhere. -/
theorem Formula.isBivalent_middleKleene_accommodate (I : Atom → Set W) (F : Formula Atom) :
    Trivalent.IsBivalent (F.accommodate.middleKleene I) :=
  (Trivalent.isBivalent_iff_forall_ne_undefined _).2 fun w ↦
    (Formula.middleKleene_ne_undefined_iff I _ w).2 (by simp)

end Presupposition
