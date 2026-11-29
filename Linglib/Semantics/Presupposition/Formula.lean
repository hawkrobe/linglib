module

public import Linglib.Logic.Propositional.Trivalent
public import Linglib.Semantics.Presupposition.Context

/-!
# Formulas of the propositional fragment

This file defines the formulas on which theories of presupposition projection are compared, the
propositional fragment of the language L of Schlenker's Appendix C, which is also the language of
Kalomoiros's System 1. A formula is built from atoms and triggers by negation and the binary
connectives; a trigger `trigger p p'` presupposes `p` and asserts `p'`, and its classical meaning
is the conjunction of the two.

A formula is evaluated classically, and into a trivalent proposition `W → Trivalent` under given
three-valued connectives: the Strong Kleene ones, Peters' filtering ones, which are the Middle
Kleene ones, and the Weak Kleene ones. Where the filtering evaluation is defined it is the
classical meaning.

## Main definitions

* `Formula`: the propositional formulas over `Propositional.Connective` whose sentence letters
  are atoms and triggers.
* `Formula.truth I F`: the classical meaning, where `I` interprets the atoms.
* `Formula.model I w`: the trivalent model at a world.
* `Formula.eval I C F`: the value of `F` under the trivalent connectives `C` in the model at
  each world.
* `Formula.strongKleene`, `Formula.middleKleene`, `Formula.weakKleene`: the Strong Kleene,
  filtering and Weak Kleene evaluations.
* `Formula.accommodate F`: the formula with every trigger replaced by the conjunction of its
  presupposition and its assertion.

## Implementation notes

The interpretation of the atoms is a function to `Set W`, and a trigger's trivalent meaning is the
conditional event of its assertion on its presupposition. Schlenker's Expressivity (C.3), that every
proposition is denoted by an atom, is not built in: the theories that need it quantify over
propositions where Schlenker quantifies over expressions. The conditional is material, as his
is, and its Strong Kleene clause is by interdefinability from negation and disjunction.

## References

* [schlenker-2009]
* [kalomoiros-2023]
* [karttunen-1974-presupposition]
* [peters-1979]
-/

@[expose] public section

namespace Presupposition

variable {Atom W : Type*}

open Propositional (Connective)

/-! ### Formulas -/

/-- The propositional fragment of L (C.1): the propositional formulas whose sentence letters are
atoms and triggers, a trigger presupposing its first atom and asserting its second. -/
abbrev Formula (Atom : Type*) := Propositional.Formula Connective (Atom ⊕ Atom × Atom)

namespace Formula

/-- An atom. -/
@[match_pattern] abbrev atom (p : Atom) : Formula Atom := Propositional.Formula.atom (.inl p)

/-- The trigger that presupposes `presup` and asserts `assert`. -/
@[match_pattern] abbrev trigger (presup assert : Atom) : Formula Atom :=
  Propositional.Formula.atom (.inr (presup, assert))

/-- The negation of a formula. -/
@[match_pattern] abbrev not (F : Formula Atom) : Formula Atom := Propositional.Formula.neg F

/-- A binary connective applied to two formulas. -/
@[match_pattern] abbrev bin (c : Connective) (F G : Formula Atom) : Formula Atom :=
  Propositional.Formula.bin c F G

/-- Induction on formulas by atoms, triggers, negation and the binary connectives. -/
@[elab_as_elim]
theorem induction {motive : Formula Atom → Prop} (atom : ∀ p, motive (atom p))
    (trigger : ∀ p p', motive (trigger p p')) (not : ∀ F, motive F → motive (not F))
    (bin : ∀ c F G, motive F → motive G → motive (bin c F G)) (F : Formula Atom) : motive F := by
  induction F with
  | atom a => rcases a with p | ⟨p, p'⟩ <;> [exact atom p; exact trigger p p']
  | neg F ih => exact not F ih
  | bin c F G ihF ihG => exact bin c F G ihF ihG

end Formula

namespace Formula

open Classical

variable (I : Atom → Set W)

/-- The classical meaning (C.2) reads a trigger as the conjunction of its two parts. -/
def truth : Formula Atom → Set W
  | atom p => I p
  | trigger p p' => I p ∩ I p'
  | not F => (truth F)ᶜ
  | bin c F G => {w | c.eval (w ∈ truth F) (w ∈ truth G)}

/-- The trivalent model at a world, in which an atom is classical and a trigger is the conditional
event of its assertion on its presupposition. -/
noncomputable def model (w : W) : Propositional.Model (Atom ⊕ Atom × Atom) :=
  Sum.elim (fun p ↦ Trivalent.ofProp (w ∈ I p)) fun t ↦
    Trivalent.condEvent (· ∈ I t.1) (· ∈ I t.2) w

/-- The evaluation by the trivalent connectives `C`: the value of the formula under their
interpretation in the model at each world. -/
noncomputable def eval (C : Trivalent.Connectives) (F : Formula Atom) (w : W) : Trivalent :=
  Propositional.Formula.eval C.interpretation (model I w) F

section Eval

variable (C : Trivalent.Connectives)

theorem eval_atom (p : Atom) : eval I C (atom p) = fun w ↦ Trivalent.ofProp (w ∈ I p) := rfl

theorem eval_trigger (p p' : Atom) :
    eval I C (trigger p p') = Trivalent.condEvent (· ∈ I p) (· ∈ I p') := rfl

theorem eval_not (F : Formula Atom) : eval I C (not F) = (eval I C F)ᶜ := rfl

theorem eval_bin (c : Connective) (F G : Formula Atom) :
    eval I C (bin c F G) = fun w ↦ c.table C (eval I C F w) (eval I C G w) := rfl

end Eval

/-- The Strong Kleene evaluation. -/
noncomputable abbrev strongKleene : Formula Atom → W → Trivalent := eval I .strongKleene

/-- The evaluation by [peters-1979]'s filtering connectives, the Middle Kleene tables. -/
noncomputable abbrev middleKleene : Formula Atom → W → Trivalent := eval I .middleKleene

/-- The Weak Kleene evaluation. -/
noncomputable abbrev weakKleene : Formula Atom → W → Trivalent := eval I .weakKleene

/-- [heim-1983]'s local accommodation: the presupposition of each trigger joins its assertion where
the trigger is. -/
def accommodate : Formula Atom → Formula Atom
  | atom p => atom p
  | trigger p p' => bin .conj (atom p) (atom p')
  | not F => not (accommodate F)
  | bin c F G => bin c (accommodate F) (accommodate G)

@[simp] theorem truth_accommodate (F : Formula Atom) : F.accommodate.truth I = F.truth I := by
  induction F using Formula.induction with
  | atom => rfl
  | trigger => rfl
  | not F ih => simp [accommodate, truth, ih]
  | bin c F G ihF ihG => simp [accommodate, truth, ihF, ihG]

variable {w : W}

theorem middleKleene_bin_ne_undefined_iff {c : Connective} {F G : Formula Atom}
    (hF : F.middleKleene I w ≠ .undefined → F.middleKleene I w = Trivalent.ofProp (w ∈ F.truth I)) :
    (bin c F G).middleKleene I w ≠ .undefined ↔
      F.middleKleene I w ≠ .undefined ∧
        (w ∈ c.localContext Set.univ (F.truth I) → G.middleKleene I w ≠ .undefined) := by
  simp only [middleKleene, eval_bin] at hF ⊢
  refine ⟨fun h ↦ ?_, fun ⟨h, hG⟩ ↦ ?_⟩
  · have h' : F.middleKleene I w ≠ .undefined := by cases c <;> simp_all
    rw [hF h'] at h
    exact ⟨h', fun hl ↦ by cases c <;> simp_all [Connective.localContext]⟩
  · rw [hF h]
    cases c <;> by_cases ht : w ∈ F.truth I <;>
      simp_all [Connective.localContext]

theorem middleKleene_eq_ofProp {F : Formula Atom} (h : F.middleKleene I w ≠ .undefined) :
    F.middleKleene I w = Trivalent.ofProp (w ∈ F.truth I) := by
  induction F using Formula.induction with
  | atom p => rfl
  | trigger p p' =>
    by_cases hp : w ∈ I p <;>
      simp_all [middleKleene, eval_trigger, truth, Trivalent.condEvent_apply]
  | not F ih =>
    simp only [middleKleene, eval_not, Pi.compl_apply, ne_eq,
      Trivalent.compl_eq_undefined_iff] at h ⊢
    simp [ih h, truth]
  | bin c F G ihF ihG =>
    obtain ⟨hF, hG⟩ := (middleKleene_bin_ne_undefined_iff I ihF).1 h
    simp only [middleKleene, eval_bin, ihF hF]
    cases c <;> by_cases ht : w ∈ F.truth I <;>
      simp_all [Connective.localContext, truth, Connective.eval]

theorem middleKleene_bin_ne_undefined {c : Connective} {F G : Formula Atom} :
    (bin c F G).middleKleene I w ≠ .undefined ↔
      F.middleKleene I w ≠ .undefined ∧
        (w ∈ c.localContext Set.univ (F.truth I) → G.middleKleene I w ≠ .undefined) :=
  middleKleene_bin_ne_undefined_iff I (middleKleene_eq_ofProp I)

theorem nonempty_atom : Formula Atom → Nonempty Atom
  | atom p => ⟨p⟩
  | trigger p _ => ⟨p⟩
  | not F => nonempty_atom F
  | bin _ F _ => nonempty_atom F

theorem subset_compl_gapExt_middleKleene_bin_iff {c : Connective} {F G : Formula Atom} {C : Set W} :
    C ⊆ (Trivalent.gapExt ((bin c F G).middleKleene I))ᶜ ↔
      C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ ∧
        c.localContext C (F.truth I) ⊆ (Trivalent.gapExt (G.middleKleene I))ᶜ := by
  have hl (w) : w ∈ c.localContext C (F.truth I) ↔ w ∈ C ∧
      w ∈ c.localContext Set.univ (F.truth I) := by
    cases c <;> simp [Connective.localContext]
  simp only [Set.subset_def, Trivalent.mem_compl_gapExt, middleKleene_bin_ne_undefined I, hl,
      and_imp]
  exact ⟨fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw hc ↦ (h w hw).2 hc⟩,
    fun h w hw ↦ ⟨h.1 w hw, h.2 w hw⟩⟩

end Formula

end Presupposition
