module

public import Linglib.Semantics.Presupposition.Formula
public import Linglib.Semantics.Dynamic.Partial

/-!
# Context change potentials of the propositional fragment

A formula of the propositional fragment has a context change potential: an atom or a trigger
updates a context by its trivalent meaning, so that a trigger is defined in a context that entails
its presupposition, and the connectives are Heim's conjunction and conditional and Beaver's
disjunction. The context change potential of a formula admits a context iff the filtering
evaluation of the formula is defined throughout the context, and it then updates the context to its
worlds at which the formula is classically true.

## Main definitions

* `Propositional.Interpretation.ccp`: the interpretation of the connectives in partial updates.
* `Formula.ccp I F`: the context change potential of `F`, where `I` interprets the atoms.

## Main results

* `isHom_ofTrivalent`: the update of a trivalent proposition is a homomorphism from the pointwise
  Middle Kleene interpretation to the dynamic one.
* `Formula.ccp_eq_ofTrivalent`: the context change potential of a formula is the update of its
  filtering evaluation.
* `Formula.admits_ccp_iff`: `(F.ccp I).Admits C ↔ C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ`.
* `Formula.ccp_get`: where it is admitted, `F.ccp I C` is `C ∩ F.truth I`.

## References

* [heim-1983]
* [beaver-2001]
* [peters-1979]
-/

@[expose] public section

namespace Presupposition

open DynamicSemantics
open Propositional (Connective)

variable {Atom W : Type*}

/-- The dynamic connectives are [heim-1983]'s conjunction and conditional and [beaver-2001]'s
disjunction. -/
noncomputable def _root_.Propositional.Connective.ccp :
    Connective → CCP.Partial W → CCP.Partial W → CCP.Partial W
  | .conj => PartialUpdate.seq
  | .cond => PartialUpdate.cond
  | .disj => CCP.Partial.disj

/-- The interpretation of the connectives in partial updates by Heim's negation and the dynamic
connectives. -/
noncomputable def _root_.Propositional.Interpretation.ccp :
    Propositional.Interpretation Connective (CCP.Partial W) :=
  ⟨PartialUpdate.neg, Connective.ccp⟩

/-- The update of a trivalent proposition is a homomorphism from the pointwise Middle Kleene
interpretation to the dynamic one: Heim's connectives are Peters'. -/
theorem isHom_ofTrivalent :
    (Propositional.Interpretation.middleKleene.pi W).IsHom .ccp CCP.Partial.ofTrivalent :=
  ⟨CCP.Partial.ofTrivalent_neg, fun c p q ↦ by
    cases c <;> [exact CCP.Partial.ofTrivalent_meetMiddle p q;
      exact CCP.Partial.ofTrivalent_joinMiddle p q; exact CCP.Partial.ofTrivalent_cond p q]⟩

namespace Formula

open Classical

variable (I : Atom → Set W)

/-- The context change potential of a formula is its value in partial updates, an atom or a
trigger updating by its trivalent meaning, so that a trigger is defined in a context that entails
its presupposition. -/
noncomputable def ccp (F : Formula Atom) : CCP.Partial W :=
  Propositional.Formula.eval .ccp (fun a ↦ CCP.Partial.ofTrivalent fun w ↦ model I w a) F

/-- The context change potential of a formula is the update of its filtering evaluation. -/
theorem ccp_eq_ofTrivalent (F : Formula Atom) :
    F.ccp I = CCP.Partial.ofTrivalent (F.middleKleene I) := by
  rw [ccp, ← isHom_ofTrivalent.map_eval (fun a w ↦ model I w a) F]
  exact congrArg _ (funext fun w ↦ Propositional.Interpretation.eval_pi_apply _ _ F w)

/-- The context change potential of a formula admits a context iff the filtering evaluation is
defined throughout the context. -/
theorem admits_ccp_iff {F : Formula Atom} {C : Set W} :
    (F.ccp I).Admits C ↔ C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ := by
  rw [ccp_eq_ofTrivalent]
  rfl

theorem ccp_get {F : Formula Atom} {C : Set W} (h : (F.ccp I).Admits C) :
    (F.ccp I C).get h = C ∩ F.truth I := by
  refine Part.get_eq_of_mem ?_ h
  rw [ccp_eq_ofTrivalent]
  exact (CCP.Partial.mem_ofTrivalent _ _ _).2 ⟨(admits_ccp_iff I).1 h,
    Set.ext fun w ↦ and_congr_right fun hw ↦ by
      rw [middleKleene_eq_ofProp I ((admits_ccp_iff I).1 h hw), Trivalent.ofProp_eq_true_iff]⟩

end Formula

end Presupposition
