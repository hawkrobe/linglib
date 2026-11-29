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

* `Formula.ccp I F`: the context change potential of `F`, where `I` interprets the atoms.

## Main results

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

namespace Formula

open Classical

variable (I : Atom → Set W)

/-- The context change potential of a formula updates an atom or a trigger by its trivalent
meaning, so a trigger is defined in a context that entails its presupposition. -/
noncomputable def ccp : Formula Atom → CCP.Partial W
  | atom p => CCP.Partial.ofTrivalent ((atom p).middleKleene I)
  | trigger p p' => CCP.Partial.ofTrivalent ((trigger p p').middleKleene I)
  | not F => PartialUpdate.neg (ccp F)
  | bin c F G => c.ccp (ccp F) (ccp G)

private theorem mem_ofTrivalent_middleKleene {F : Formula Atom} {C : Set W}
    (h : C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ) :
    C ∩ F.truth I ∈ CCP.Partial.ofTrivalent (F.middleKleene I) C :=
  (CCP.Partial.mem_ofTrivalent _ _ _).2 ⟨h, Set.ext fun w ↦ and_congr_right fun hw ↦ by
    rw [middleKleene_eq_ofProp I (h hw), Trivalent.ofProp_eq_true_iff]⟩

private theorem ccp_spec (F : Formula Atom) : ∀ C : Set W,
    ((F.ccp I).Admits C → C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ) ∧
      (C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ → C ∩ F.truth I ∈ F.ccp I C) := by
  induction F using Formula.induction with
  | atom p => exact fun C ↦ ⟨id, mem_ofTrivalent_middleKleene I⟩
  | trigger p p' => exact fun C ↦ ⟨id, mem_ofTrivalent_middleKleene I⟩
  | not F ih =>
    refine fun C ↦ ⟨fun h ↦ ?_, fun h ↦ (Part.mem_map_iff _).2 ⟨_, (ih C).2 ?_, ?_⟩⟩
    · simpa [middleKleene, eval_not, Set.subset_def] using (ih C).1 h
    · simpa [middleKleene, eval_not, Set.subset_def] using h
    · rw [Set.sdiff_self_inter, Set.sdiff_eq]; rfl
  | bin c F G ihF ihG =>
    intro C
    rw [subset_compl_gapExt_middleKleene_bin_iff I]
    cases c
    · refine ⟨fun ⟨hφ, hψ⟩ ↦ ?_, fun ⟨hF, hG⟩ ↦ ?_⟩
      · have hF := (ihF C).1 hφ
        beta_reduce at hψ
        rw [Part.get_eq_of_mem ((ihF C).2 hF) hφ] at hψ
        exact ⟨hF, (ihG _).1 hψ⟩
      · have hm := (ihG _).2 hG
        rw [Connective.localContext, Set.inter_assoc] at hm
        exact Part.mem_bind_iff.2 ⟨_, (ihF C).2 hF, hm⟩
    · have e : C \ (C ∩ F.truth I) = Connective.disj.localContext C (F.truth I) := by
        rw [Set.sdiff_self_inter, Set.sdiff_eq]; rfl
      refine ⟨fun ⟨hφ, hψ⟩ ↦ ?_, fun ⟨hF, hG⟩ ↦ ?_⟩
      · have hF := (ihF C).1 hφ
        beta_reduce at hψ
        rw [Part.get_eq_of_mem ((ihF C).2 hF) hφ, e] at hψ
        exact ⟨hF, (ihG _).1 hψ⟩
      · refine Part.mem_bind_iff.2 ⟨_, (ihF C).2 hF, (Part.mem_map_iff _).2
          ⟨Connective.disj.localContext C (F.truth I) ∩ G.truth I,
            by rw [e]; exact (ihG _).2 hG, ?_⟩⟩
        ext w
        simp only [Connective.localContext, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
          truth, Connective.eval, Set.mem_ofPred_eq]
        tauto
    · refine ⟨fun ⟨hφ, hψ⟩ ↦ ?_, fun ⟨hF, hG⟩ ↦ ?_⟩
      · have hF := (ihF C).1 hφ
        beta_reduce at hψ
        rw [Part.get_eq_of_mem ((ihF C).2 hF) hφ] at hψ
        exact ⟨hF, (ihG _).1 hψ⟩
      · refine Part.mem_bind_iff.2 ⟨_, (ihF C).2 hF, (Part.mem_map_iff _).2 ⟨_, (ihG _).2 hG, ?_⟩⟩
        ext w
        simp only [Set.mem_sdiff, Set.mem_inter_iff, truth, Connective.eval, Set.mem_ofPred_eq]
        tauto

/-- The context change potential of a formula admits a context iff the filtering evaluation is
defined throughout the context. -/
theorem admits_ccp_iff {F : Formula Atom} {C : Set W} :
    (F.ccp I).Admits C ↔ C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ :=
  ⟨(ccp_spec I F C).1, fun h ↦ Part.dom_iff_mem.2 ⟨_, (ccp_spec I F C).2 h⟩⟩

theorem ccp_get {F : Formula Atom} {C : Set W} (h : (F.ccp I).Admits C) :
    (F.ccp I C).get h = C ∩ F.truth I :=
  Part.get_eq_of_mem ((ccp_spec I F C).2 ((admits_ccp_iff I).1 h)) h

end Formula

end Presupposition
