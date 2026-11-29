module

public import Linglib.Semantics.Dynamic.Partial

/-!
# Formulas of the propositional fragment

This file defines the formulas on which theories of presupposition projection are compared, the
propositional fragment of the language L of Schlenker's Appendix C, which is also the language of
Kalomoiros's System 1 (Definition 3.4.1). A formula is built from atoms and triggers by negation and
the binary connectives of `Connective`; a trigger `trigger p p'` presupposes `p` and asserts `p'`,
and its classical meaning is the conjunction of the two (`Formula.truth`, C.2).

Each binary connective is interpreted classically, by the truth table of any trivalent connectives,
and by Heim's context change potentials, with Beaver's disjunction. The fold `Formula.eval`
evaluates a formula into a trivalent proposition `W → Trivalent` under given connectives, the Strong
Kleene ones for `Formula.strongKleene` and Peters' filtering ones for `Formula.middleKleene`, and
`Formula.ccp` evaluates it into `CCP.Partial`, sending an atom or a trigger to the update of its
trivalent meaning. Where the filtering evaluation is defined it is the classical meaning. The
context change potential admits a context iff the filtering evaluation is defined throughout it, and
it updates the context to its worlds at which the formula is classically true.

## Main definitions

* `Presupposition.Formula`: atoms, triggers, negation and the binary connectives.
* `Presupposition.Formula.truth`: the classical meaning at an interpretation of the atoms.
* `Presupposition.Formula.eval`: the evaluation under trivalent connectives, with
  `Presupposition.Formula.strongKleene`, `Presupposition.Formula.middleKleene` and
  `Presupposition.Formula.weakKleene` its Strong Kleene, filtering and Weak Kleene instances.
* `Presupposition.Formula.ccp`: the dynamic evaluation.
* `Presupposition.Formula.accommodate`: local accommodation, which keeps the classical meaning.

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
* [heim-1983]
* [beaver-2001]
-/

@[expose] public section

namespace Presupposition

open DynamicSemantics

variable {Atom W : Type*}

/-! ### Connectives -/

namespace Connective

/-- The classical truth function of a binary connective. -/
def eval : Connective → Prop → Prop → Prop
  | conj, a, b => a ∧ b
  | cond, a, b => a → b
  | disj, a, b => a ∨ b

/-- The truth table that the trivalent connectives `C` give a binary connective. -/
@[simp] def table (C : Trivalent.Connectives) : Connective → Trivalent → Trivalent → Trivalent
  | conj => C.conj
  | cond => C.cond
  | disj => C.disj

/-- The dynamic connectives are [heim-1983]'s conjunction and conditional and [beaver-2001]'s
disjunction. -/
noncomputable def ccp : Connective → CCP.Partial W → CCP.Partial W → CCP.Partial W
  | .conj => PartialUpdate.seq
  | .cond => PartialUpdate.cond
  | .disj => CCP.Partial.disj

end Connective

/-! ### Formulas -/

/-- The propositional fragment of L (C.1), in which a trigger `trigger p p'` presupposes `p` and
asserts `p'`. -/
inductive Formula (Atom : Type*) where
  | atom (p : Atom)
  | trigger (presup assert : Atom)
  | not (F : Formula Atom)
  | bin (c : Connective) (F G : Formula Atom)
  deriving DecidableEq

namespace Formula

open Classical

variable (I : Atom → Set W)

/-- The classical meaning (C.2) reads a trigger as the conjunction of its two parts. -/
def truth : Formula Atom → Set W
  | atom p => I p
  | trigger p p' => I p ∩ I p'
  | not F => (truth F)ᶜ
  | bin c F G => {w | c.eval (w ∈ truth F) (w ∈ truth G)}

/-- The evaluation by the trivalent connectives `C`, in which an atom is classical and a trigger is
defined where its presupposition holds. -/
noncomputable def eval (C : Trivalent.Connectives) : Formula Atom → W → Trivalent
  | atom p => fun w ↦ Trivalent.ofProp (w ∈ I p)
  | trigger p p' => Trivalent.condEvent (· ∈ I p) (· ∈ I p')
  | not F => (eval C F)ᶜ
  | bin c F G => fun w ↦ c.table C (eval C F w) (eval C G w)

/-- The Strong Kleene evaluation. -/
noncomputable abbrev strongKleene : Formula Atom → W → Trivalent := eval I .strongKleene

/-- The evaluation by [peters-1979]'s filtering connectives, the Middle Kleene tables. -/
noncomputable abbrev middleKleene : Formula Atom → W → Trivalent := eval I .middleKleene

/-- The Weak Kleene evaluation. -/
noncomputable abbrev weakKleene : Formula Atom → W → Trivalent := eval I .weakKleene

/-- The context change potential of a formula updates an atom or a trigger by its trivalent
meaning, so a trigger is defined in a context that entails its presupposition. -/
noncomputable def ccp : Formula Atom → CCP.Partial W
  | atom p => CCP.Partial.ofTrivalent ((atom p).middleKleene I)
  | trigger p p' => CCP.Partial.ofTrivalent ((trigger p p').middleKleene I)
  | not F => PartialUpdate.neg (ccp F)
  | bin c F G => c.ccp (ccp F) (ccp G)

/-- [heim-1983]'s local accommodation: the presupposition of each trigger joins its assertion where
the trigger is. -/
def accommodate : Formula Atom → Formula Atom
  | atom p => atom p
  | trigger p p' => bin .conj (atom p) (atom p')
  | not F => not (accommodate F)
  | bin c F G => bin c (accommodate F) (accommodate G)

@[simp] theorem truth_accommodate (F : Formula Atom) : F.accommodate.truth I = F.truth I := by
  induction F with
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
  simp only [middleKleene, eval] at hF ⊢
  refine ⟨fun h ↦ ?_, fun ⟨h, hG⟩ ↦ ?_⟩
  · have h' : F.middleKleene I w ≠ .undefined := by cases c <;> simp_all
    rw [hF h'] at h
    exact ⟨h', fun hl ↦ by cases c <;> simp_all [Connective.localContext]⟩
  · rw [hF h]
    cases c <;> by_cases ht : w ∈ F.truth I <;>
      simp_all [Connective.localContext]

theorem middleKleene_eq_ofProp {F : Formula Atom} (h : F.middleKleene I w ≠ .undefined) :
    F.middleKleene I w = Trivalent.ofProp (w ∈ F.truth I) := by
  induction F with
  | atom p => rfl
  | trigger p p' =>
    by_cases hp : w ∈ I p <;> simp_all [middleKleene, eval, truth, Trivalent.condEvent_apply]
  | not F ih =>
    simp only [middleKleene, eval, Pi.compl_apply, ne_eq, Trivalent.compl_eq_undefined_iff] at h ⊢
    simp [ih h, truth]
  | bin c F G ihF ihG =>
    obtain ⟨hF, hG⟩ := (middleKleene_bin_ne_undefined_iff I ihF).1 h
    simp only [middleKleene, eval, ihF hF]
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

private theorem mem_ofTrivalent_middleKleene {F : Formula Atom} {C : Set W}
    (h : C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ) :
    C ∩ F.truth I ∈ CCP.Partial.ofTrivalent (F.middleKleene I) C :=
  (CCP.Partial.mem_ofTrivalent _ _ _).2 ⟨h, Set.ext fun w ↦ and_congr_right fun hw ↦ by
    rw [middleKleene_eq_ofProp I (h hw), Trivalent.ofProp_eq_true_iff]⟩

private theorem ccp_spec (F : Formula Atom) : ∀ C : Set W,
    ((F.ccp I).Admits C → C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ) ∧
      (C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ → C ∩ F.truth I ∈ F.ccp I C) := by
  induction F with
  | atom p => exact fun C ↦ ⟨id, mem_ofTrivalent_middleKleene I⟩
  | trigger p p' => exact fun C ↦ ⟨id, mem_ofTrivalent_middleKleene I⟩
  | not F ih =>
    refine fun C ↦ ⟨fun h ↦ ?_, fun h ↦ (Part.mem_map_iff _).2 ⟨_, (ih C).2 ?_, ?_⟩⟩
    · simpa [middleKleene, eval, Set.subset_def] using (ih C).1 h
    · simpa [middleKleene, eval, Set.subset_def] using h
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
    · refine ⟨fun ⟨hφ, hψ⟩ ↦ ?_, fun ⟨hF, hG⟩ ↦ ?_⟩
      · have hF := (ihF C).1 hφ
        beta_reduce at hψ
        rw [Part.get_eq_of_mem ((ihF C).2 hF) hφ] at hψ
        exact ⟨hF, (ihG _).1 hψ⟩
      · refine Part.mem_bind_iff.2 ⟨_, (ihF C).2 hF, (Part.mem_map_iff _).2 ⟨_, (ihG _).2 hG, ?_⟩⟩
        ext w
        simp only [Set.mem_sdiff, Set.mem_inter_iff, truth, Connective.eval, Set.mem_ofPred_eq]
        tauto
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
