module

public import Mathlib.Data.Set.Functor
public import Mathlib.Data.Set.Lattice.Bounded
public import Linglib.Logic.Modal.Basic
public import Linglib.Languages.Japanese.Determiners
public import Linglib.Data.Examples.KratzerShimoyama2002

/-!
# Kratzer and Shimoyama (2002): indeterminate pronouns

In a Hamblin semantics an expression denotes a set of alternatives. An indeterminate pronoun
denotes the individuals of its ontological category, functional application is pointwise, and a
sentential operator closes a set `A` of propositional alternatives into a single proposition:
`[∃]` gives the proposition true where some member of `A` is, `[∀]` the one true where every
member is, and `[Neg]` the one true where none is. Determiner quantification is the case in which
the alternatives are individuals.

German *irgend-* widens a domain-restricted indefinite to the whole extension of its noun. A
possibility modal over `A` says that some member of `A` is true at an accessible world, and a
necessity modal that some member is true at every accessible world. The distribution requirement,
that every member of `A` be true at some accessible world, follows from neither. It is an
implicature. A speaker who chose `A` over a narrower `S ⊂ A` had a reason: the claim over `A` is
stronger, the claim over `S` is false, or the exhaustivity inference of the claim over `S`, which
denies the claim over `A \ S`, is false. Under either modal what is said and these reasons give
the distribution requirement. Under a negated possibility modal what is said gives every reason,
so the reasons add nothing.

A selective indeterminate carries an uninterpretable feature, which is checked against the
nearest operator over it: *irgendein* carries `[∃]` and an in situ wh-phrase `[Q]`.

## Main definitions

* `KratzerShimoyama2002.opExists`, `KratzerShimoyama2002.opForall`, `KratzerShimoyama2002.opNeg`:
  the sentential operators.
* `KratzerShimoyama2002.possibly`, `KratzerShimoyama2002.necessarily`: what a modal over a set of
  alternatives says.
* `KratzerShimoyama2002.distribution`: the distribution requirement.
* `KratzerShimoyama2002.Reason`, `KratzerShimoyama2002.implicature`: a reason for choosing a set
  of alternatives over a narrower one, and the implicature that there is one for each.
* `KratzerShimoyama2002.Checked`: an uninterpretable feature matches the nearest operator.

## Implementation notes

Hamblin functional application is mathlib's `Set.seq`, and singleton denotations are `{f}`; the
sentential operators and the modals return singleton sets. A modal is stated for an accessibility
relation on any type of worlds and for a fixed set of alternatives, where the source evaluates
the alternatives of the scope at the world of the modal. The strengthening reason is strict
entailment between the two claims, and the exhaustivity inference of a claim over `S` is the
negation of the same claim over `A \ S`. The operator an intervener carries is a function on the
interveners of the example rows, and the rows are keyed by the intervener and, in a multiple
question, by its order relative to the wh-phrase. Locators follow the 2002 manuscript.

## References

* [kratzer-shimoyama-2002]
* [hamblin-1973b]
* [kadmon-landman-1993]
* [beck-1996]
-/

@[expose] public section

namespace KratzerShimoyama2002

open ModalLogic
open SetRel

/-! ### Hamblin composition (§2, §3) -/

section Composition

variable {W E : Type*}

theorem seq_singleton (f : E → W → Prop) (A : Set E) : Set.seq {f} A = f '' A := by
  ext p; simp [Set.mem_seq_iff]

/-- `opExists A` is existential closure, the single proposition true where some alternative is. -/
def opExists (A : Set (W → Prop)) : Set (W → Prop) := {fun w ↦ ∃ p ∈ A, p w}

/-- `opForall A` is universal closure, the single proposition true where every alternative is. -/
def opForall (A : Set (W → Prop)) : Set (W → Prop) := {fun w ↦ ∀ p ∈ A, p w}

/-- `opNeg A` is negative closure, the single proposition true where no alternative is. -/
def opNeg (A : Set (W → Prop)) : Set (W → Prop) := {fun w ↦ ∀ p ∈ A, ¬ p w}

theorem opNeg_eq (A : Set (W → Prop)) : opNeg A = {fun w ↦ ¬ ∃ p ∈ A, p w} := by
  simp [opNeg, not_exists]

theorem opExists_singleton (p : W → Prop) : opExists {p} = {p} := by simp [opExists]

theorem opForall_singleton (p : W → Prop) : opForall {p} = {p} := by simp [opForall]

-- (4)
theorem opForall_opExists (A : Set (W → Prop)) : opForall (opExists A) = opExists A :=
  opForall_singleton _

theorem opExists_opForall (A : Set (W → Prop)) : opExists (opForall A) = opForall A :=
  opExists_singleton _

-- §2
theorem opExists_image (P : E → W → Prop) (A : Set E) :
    opExists (P '' A) = {fun w ↦ ∃ x ∈ A, P x w} := by
  simp [opExists]

theorem opForall_image (P : E → W → Prop) (A : Set E) :
    opForall (P '' A) = {fun w ↦ ∀ x ∈ A, P x w} := by
  simp [opForall]

end Composition

/-! ### *Dare(-ga) nemutta* (§2) -/

section Derivation

variable {W E : Type*} (sort : ProForm.OntologicalCategory → E → W → Prop)
  (slept : E → W → Prop)

/-- The individual alternatives of an indeterminate at the evaluation world are the individuals
of its ontological category, so that *dare* 'who' denotes the humans. -/
def alternatives (p : ProForm) (w : W) : Set E := {x | sort p.ontology x w}

/-- `nemutta slept` is *nemutta* 'slept', a single alternative. -/
def nemutta : Set (E → W → Prop) := {slept}

theorem dare_nemutta (w : W) :
    Set.seq (nemutta slept) (alternatives sort Japanese.Pronouns.dare w) =
      {p | ∃ x, sort .person x w ∧ p = slept x} := by
  rw [nemutta, seq_singleton]
  ext p; simp [alternatives, Japanese.Pronouns.dare, eq_comm]

theorem dare_ka (w : W) :
    opExists (Set.seq (nemutta slept) (alternatives sort Japanese.Pronouns.dare w)) =
      {fun w' ↦ ∃ x, sort .person x w ∧ slept x w'} := by
  rw [nemutta, seq_singleton, opExists_image]; rfl

theorem dare_mo (w : W) :
    opForall (Set.seq (nemutta slept) (alternatives sort Japanese.Pronouns.dare w)) =
      {fun w' ↦ ∀ x, sort .person x w → slept x w'} := by
  rw [nemutta, seq_singleton, opForall_image]; rfl

open scoped Denotes in
-- §2: [∃] over the individual alternatives of *dare* is the reading recorded for *dare-ka*
theorem dare_ka_reading [Finite E] (w w' : W) {d : Quantifier.Det.Family}
    (h : d ∈ ⟦Japanese.Determiners.dareKa.toQuantifier⟧) :
    d E (alternatives sort Japanese.Pronouns.dare w) {x | slept x w'} ↔
      ∃ x, sort .person x w ∧ slept x w' := by
  rw [Japanese.Determiners.denote_dareKa] at h
  obtain rfl : d = _ := h
  exact ⟨fun ⟨x, hx, hs⟩ ↦ ⟨x, hx, hs⟩, fun ⟨x, hx, hs⟩ ↦ ⟨x, hx, hs⟩⟩

open scoped Denotes in
-- §2: [∀] over the individual alternatives of *dare* is the reading recorded for *dare-mo*
theorem dare_mo_reading [Finite E] (w w' : W) {d : Quantifier.Det.Family}
    (h : d ∈ ⟦Japanese.Determiners.dareMo.toQuantifier⟧) :
    d E (alternatives sort Japanese.Pronouns.dare w) {x | slept x w'} ↔
      ∀ x, sort .person x w → slept x w' := by
  rw [Japanese.Determiners.denote_dareMo] at h
  obtain rfl : d = _ := h
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

end Derivation

/-! ### Widening and modals (§7) -/

section Modals

variable {W E : Type*}

/-- `ein man D` is *ein Mann* with the contextual domain `D`, a subset of the men. -/
def ein (man : E → Prop) (D : Set E) : Set E := {x | man x ∧ x ∈ D}

/-- *irgend-* widens over every value of the domain variable. -/
def irgend (den : Set E → Set E) : Set E := ⋃ D, den D

theorem irgend_ein (man : E → Prop) : irgend (ein man) = {x | man x} := by
  ext x
  simp only [irgend, ein, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Set.univ, h, Set.mem_univ x⟩⟩

theorem subset_irgend (den : Set E → Set E) (D : Set E) : den D ⊆ irgend den :=
  Set.subset_iUnion den D

/-- `possibly R A` is what *kann* over the propositional alternatives `A` says: some alternative
is true at an accessible world. -/
def possibly (R : SetRel W W) (A : Set (W → Prop)) : W → Prop := ◇[R] fun w ↦ ∃ p ∈ A, p w

/-- `necessarily R A` is what *muss* over the propositional alternatives `A` says: at every
accessible world some alternative is true. -/
def necessarily (R : SetRel W W) (A : Set (W → Prop)) : W → Prop := □[R] fun w ↦ ∃ p ∈ A, p w

/-- `kann R A` is *kann* over the propositional alternatives `A`. -/
def kann (R : SetRel W W) (A : Set (W → Prop)) : Set (W → Prop) := {possibly R A}

/-- `muss R A` is *muss* over the propositional alternatives `A`. -/
def muss (R : SetRel W W) (A : Set (W → Prop)) : Set (W → Prop) := {necessarily R A}

/-- `distribution R A w` is the distribution requirement, that every alternative is possible. -/
def distribution (R : SetRel W W) (A : Set (W → Prop)) (w : W) : Prop :=
  ∀ p ∈ A, ◇[R] p w

variable (R : SetRel W W)

@[simp] theorem possibly_singleton (p : W → Prop) : possibly R {p} = ◇[R] p := by
  simp [possibly]

@[simp] theorem necessarily_singleton (p : W → Prop) : necessarily R {p} = □[R] p := by
  simp [necessarily]

theorem possibly_mono : Monotone (possibly R (W := W)) :=
  fun _ _ h _ ⟨v, hv, p, hp, hpv⟩ ↦ ⟨v, hv, p, h hp, hpv⟩

theorem necessarily_mono : Monotone (necessarily R (W := W)) :=
  fun _ _ h _ hw v hv ↦ let ⟨p, hp, hpv⟩ := hw v hv; ⟨p, h hp, hpv⟩

-- §7: a modal over alternatives is the modal over their existential closure
theorem kann_opExists (A : Set (W → Prop)) : kann R (opExists A) = kann R A := by
  simp [kann, possibly, opExists]

theorem muss_opExists (A : Set (W → Prop)) : muss R (opExists A) = muss R A := by
  simp [muss, necessarily, opExists]

-- §6
theorem not_distribution_of_muss :
    ∃ (R : SetRel Bool Bool) (A : Set (Bool → Prop)) (w : Bool),
      necessarily R A w ∧ ¬ distribution R A w :=
  ⟨.id, {fun w ↦ w = true, fun w ↦ w = false}, true,
    fun w' hw' ↦ ⟨_, Set.mem_insert _ _, (SetRel.mem_id.1 hw').symm⟩,
    fun h ↦ by
      obtain ⟨w', hw', hp⟩ := h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [SetRel.mem_id] at hw'
      subst hw'
      exact Bool.noConfusion hp⟩

end Modals

/-! ### The free-choice implicature (§8) -/

section FreeChoice

variable {W : Type*} (c : Set (W → Prop) → W → Prop) (R : SetRel W W)
  {A S : Set (W → Prop)} {w : W}

/-- `Reason c A S w` says that at `w` there is a reason to make the claim `c` over the
alternatives `A` and not over the narrower `S`: the claim over `A` is stronger, the claim over
`S` is false, or its exhaustivity inference, that `c` fails of the alternatives left out, is
false. -/
def Reason (A S : Set (W → Prop)) (w : W) : Prop :=
  (c A ≤ c S ∧ ¬ c S ≤ c A) ∨ ¬ c S w ∨ c (A \ S) w

/-- `implicature c A w` is the implicature of the claim `c` over the alternatives `A`: there is a
reason against every narrower set of alternatives. -/
def implicature (A : Set (W → Prop)) (w : W) : Prop := ∀ S, S ⊂ A → Reason c A S w

variable {c}

theorem reason_iff (hc : Monotone c) (hS : S ⊆ A) :
    Reason c A S w ↔ (c S w → c (A \ S) w) := by
  simp only [Reason, hc hS, not_true_eq_false, and_false, false_or]
  exact imp_iff_not_or.symm

theorem implicature_pair (hc : Monotone c) {p q : W → Prop} (h : p ≠ q) :
    implicature c {p, q} w ↔ (c {p} w ↔ c {q} w) := by
  have hq : ({q} : Set (W → Prop)) ⊂ {p, q} := Set.ssubset_insert (by simpa using h)
  have hp : ({p} : Set (W → Prop)) ⊂ {p, q} := by
    rw [Set.pair_comm]
    exact Set.ssubset_insert (by simpa using h.symm)
  refine ⟨fun hI ↦ ⟨?_, ?_⟩, fun hI S hS ↦ ?_⟩
  · simpa [Set.pair_sdiff_left h] using (reason_iff hc hp.subset).1 (hI _ hp)
  · simpa [Set.pair_sdiff_right h] using (reason_iff hc hq.subset).1 (hI _ hq)
  · rw [reason_iff hc hS.subset]
    rcases Set.subset_pair_iff_eq.1 hS.subset with rfl | rfl | rfl | rfl
    · exact fun h0 ↦ hc (Set.empty_subset _) _ h0
    · simpa [Set.pair_sdiff_left h] using hI.1
    · simpa [Set.pair_sdiff_right h] using hI.2
    · exact absurd rfl hS.ne

variable (p q : W → Prop)

theorem possibly_pair : possibly R {p, q} w ↔ ◇[R] (fun w ↦ p w ∨ q w) w := by
  simp [possibly]

theorem necessarily_pair : necessarily R {p, q} w ↔ □[R] (fun w ↦ p w ∨ q w) w := by
  simp [necessarily]

variable {p q}

-- (16)
theorem implicature_possibly_pair (h : p ≠ q) :
    implicature (possibly R) {p, q} w ↔ (◇[R] p w ↔ ◇[R] q w) := by
  rw [implicature_pair (possibly_mono R) h, possibly_singleton, possibly_singleton]

-- (17)
theorem implicature_necessarily_pair (h : p ≠ q) :
    implicature (necessarily R) {p, q} w ↔ (□[R] p w ↔ □[R] q w) := by
  rw [implicature_pair (necessarily_mono R) h, necessarily_singleton, necessarily_singleton]

/-- What a possibility modal says of a set of alternatives and its implicature give the
distribution requirement. -/
theorem distribution_of_possibly (hT : possibly R A w) (hI : implicature (possibly R) A w) :
    distribution R A w := by
  intro p hp
  have hS : A \ {p} ⊂ A := Set.sdiff_singleton_ssubset.2 hp
  have h := (reason_iff (possibly_mono R) hS.subset).1 (hI _ hS)
  rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hp), possibly_singleton] at h
  by_cases hs : possibly R (A \ {p}) w
  · exact h hs
  · obtain ⟨v, hv, q, hq, hqv⟩ := hT
    by_cases e : q = p
    · exact ⟨v, hv, e ▸ hqv⟩
    · exact (hs ⟨v, hv, q, ⟨hq, e⟩, hqv⟩).elim

/-- What a necessity modal says of a set of alternatives and its implicature give the
distribution requirement, where some world is accessible. -/
theorem distribution_of_necessarily (hT : necessarily R A w)
    (hI : implicature (necessarily R) A w) (hser : ∃ v, w ~[R] v) : distribution R A w := by
  intro p hp
  have hS : A \ {p} ⊂ A := Set.sdiff_singleton_ssubset.2 hp
  have h := (reason_iff (necessarily_mono R) hS.subset).1 (hI _ hS)
  rw [sdiff_sdiff_eq_self (Set.singleton_subset_iff.2 hp), necessarily_singleton] at h
  by_cases hs : necessarily R (A \ {p}) w
  · obtain ⟨v, hv⟩ := hser
    exact ⟨v, hv, h hs v hv⟩
  · simp only [necessarily, Box, not_forall] at hs
    obtain ⟨v, hv, hn⟩ := hs
    obtain ⟨q, hq, hqv⟩ := hT v hv
    by_cases e : q = p
    · exact ⟨v, hv, e ▸ hqv⟩
    · exact (hn ⟨q, ⟨hq, e⟩, hqv⟩).elim

/-- What a negated possibility modal says of a set of alternatives gives its implicature, (18). -/
theorem implicature_not_possibly (hT : ¬ possibly R A w) :
    implicature (fun S w ↦ ¬ possibly R S w) A w :=
  fun _ _ ↦ .inr (.inr fun h ↦ hT (possibly_mono R Set.sdiff_subset w h))

end FreeChoice

/-! ### Selectivity and intervention (§9) -/

open scoped Denotes in
-- §9
theorem japanese_same_base.{u} :
    Japanese.Determiners.dareKa.indeterminate = Japanese.Determiners.dareMo.indeterminate ∧
      (⟦Japanese.Determiners.dareKa.toQuantifier⟧ : Set Quantifier.Det.Family.{u}) ≠
        ⟦Japanese.Determiners.dareMo.toQuantifier⟧ := by
  refine ⟨rfl, ?_⟩
  rw [Japanese.Determiners.denote_dareKa, Japanese.Determiners.denote_dareMo]
  exact fun h ↦ Quantifier.Det.Family.some_ne_every (Set.singleton_eq_singleton_iff.1 h)

/-- The operators that close a set of alternatives. -/
inductive Operator
  /-- `[∃]`. -/
  | ex
  /-- `[∀]`. -/
  | all
  /-- `[Neg]`. -/
  | neg
  /-- `[Q]`. -/
  | q
  deriving DecidableEq

/-- `Checked u above` says that the uninterpretable feature `u` is checked against the operators
`above` its bearer, listed from the nearest: the nearest one is `u`. -/
def Checked (u : Operator) (above : List Operator) : Prop := above.head? = some u

instance (u : Operator) (above : List Operator) : Decidable (Checked u above) :=
  inferInstanceAs (Decidable (_ = _))

-- (4)
@[simp] theorem checked_cons {u v : Operator} {above : List Operator} :
    Checked u (v :: above) ↔ v = u := by
  simp [Checked]

/-- The operator an intervener carries: inflectional negation is `[Neg]`, a quantifier or a
negative adverbial closes its scope with `[∃]`, and a name or a temporal adverb carries none. -/
def operator : Examples.Intervener → Option Operator
  | .nicht => some .neg
  | .nie | .niemand | .fastJeder | .jemand | .aufKeinenFall => some .ex
  | .derHans | .damals => none

/-- The operators above the in situ wh-phrase of a multiple question: that of the intervener
where the intervener precedes it, then `[Q]`. -/
def aboveWh (i : Examples.Intervener) : Examples.Order → List Operator
  | .intervenerFirst => (operator i).toList ++ [.q]
  | .whFirst => [.q]

/-- A multiple question is acceptable exactly when the `[Q]` of its in situ wh-phrase is checked,
(23) and (24). -/
theorem rows_beck :
    ∀ x : Examples.Example, ∀ i ∈ x.intervener, ∀ o ∈ x.order,
      (x.datum.judgment = .acceptable ↔ Checked .q (aboveWh i o)) := by
  decide

/-- Under a negative operator *irgendein* is acceptable exactly when its `[∃]` is checked against
that operator, (12), (18) and (21). -/
theorem rows_irgendein :
    ∀ x : Examples.Example, x.context.isSome → ∀ i ∈ x.intervener,
      (x.datum.judgment = .acceptable ↔ Checked .ex (operator i).toList) := by
  decide

end KratzerShimoyama2002
