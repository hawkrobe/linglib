module

public import Linglib.Logic.Trivalent.Modal
public import Linglib.Logic.Trivalent.Probability
public import Linglib.Core.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Linglib.Semantics.Modality.DomainSemantics
public import Linglib.Semantics.Conditionals.Basic

/-!
# Égré, Rossi and Sprenger (2026): Trivalent conditionals, Kratzer style

Égré, Rossi and Sprenger extend the three-valued semantics of indicative conditionals to epistemic
*must* and *might*. A sentence takes a value at a context `s`, a set of worlds, and a world `w`.
The Boolean connectives are those of [cooper-1968]: Kleene's negation, and a conjunction and a
disjunction that skip a void operand. The modals are the necessity and possibility of Haug's
quantifiers, which skip void instances, along the relation of each world to the worlds of the
context: *must A* is false if `A` is false somewhere in `s`, void if `A` is void throughout `s`,
and true otherwise. The restriction of `s` to `A` keeps the worlds of `s` at which
`A` is not false, `s/A = {w ∈ s | ⟦A⟧^{s,w} ≠ 0}`, and the update `s[A]` is `s/A` if `A` is not
false at any world of `s/A` relative to `s/A`, and empty otherwise. The conditional is a binary
connective that restricts the context of its consequent: `⟦A → B⟧^{s,w}` is `⟦B⟧^{s[A],w}` if
`w ∈ s[A]`, and void otherwise.

A context accepts a sentence that is false at none of its worlds. On sentences whose value does
not depend on the context, the update is the restriction and the conditional has Cooper's truth
table, so import-export holds for such antecedents. A context accepts *if A, B* exactly when its
update with `A` accepts `B`. Hence *if A, B*, *if A, must B* and *must (if A, B)* are accepted by
the same contexts, although the first can be true where the second is false, and a conditional
with nonmodal parts is accepted exactly when the strict conditional over the context holds. No
nonempty context accepts *might p and not p* and every update with it is empty. Consequence
preserves acceptance: it validates modus ponens, the inference from `A` to *must A* and back, and
the commutation of the conditional with both modals.

The probability of a sentence at a context is the probability of its valuation there, the weight
of its truth among the worlds where it is not void. A context accepts a sentence exactly when
every probability measure that gives the context probability one gives the sentence probability
one, and under such a measure a modal sentence has probability zero or one. A conditional with
nonmodal parts has the conditional probability of its consequent given its antecedent, and *if A,
must B* is at most as probable as *if A, B*. When a fair die has been tossed, *the outcome is
greater than one* has probability 5/6 and *the outcome must be greater than one* has probability
zero. On a finite set of worlds, consequence is preservation of probability one under the measures
that give a context probability one and each of its worlds positive probability.

## Implementation notes

A sentence is its valuation, a function `Set W → W → Trivalent`, as in domain semantics, so
results stated for all such functions hold of the formulas of every model. The nonmodal fragment
is replaced by the property that the proofs use, that the value does not depend on the context.

The value of a sentence at a world `w` outside the context `s` is its value at the context `{w}`.
The clauses for the modals and the conditional evaluate at `ctx s w`, which is `s` if `w ∈ s` and
`{w}` otherwise; the other clauses do not consult the context.

Consequence is stated for a fixed set of worlds and quantifies over its contexts.

A credence is a probability measure on a discrete measurable space of worlds, and it mirrors a
context to which it gives probability one. The equality of the probabilities of *if A, must B*
and *must (if A, B)*, and the agreement of consequence with preservation of probability one, are
stated for measures that also give each world of the context positive probability, the latter on
a finite set of worlds.

## TODO

* The failures of uniform substitution, of replacement of equivalents and of modus tollens for
  modal sentences, the deduction theorem, and the incompatibility of *not B* with *might B* for
  modal `B`.

## References

* [egre-rossi-sprenger-2026b]
* [cooper-1968]
* [yalcin-2007]
* [veltman-1996]
-/

@[expose] public section

namespace EgreRossiSprenger2026b

open Trivalent Consequence ModalLogic

variable {W : Type*}

open Classical in
/-- The context at which a sentence is evaluated at `w`: the context `s` if `w` lies in it, and
`{w}` otherwise. -/
noncomputable def ctx (s : Set W) (w : W) : Set W := if w ∈ s then s else {w}

theorem ctx_of_mem {s : Set W} {w : W} (h : w ∈ s) : ctx s w = s := ite_eq_left h

theorem mem_ctx (s : Set W) (w : W) : w ∈ ctx s w := by
  unfold ctx; split_ifs with h; exacts [h, rfl]

/-- A sentence takes one of three values at a context and a world. -/
abbrev Sentence (W : Type*) := Set W → W → Trivalent

/-- A context accepts a sentence that is false at none of its worlds. -/
def Accepts (s : Set W) (φ : Sentence W) : Prop := ∀ w ∈ s, φ s w ≠ .false

namespace Sentence

variable (φ ψ : Sentence W) (s : Set W)

open Classical in
/-- A nonmodal sentence without conditionals is true at the worlds of a proposition and false
elsewhere. -/
noncomputable def ofSet (p : Set W) : Sentence W := fun _ w ↦ ofProp (w ∈ p)

open Classical in
/-- A sentence of domain semantics, read as a sentence that is nowhere void. -/
noncomputable def ofDomain (χ : DomainSemantics.Sentence W) : Sentence W :=
  fun s w ↦ ofProp (χ s w)

/-- Table 2: Cooper's conjunction is void if both conjuncts are and otherwise ignores a void
conjunct. -/
def conj : Sentence W := fun s w ↦ meetBelnap (φ s w) (ψ s w)

/-- Table 2: Cooper's disjunction is void if both disjuncts are and otherwise ignores a void
disjunct. -/
def disj : Sentence W := fun s w ↦ joinBelnap (φ s w) (ψ s w)

/-- Definition 2: the restriction of a context to a sentence keeps the worlds at which the
sentence is not false. -/
def restrict : Set W := {w ∈ s | φ s w ≠ .false}

open Classical in
/-- Definition 2: the update of a context with a sentence is the restriction if the restriction
accepts the sentence, and is empty otherwise. -/
noncomputable def update : Set W := if Accepts (φ.restrict s) φ then φ.restrict s else ∅

/-- Definition 3: *must φ* is false if `φ` is false at a world of the context, void if `φ` is
void throughout the context, and true otherwise. -/
noncomputable def box : Sentence W :=
  fun s w ↦ boxHaug (SetRel.cgraph (ctx s)) (φ (ctx s w)) w

/-- Definition 3: *might φ* is true if `φ` is true at a world of the context, void if `φ` is void
throughout the context, and false otherwise. -/
noncomputable def dia : Sentence W :=
  fun s w ↦ diamondHaug (SetRel.cgraph (ctx s)) (φ (ctx s w)) w

open Classical in
/-- Definition 3: *if φ, ψ* has the value of `ψ` at the context updated with `φ` if the world
survives the update, and is void otherwise. -/
noncomputable def cond : Sentence W := fun s w ↦
  if w ∈ φ.update (ctx s w) then ψ (φ.update (ctx s w)) w else .undefined

/-- The value of a context-free sentence does not depend on the context. -/
def ContextFree : Prop := ∀ s t w, φ s w = φ t w

variable {φ ψ} {χ : Sentence W} {s} {w : W} {p q : Set W}

/-! ### Restriction and update -/

theorem mem_restrict : w ∈ φ.restrict s ↔ w ∈ s ∧ φ s w ≠ .false := .rfl

theorem restrict_subset : φ.restrict s ⊆ s := Set.sep_subset _ _

theorem update_subset_restrict : φ.update s ⊆ φ.restrict s := by
  unfold update; split_ifs; exacts [subset_rfl, Set.empty_subset _]

theorem update_subset : φ.update s ⊆ s := update_subset_restrict.trans restrict_subset

theorem accepts_update : Accepts (φ.update s) φ := by
  unfold update; split_ifs with h; exacts [h, fun _ h ↦ h.elim]

theorem update_of_accepts (h : Accepts s φ) : φ.update s = s := by
  have hr : φ.restrict s = s := Set.ext fun w ↦ ⟨And.left, fun hw ↦ ⟨hw, h w hw⟩⟩
  rw [update, hr, ite_eq_left h]

private theorem update_of_forall_iff {P : Prop} [Decidable P] (h : ∀ w ∈ s, φ s w ≠ .false ↔ P) :
    φ.update s = if P then s else ∅ := by
  by_cases hP : P
  · rw [ite_eq_left hP]; exact update_of_accepts fun w hw ↦ (h w hw).2 hP
  · rw [ite_eq_right hP]
    exact Set.subset_empty_iff.1 fun w hw ↦
      hP ((h w (update_subset hw)).1 (update_subset_restrict hw).2)

/-! ### Context-free sentences -/

theorem contextFree_ofSet (p : Set W) : (ofSet p).ContextFree := fun _ _ _ ↦ rfl

theorem ContextFree.compl (h : φ.ContextFree) : φᶜ.ContextFree :=
  fun s t w ↦ congrArg (·ᶜ) (h s t w)

theorem ContextFree.conj (hφ : φ.ContextFree) (hψ : ψ.ContextFree) : (φ.conj ψ).ContextFree :=
  fun s t w ↦ congrArg₂ meetBelnap (hφ s t w) (hψ s t w)

theorem ContextFree.disj (hφ : φ.ContextFree) (hψ : ψ.ContextFree) : (φ.disj ψ).ContextFree :=
  fun s t w ↦ congrArg₂ joinBelnap (hφ s t w) (hψ s t w)

theorem ContextFree.mem_restrict (h : φ.ContextFree) (t : Set W) :
    w ∈ φ.restrict s ↔ w ∈ s ∧ φ t w ≠ .false := by
  rw [Sentence.mem_restrict, h s t w]

-- Fact 1
theorem ContextFree.update_eq_restrict (h : φ.ContextFree) (s : Set W) :
    φ.update s = φ.restrict s :=
  ite_eq_left fun _ hw ↦ ((h.mem_restrict _).1 hw).2

theorem conj_comm (φ ψ : Sentence W) : φ.conj ψ = ψ.conj φ :=
  funext₂ fun _ _ ↦ meetBelnap_comm _ _

-- Proposition 3
theorem ContextFree.update_update (hφ : φ.ContextFree) (hψ : ψ.ContextFree) (s : Set W) :
    ψ.update (φ.update s) = (φ.conj ψ).update s := by
  rw [hφ.update_eq_restrict, hψ.update_eq_restrict, (hφ.conj hψ).update_eq_restrict]
  ext w
  rw [hψ.mem_restrict s, Sentence.mem_restrict, Sentence.mem_restrict, and_assoc]
  simp only [Sentence.conj, ne_eq, meetBelnap_eq_false_iff, not_or]

-- Proposition 3
theorem ContextFree.update_comm (hφ : φ.ContextFree) (hψ : ψ.ContextFree) (s : Set W) :
    ψ.update (φ.update s) = φ.update (ψ.update s) := by
  rw [hφ.update_update hψ, hψ.update_update hφ, conj_comm]

theorem restrict_ofSet : (ofSet p).restrict s = s ∩ p := by
  classical exact Set.ext fun _ ↦ and_congr_right fun _ ↦
    undefined_le_iff_ne_false.symm.trans undefined_le_ofProp_iff

/-! ### The conditional -/

theorem cond_of_mem (h : w ∈ φ.update (ctx s w)) :
    φ.cond ψ s w = ψ (φ.update (ctx s w)) w :=
  ite_eq_left h

theorem cond_of_notMem (h : w ∉ φ.update (ctx s w)) : φ.cond ψ s w = .undefined := ite_eq_right h

open Classical in
theorem cond_apply (hw : w ∈ s) :
    φ.cond ψ s w = if w ∈ φ.update s then ψ (φ.update s) w else .undefined := by
  simp only [cond, ctx_of_mem hw]

/-- Definition 1: on sentences whose value does not depend on the context, the conditional has
Cooper's truth table. -/
theorem ContextFree.cond_apply (hφ : φ.ContextFree) (hψ : ψ.ContextFree) (s : Set W) (w : W) :
    φ.cond ψ s w = condAssert .lp (φ s w) (ψ s w) := by
  have hm : w ∈ φ.update (ctx s w) ↔ φ s w ≠ .false := by
    rw [hφ.update_eq_restrict, hφ.mem_restrict s, and_iff_right (mem_ctx s w)]
  by_cases h : φ s w = .false
  · rw [cond_of_notMem (mt hm.1 (not_not.2 h)), h, condAssert_false_left]
  · rw [cond_of_mem (hm.2 h), hψ _ s w, condAssert_of_le (undefined_le_iff_ne_false.2 h)]

theorem ContextFree.cond (hφ : φ.ContextFree) (hψ : ψ.ContextFree) : (φ.cond ψ).ContextFree :=
  fun s t w ↦ by rw [hφ.cond_apply hψ, hφ.cond_apply hψ, hφ s t w, hψ s t w]

-- Proposition 2
theorem compl_cond (φ ψ : Sentence W) : (φ.cond ψ)ᶜ = φ.cond ψᶜ := by
  funext s w
  change (φ.cond ψ s w)ᶜ = _
  by_cases hm : w ∈ φ.update (ctx s w)
  · rw [cond_of_mem hm, cond_of_mem hm]; rfl
  · rw [cond_of_notMem hm, cond_of_notMem hm]; rfl

/-- Corollary 1: import-export holds for antecedents whose value does not depend on the
context. -/
theorem ContextFree.cond_cond (hφ : φ.ContextFree) (hψ : ψ.ContextFree) (χ : Sentence W) :
    φ.cond (ψ.cond χ) = (φ.conj ψ).cond χ := by
  funext s w
  have hu := hφ.update_update hψ (ctx s w)
  by_cases hm' : w ∈ φ.update (ctx s w)
  · have hc := ctx_of_mem hm'
    by_cases hm : w ∈ (φ.conj ψ).update (ctx s w)
    · have hm'' : w ∈ ψ.update (ctx (φ.update (ctx s w)) w) := by rwa [hc, hu]
      rw [cond_of_mem hm, cond_of_mem hm', cond_of_mem hm'', hc, hu]
    · have hm'' : w ∉ ψ.update (ctx (φ.update (ctx s w)) w) := by rwa [hc, hu]
      rw [cond_of_notMem hm, cond_of_mem hm', cond_of_notMem hm'']
  · have hm : w ∉ (φ.conj ψ).update (ctx s w) := fun h ↦ hm' (update_subset (hu ▸ h))
    rw [cond_of_notMem hm, cond_of_notMem hm']

/-! ### The modals -/

theorem box_eq_false_iff : φ.box s w = .false ↔ ∃ v ∈ ctx s w, φ (ctx s w) v = .false := by
  simp [box, Diamond]

theorem box_eq_true_iff :
    φ.box s w = .true ↔
      (∃ v ∈ ctx s w, φ (ctx s w) v ≠ .undefined) ∧ ∀ v ∈ ctx s w, φ (ctx s w) v ≠ .false := by
  simp [box, Box, Diamond]

theorem dia_eq_false_iff :
    φ.dia s w = .false ↔
      (∃ v ∈ ctx s w, φ (ctx s w) v ≠ .undefined) ∧ ∀ v ∈ ctx s w, φ (ctx s w) v ≠ .true := by
  simp [dia, Box, Diamond]

theorem box_ne_false_iff (hw : w ∈ s) : φ.box s w ≠ .false ↔ Accepts s φ := by
  simp [box_eq_false_iff, ctx_of_mem hw, Accepts]

theorem dia_ne_false_iff (hw : w ∈ s) :
    φ.dia s w ≠ .false ↔ (∃ v ∈ s, φ s v = .true) ∨ ∀ v ∈ s, φ s v = .undefined := by
  rw [ne_eq, dia_eq_false_iff, ctx_of_mem hw, not_and_or, or_comm]
  simp

theorem accepts_box_iff : Accepts s φ.box ↔ Accepts s φ :=
  ⟨fun h w hw ↦ (box_ne_false_iff hw).1 (h w hw) w hw, fun h _ hw ↦ (box_ne_false_iff hw).2 h⟩

theorem accepts_dia_iff :
    Accepts s φ.dia ↔ (∃ v ∈ s, φ s v = .true) ∨ ∀ v ∈ s, φ s v = .undefined :=
  ⟨fun h ↦ s.eq_empty_or_nonempty.elim (fun hs ↦ .inr fun v hv ↦ (hs ▸ hv : v ∈ (∅ : Set W)).elim)
    fun ⟨w, hw⟩ ↦ (dia_ne_false_iff hw).1 (h w hw), fun h _ hw ↦ (dia_ne_false_iff hw).2 h⟩

open Classical in
-- Fact 2
theorem update_box (φ : Sentence W) (s : Set W) :
    φ.box.update s = if Accepts s φ then s else ∅ :=
  update_of_forall_iff fun _ ↦ box_ne_false_iff

open Classical in
-- Fact 2
theorem update_dia (φ : Sentence W) (s : Set W) :
    φ.dia.update s =
      if (∃ v ∈ s, φ s v = .true) ∨ ∀ v ∈ s, φ s v = .undefined then s else ∅ :=
  update_of_forall_iff fun _ ↦ dia_ne_false_iff

-- Fact 3
theorem cond_box_eq_false (h : φ.cond ψ s w = .false) : φ.cond ψ.box s w = .false := by
  by_cases hm : w ∈ φ.update (ctx s w)
  · rw [cond_of_mem hm] at h ⊢
    exact box_eq_false_iff.2 ⟨w, mem_ctx _ w, by rwa [ctx_of_mem hm]⟩
  · rw [cond_of_notMem hm] at h; cases h

/-! ### Acceptance -/

theorem accepts_ofSet_iff : Accepts s (ofSet p) ↔ s ⊆ p := by
  classical exact forall₂_congr fun _ _ ↦
    undefined_le_iff_ne_false.symm.trans undefined_le_ofProp_iff

/-- A context accepts a conditional exactly when its update with the antecedent accepts the
consequent. -/
theorem accepts_cond_iff : Accepts s (φ.cond ψ) ↔ Accepts (φ.update s) ψ := by
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have := h w (update_subset hw)
    rwa [cond_apply (update_subset hw), ite_eq_left hw] at this
  · rw [cond_apply hw]
    split_ifs with hm
    exacts [h w hm, by decide]

/-- Theorem 1: *if φ, ψ* and *if φ, must ψ* are accepted by the same contexts. -/
theorem accepts_cond_box_iff : Accepts s (φ.cond ψ.box) ↔ Accepts s (φ.cond ψ) := by
  rw [accepts_cond_iff, accepts_cond_iff, accepts_box_iff]

-- Theorem 1
theorem accepts_box_cond_iff : Accepts s (φ.cond ψ).box ↔ Accepts s (φ.cond ψ) :=
  accepts_box_iff

-- Fact 8
theorem accepts_dia_cond_iff : Accepts s (φ.cond ψ).dia ↔ Accepts s (φ.cond ψ.dia) := by
  rw [accepts_cond_iff, accepts_dia_iff, accepts_dia_iff]
  constructor
  · rintro (⟨w, hw, h⟩ | h)
    · rw [cond_apply hw] at h
      split_ifs at h with hm
      exact .inl ⟨w, hm, h⟩
    · refine .inr fun w hw ↦ ?_
      have := h w (update_subset hw)
      rwa [cond_apply (update_subset hw), ite_eq_left hw] at this
  · rintro (⟨w, hw, h⟩ | h)
    · exact .inl ⟨w, update_subset hw, by rwa [cond_apply (update_subset hw), ite_eq_left hw]⟩
    · refine .inr fun w hw ↦ ?_
      rw [cond_apply hw]
      split_ifs with hm
      exacts [h w hm, rfl]

-- Acceptance of a conditional with nonmodal parts is the strict conditional over the context.
theorem accepts_cond_ofSet_iff {I : Type*} (i : I) :
    Accepts s ((ofSet p).cond (ofSet q)) ↔ i ∈ Conditional.strictImp (fun _ ↦ s) p q := by
  rw [accepts_cond_iff, (contextFree_ofSet p).update_eq_restrict, restrict_ofSet,
    accepts_ofSet_iff, Conditional.mem_strictImp]

-- Fact 5
theorem not_accepts_dia_conj_compl (p : Set W) (hs : s.Nonempty) :
    ¬ Accepts s ((ofSet p).dia.conj (ofSet p)ᶜ) := by
  classical
  obtain ⟨w, hw⟩ := hs
  intro h
  have hp : ∀ v ∈ s, ofSet p s v ≠ .true := fun v hv hT ↦
    h v hv (meetBelnap_eq_false_iff.2 (.inr (compl_eq_false_iff.2 hT)))
  refine h w hw (meetBelnap_eq_false_iff.2 (.inl (dia_eq_false_iff.2 ?_)))
  rw [ctx_of_mem hw]
  exact ⟨⟨w, hw, ofProp_ne_undefined⟩, hp⟩

-- Fact 5
theorem update_dia_conj_compl (p : Set W) (s : Set W) :
    ((ofSet p).dia.conj (ofSet p)ᶜ).update s = ∅ := by
  rw [update]
  split_ifs with h
  · exact Set.not_nonempty_iff_eq_empty.1 fun hu ↦ not_accepts_dia_conj_compl p hu h
  · rfl

/-! ### Consequence -/

-- Fact 7
theorem entails_box (φ : Sentence W) : {φ} ⊨[Accepts] φ.box :=
  fun _ h ↦ accepts_box_iff.2 (h φ rfl)

-- Fact 7
theorem box_entails (φ : Sentence W) : {φ.box} ⊨[Accepts] φ :=
  fun _ h ↦ accepts_box_iff.1 (h _ rfl)

-- Corollary 2
theorem cond_entails_cond_box (φ ψ : Sentence W) : {φ.cond ψ} ⊨[Accepts] φ.cond ψ.box :=
  fun _ h ↦ accepts_cond_box_iff.2 (h _ rfl)

-- Corollary 2
theorem cond_box_entails_cond (φ ψ : Sentence W) : {φ.cond ψ.box} ⊨[Accepts] φ.cond ψ :=
  fun _ h ↦ accepts_cond_box_iff.1 (h _ rfl)

-- Fact 10
theorem modus_ponens (φ ψ : Sentence W) : {φ.cond ψ, φ} ⊨[Accepts] ψ := fun s h ↦ by
  have := accepts_cond_iff.1 (h _ (.inl rfl))
  rwa [update_of_accepts (h _ (.inr rfl))] at this

/-! ### Domain semantics -/

section Domain

variable {χ : DomainSemantics.Sentence W}

theorem accepts_ofDomain_iff : Accepts s (ofDomain χ) ↔ χ.AcceptedIn s := by
  classical exact forall₂_congr fun _ _ ↦
    undefined_le_iff_ne_false.symm.trans undefined_le_ofProp_iff

theorem box_ofDomain (hw : w ∈ s) : (ofDomain χ).box s w = ofDomain χ.must s w := by
  classical
  have h : ∃ v ∈ s, ofDomain χ s v ≠ .undefined := ⟨w, hw, ofProp_ne_undefined⟩
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [box_eq_true_iff, ctx_of_mem hw, and_iff_right h]
    simp [ofDomain, DomainSemantics.Sentence.must]
  · rw [box_eq_false_iff, ctx_of_mem hw]
    simp [ofDomain, DomainSemantics.Sentence.must]

end Domain

private theorem cond_box_ne_true {w₀ : W} (h₀ : w₀ ∈ s) (hF : φ.cond ψ s w₀ = .false)
    (hw : w ∈ s) : φ.cond ψ.box s w ≠ .true := by
  have hm₀ : w₀ ∈ φ.update s := by
    by_contra hm; rw [cond_apply h₀, ite_eq_right hm] at hF; cases hF
  rw [cond_apply h₀, ite_eq_left hm₀] at hF
  rw [cond_apply hw]
  by_cases hm : w ∈ φ.update s
  · have hb : ψ.box (φ.update s) w = .false :=
      box_eq_false_iff.2 ⟨w₀, by rwa [ctx_of_mem hm], by rwa [ctx_of_mem hm]⟩
    rw [ite_eq_left hm, hb]; decide
  · rw [ite_eq_right hm]; decide

/-! ### Probability -/

section Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable [MeasurableSpace W] [DiscreteMeasurableSpace W] {μ : Measure W}

private theorem measure_compl_eq_zero [IsProbabilityMeasure μ] (hμ : μ s = 1) : μ sᶜ = 0 :=
  (prob_compl_eq_zero_iff MeasurableSet.of_discrete).2 hμ

theorem prob_eq_one_of_accepts [IsProbabilityMeasure μ] (hμ : μ s = 1) (h : Accepts s φ) :
    prob μ (φ s) = 1 :=
  prob_eq_one_of_measure_negExt_eq_zero
    (measure_mono_null (show negExt (φ s) ⊆ sᶜ from fun w hw hs ↦ h w hs hw)
      (measure_compl_eq_zero hμ))

theorem prob_eq_zero_of_forall_eq_false [IsProbabilityMeasure μ] (hμ : μ s = 1)
    (h : ∀ w ∈ s, φ s w = .false) : prob μ (φ s) = 0 := by
  have hp : posExt (φ s) ⊆ sᶜ := fun w hw hs ↦ by rw [mem_posExt, h w hs] at hw; cases hw
  have hd : s ⊆ (gapExt (φ s))ᶜ := fun w hw hg ↦ by rw [mem_gapExt, h w hw] at hg; cases hg
  refine prob_eq_zero (measure_mono_null hp (measure_compl_eq_zero hμ)) fun h0 ↦ ?_
  have hs := measure_mono_null hd h0
  rw [hμ] at hs; exact one_ne_zero hs

-- Definition 7
theorem accepts_iff_forall_prob_eq_one :
    Accepts s φ ↔ ∀ μ : Measure W, IsProbabilityMeasure μ → μ s = 1 → prob μ (φ s) = 1 := by
  refine ⟨fun h μ _ hμ ↦ prob_eq_one_of_accepts hμ h, fun h w hw hF ↦ ?_⟩
  have h1 := h (Measure.dirac w) inferInstance (Measure.dirac_apply_of_mem hw)
  have hP : w ∉ posExt (φ s) := fun hp ↦ by rw [mem_posExt, hF] at hp; cases hp
  have hD : w ∈ (gapExt (φ s))ᶜ := fun hg ↦ by rw [mem_gapExt, hF] at hg; cases hg
  have h0 : prob (Measure.dirac w) (φ s) = 0 := prob_eq_zero
    (by rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem hP])
    (by rw [Measure.dirac_apply_of_mem hD]; exact one_ne_zero)
  exact one_ne_zero (h1.symm.trans h0)

theorem prob_eq_one_iff_accepts [IsProbabilityMeasure μ] (hμ : μ s = 1)
    (hreg : ∀ w ∈ s, μ {w} ≠ 0) : prob μ (φ s) = 1 ↔ Accepts s φ := by
  refine ⟨fun h w hw hF ↦ hreg w hw ?_, prob_eq_one_of_accepts hμ⟩
  exact measure_mono_null (show {w} ⊆ negExt (φ s) from Set.singleton_subset_iff.2 hF)
    ((prob_eq_one_iff .of_discrete).1 h)

-- Theorem 2
theorem entails_iff_forall_prob [Finite W] {Γ : Set (Sentence W)} :
    Γ ⊨[Accepts] φ ↔ ∀ (s : Set W) (μ : Measure W), IsProbabilityMeasure μ → μ s = 1 →
      (∀ w ∈ s, μ {w} ≠ 0) → (∀ γ ∈ Γ, prob μ (γ s) = 1) → prob μ (φ s) = 1 := by
  refine ⟨fun h s μ _ hμ hreg hΓ ↦ (prob_eq_one_iff_accepts hμ hreg).2
    (h s fun γ hγ ↦ (prob_eq_one_iff_accepts hμ hreg).1 (hΓ γ hγ)), fun h s hΓ ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact fun _ hw ↦ hw.elim
  · have := isProbabilityMeasure_uniformOn s.toFinite hne
    have hμ := uniformOn_self s.toFinite hne
    have hreg : ∀ w ∈ s, uniformOn s {w} ≠ 0 := fun w hw ↦ by
      rw [uniformOn_apply_singleton_of_mem s.toFinite hw]
      exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    exact (prob_eq_one_iff_accepts hμ hreg).1
      (h s _ this hμ hreg fun γ hγ ↦ (prob_eq_one_iff_accepts hμ hreg).2 (hΓ γ hγ))

-- Fact 4
theorem prob_box_eq_zero_or_one [IsProbabilityMeasure μ] (hμ : μ s = 1) :
    prob μ (φ.box s) = 0 ∨ prob μ (φ.box s) = 1 := by
  by_cases h : Accepts s φ.box
  · exact .inr (prob_eq_one_of_accepts hμ h)
  · exact .inl (prob_eq_zero_of_forall_eq_false hμ fun w hw ↦
      of_not_not fun hne ↦ h (accepts_box_iff.2 ((box_ne_false_iff hw).1 hne)))

-- Fact 4
theorem prob_dia_eq_zero_or_one [IsProbabilityMeasure μ] (hμ : μ s = 1) :
    prob μ (φ.dia s) = 0 ∨ prob μ (φ.dia s) = 1 := by
  by_cases h : Accepts s φ.dia
  · exact .inr (prob_eq_one_of_accepts hμ h)
  · exact .inl (prob_eq_zero_of_forall_eq_false hμ fun w hw ↦
      of_not_not fun hne ↦ h (accepts_dia_iff.2 ((dia_ne_false_iff hw).1 hne)))

/-- Theorem 1: under a credence that gives the context probability one, *if φ, must ψ* is at most
as probable as *if φ, ψ*. -/
theorem prob_cond_box_le [IsProbabilityMeasure μ] (hμ : μ s = 1) :
    prob μ (φ.cond ψ.box s) ≤ prob μ (φ.cond ψ s) := by
  by_cases hn : μ (negExt (φ.cond ψ s)) = 0
  · rw [prob_eq_one_of_measure_negExt_eq_zero hn]; exact prob_le_one
  · obtain ⟨w₀, h₀, hF⟩ : ∃ w₀ ∈ s, φ.cond ψ s w₀ = .false := by
      by_contra hc
      exact hn (measure_mono_null (show negExt (φ.cond ψ s) ⊆ sᶜ from
        fun w hw hs ↦ hc ⟨w, hs, hw⟩) (measure_compl_eq_zero hμ))
    have hL : prob μ (φ.cond ψ.box s) = 0 := prob_eq_zero
      (measure_mono_null (show posExt (φ.cond ψ.box s) ⊆ sᶜ from
        fun w hw hs ↦ cond_box_ne_true h₀ hF hs hw) (measure_compl_eq_zero hμ))
      fun h0 ↦ hn (measure_mono_null (show negExt (φ.cond ψ s) ⊆ (gapExt (φ.cond ψ.box s))ᶜ from
        fun w hw ↦ negExt_subset_compl_gapExt _ (cond_box_eq_false hw)) h0)
    rw [hL]; exact zero_le

-- Theorem 1
theorem prob_cond_box_eq_prob_box_cond [IsProbabilityMeasure μ] (hμ : μ s = 1)
    (hreg : ∀ w ∈ s, μ {w} ≠ 0) :
    prob μ (φ.cond ψ.box s) = prob μ ((φ.cond ψ).box s) := by
  by_cases h : Accepts s (φ.cond ψ)
  · rw [prob_eq_one_of_accepts hμ (accepts_cond_box_iff.2 h),
      prob_eq_one_of_accepts hμ (accepts_box_cond_iff.2 h)]
  · obtain ⟨w₀, h₀, hF⟩ : ∃ w₀ ∈ s, φ.cond ψ s w₀ = .false := by
      by_contra hc; exact h fun w hw hf ↦ hc ⟨w, hw, hf⟩
    have hR : prob μ ((φ.cond ψ).box s) = 0 := prob_eq_zero_of_forall_eq_false hμ fun w hw ↦
      of_not_not fun hne ↦ h ((box_ne_false_iff hw).1 hne)
    have hL : prob μ (φ.cond ψ.box s) = 0 := prob_eq_zero
      (measure_mono_null (show posExt (φ.cond ψ.box s) ⊆ sᶜ from
        fun w hw hs ↦ cond_box_ne_true h₀ hF hs hw) (measure_compl_eq_zero hμ))
      fun h0 ↦ hreg w₀ h₀ (measure_mono_null (show {w₀} ⊆ (gapExt (φ.cond ψ.box s))ᶜ from
        Set.singleton_subset_iff.2 (negExt_subset_compl_gapExt _ (cond_box_eq_false hF))) h0)
    rw [hL, hR]

-- Adams's Thesis
theorem prob_cond_ofSet (hp : μ p ≠ 0) :
    prob μ ((ofSet p).cond (ofSet q) s) = μ[q | p] := by
  classical
  have h : (ofSet p).cond (ofSet q) s = condEvent (· ∈ p) (· ∈ q) := funext fun w ↦ by
    rw [(contextFree_ofSet p).cond_apply (contextFree_ofSet q)]
    simp only [ofSet, condEvent, ← condAssert_k3, condAssert_ofProp]
  rw [h, prob_condEvent .of_discrete hp]

-- (20), (21)
theorem prob_die :
    prob (uniformOn (Set.univ : Set (Fin 6)))
        ((ofSet Set.univ).cond (ofSet {i | i ≠ 0}) Set.univ) = 5 / 6 ∧
      prob (uniformOn (Set.univ : Set (Fin 6)))
        ((ofSet Set.univ).cond (ofSet {i | i ≠ 0}).box Set.univ) = 0 := by
  refine ⟨?_, ?_⟩
  · have hc : (Finset.univ.filter fun i : Fin 6 ↦ i ≠ 0).card = 5 := by decide
    rw [prob_cond_ofSet (by rw [measure_univ]; exact one_ne_zero), cond_univ, ← Finset.coe_univ,
      uniformOn_finset_setOf, hc, Finset.card_univ, Fintype.card_fin]
    norm_num
  · have hu : (ofSet (Set.univ : Set (Fin 6))).update Set.univ = Set.univ := by
      rw [(contextFree_ofSet _).update_eq_restrict, restrict_ofSet, Set.inter_self]
    refine prob_eq_zero_of_forall_eq_false measure_univ fun w _ ↦ ?_
    rw [cond_apply (Set.mem_univ w), hu, ite_eq_left (Set.mem_univ w), box_eq_false_iff,
      ctx_of_mem (Set.mem_univ w)]
    exact ⟨0, trivial, by simp [ofSet]⟩

end Probability

/-! ### Two worlds -/

-- The converse of Fact 3 fails.
theorem cond_ne_cond_box :
    (ofSet Set.univ).cond (ofSet {Bool.true}) Set.univ Bool.true = .true ∧
      (ofSet Set.univ).cond (ofSet {Bool.true}).box Set.univ Bool.true = .false := by
  have hu : (ofSet (Set.univ : Set Bool)).update Set.univ = Set.univ := by
    rw [(contextFree_ofSet _).update_eq_restrict, restrict_ofSet, Set.inter_self]
  have hc : ctx (Set.univ : Set Bool) Bool.true = Set.univ := ctx_of_mem trivial
  have hm : Bool.true ∈ (ofSet (Set.univ : Set Bool)).update (ctx Set.univ Bool.true) := by
    rw [hc, hu]; trivial
  refine ⟨?_, ?_⟩
  · rw [cond_of_mem hm]; simp [ofSet]
  · rw [cond_of_mem hm, hc, hu, box_eq_false_iff, hc]
    exact ⟨Bool.false, trivial, by simp [ofSet]⟩

-- Import-export fails for the antecedents *might p* and *not p*.
theorem cond_cond_ne_cond_conj :
    (ofSet {Bool.true}).dia.cond ((ofSet {Bool.true})ᶜ.cond (ofSet Set.univ)) Set.univ
        Bool.false = .true ∧
      ((ofSet {Bool.true}).dia.conj (ofSet {Bool.true})ᶜ).cond (ofSet Set.univ) Set.univ
        Bool.false = .undefined := by
  have hc : ctx (Set.univ : Set Bool) Bool.false = Set.univ := ctx_of_mem trivial
  have hu : (ofSet {Bool.true}).dia.update Set.univ = Set.univ := by
    rw [update_dia]; exact ite_eq_left (.inl ⟨Bool.true, trivial, by simp [ofSet]⟩)
  have hm : Bool.false ∈ (ofSet {Bool.true}).dia.update (ctx Set.univ Bool.false) := by
    rw [hc, hu]; trivial
  have hn : Bool.false ∉
      ((ofSet {Bool.true}).dia.conj (ofSet {Bool.true})ᶜ).update (ctx Set.univ Bool.false) := by
    rw [update_dia_conj_compl]; exact id
  refine ⟨?_, cond_of_notMem hn⟩
  rw [cond_of_mem hm, (contextFree_ofSet _).compl.cond_apply (contextFree_ofSet _)]
  simp [ofSet]

end Sentence

end EgreRossiSprenger2026b
