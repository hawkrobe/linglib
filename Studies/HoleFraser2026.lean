module

public import Linglib.Semantics.Aspect.Telicity
public import Linglib.Semantics.ArgumentStructure.LevinClass.Properties
public import Linglib.Syntax.Cartography.Clause
public import Studies.TonhauserEtAl2013
public import Linglib.Data.Examples.HoleFraser2026
public import Mathlib.Data.Set.Card
public import Linglib.Data.Examples.Readers
public import Linglib.Semantics.Presupposition.Basic

/-!
# Hole and Fraser (2026): Syntax and semantics of the *swarm* alternation

In the non-base alternant of the *swarm* alternation, *the garden is swarming with bees*, a
pluractional swarming causes a state of the garden's inside being with bees, the garden being the
landmark of the swarming and binding the variable of the inside (69). The pluractional head (66)
asks for more atomic subevents than a contextual threshold, so the alternant is quasi-homogeneous,
true of every part of its events with enough atomic subevents and of no atom, and atelic, as the
*in* and *for* adverbials of (14) show. Locatum abundance is asserted and denied by a plain *no*,
while the alternant's scalarity and mirativity (71) are not at issue. Granting that they project,
their judgments in neutral contexts and in belief reports put them in the class of projective
content with obligatory local effect and no strong contextual felicity constraint. The sentence
of an alternant is the proposition of (70) under the heads the alternant projects, of which the
scalarity head (71a) leaves it defined where its intensity is above the upper threshold of
normalcy and the mirative head (71b) where it is found remarkable. The non-base sentence
presupposes a high degree, so modifiers that ask for one need no licensing context, (27),
(30)–(32), (35), and *even* under negation, which presupposes a low one, leaves it nowhere
defined, (38)–(40). The spine of a gerund is the hierarchy up to the highest projected head, so a
non-base gerund reaches mirativity where a base one stops at tense, and the adverbs only the
former admits are those of the heads in between (§4). Levin's class pages attest the alternation
for six of the seven verb classes of (11) and star it for the verbs of modes of being involving
motion, which her list of alternating verbs includes.

## Implementation notes

* (66) counts the atomic proper parts of an event, here its atomic parts, the same above a
  threshold of one. Quasi-homogeneity takes the swarming to be quasi-homogeneous, the states of
  central coincidence (64) and the landmark relation to be divisive, and the parts of a causing
  event to cause parts of its state, as hypotheses; *with* is where the paper places homogeneity.
* (70) abstracts away from tense, and the heads of Cinque's hierarchy leave the proposition as it
  is. (69) entails locatum abundance through the threshold of (66). The paper gives no semantics
  for the replies: a plain denial is taken to say that the sentence is false, and *Hey, wait a
  minute* to reject something the sentence presupposes.
* *even* under negation is the paper's (36), a presupposition of a value below a low threshold,
  and not a comparison of likelihood with the focus alternatives.
* Tonhauser, Beaver, Roberts and Simons classify projective contents, and the paper does not test
  projection, so the class is this file's inference. The contexts of (30)–(32), a normal count,
  are neutral about an unusually high one, and the sentences are read without *nur so*; (50a)'s
  "isn't a big deal" bears on remarkableness as much as on amount.
* Mirativity is just below Cinque's evaluative mood, the paper's "probably right below", and
  scalarity just above his past tense (§4.1); "continuative aspect I" is his continuative. Cinque
  pairs *surprisingly* with the evaluative mood, so (52)–(53) split his class. Future tense,
  irrealis mood and the alethic modals are below past tense, so *then*, *perhaps*, *possibly* and
  *necessarily* are predicted good in both gerunds, and evidential adverbs in the non-base one
  alone.

## TODO

* The *consider* test (25) as the discretionariness that `Studies/Coppock2018.lean` asks of
  *consider*, and the non-atomic locatum of (12) from central coincidence in a spatial model.

## References

* [hole-fraser-2026]
* [cinque-1999]
* [tonhauser-beaver-roberts-simons-2013]
* [krifka-1998]
* [levin-1993]
-/

@[expose] public section

namespace HoleFraser2026

open Examples (Alternant Content Response)

open Mereology Aspect

/-! ### The non-base alternant, §5.2 -/

section Events

variable {E S L Y : Type*} [PartialOrder E] [OrderBot E]

/-- The pluractional head (66): the events of `f` with more than `θ` atomic parts. -/
def pluract (θ : ℕ∞) (f : E → Prop) (e : E) : Prop := f e ∧ θ < (atomsBelow e).encard

/-- The non-base alternant (69): a pluractional swarming that causes a state of the landmark's
inside and the locatum `y` being centrally coincident (64), the landmark `g`. -/
def nonBase (θ : ℕ∞) (swarm : E → Prop) (cause : S → E → Prop) (coincident : L → Y → S → Prop)
    (landmark : L → E → Prop) (g : L) (y : Y) (e : E) : Prop :=
  pluract θ swarm e ∧ (∃ s, coincident g y s ∧ cause s e) ∧ landmark g e

/-- A predicate is quasi-homogeneous (§3.2.2) when it is true of every part of its events with
more than `θ` atomic parts. -/
def IsQuasiHomogeneous (θ : ℕ∞) (P : E → Prop) : Prop :=
  ∀ ⦃e e'⦄, P e → e' ≤ e → θ < (atomsBelow e').encard → P e'

variable {θ : ℕ∞} {swarm : E → Prop} {cause : S → E → Prop} {coincident : L → Y → S → Prop}
  {landmark : L → E → Prop} {g : L} {y : Y}

theorem not_nonBase_of_atom (hθ : 1 ≤ θ) {e : E} (he : IsAtom e) :
    ¬ nonBase θ swarm cause coincident landmark g y e := by
  rintro ⟨⟨-, h⟩, -⟩
  rw [atomsBelow_of_isAtom he, Set.encard_singleton] at h
  exact (hθ.trans_lt h).false

theorem exists_pluract_of_exists_nonBase {W : Type*} {occurs : W → E → Prop} {w : W}
    (h : ∃ e, occurs w e ∧ nonBase θ swarm cause coincident landmark g y e) :
    ∃ e, occurs w e ∧ pluract θ swarm e :=
  let ⟨e, ho, he⟩ := h; ⟨e, ho, he.1⟩

theorem isQuasiHomogeneous_nonBase [Preorder S] (hs : IsQuasiHomogeneous θ swarm)
    (hw : DIV {s | coincident g y s}) (hc : ∀ ⦃s e e'⦄, cause s e → e' ≤ e → ∃ s' ≤ s, cause s' e')
    (hl : DIV {e | landmark g e}) :
    IsQuasiHomogeneous θ (nonBase θ swarm cause coincident landmark g y) := by
  rintro e e' ⟨⟨hse, -⟩, ⟨s, hws, hcs⟩, hle⟩ h h'
  obtain ⟨s', hs', hcs'⟩ := hc hcs h
  exact ⟨⟨hs hse h h', h'⟩, ⟨s', hw hs' hws, hcs'⟩, hl h hle⟩

theorem IsQuasiHomogeneous.not_isTelic {precedes : E → E → Prop} [IsStrictOrder E precedes]
    {P : E → Prop}
    (hP : IsQuasiHomogeneous θ P) {e e' e'' : E} (he : P e) (h' : e' ≤ e)
    (hθ : θ < (atomsBelow e').encard) (h'' : e'' ≤ e) (hp : precedes e' e'') :
    ¬ IsTelic precedes {e | P e} :=
  not_isTelic_of_precedes he (hP he h' hθ) h' h'' hp

/-- (14), (21): the non-base alternant is atelic, by its quasi-homogeneity (§3.2.2). -/
theorem not_isTelic_nonBase [Preorder S] {precedes : E → E → Prop} [IsStrictOrder E precedes]
    (hs : IsQuasiHomogeneous θ swarm) (hw : DIV {s | coincident g y s})
    (hc : ∀ ⦃s e e'⦄, cause s e → e' ≤ e → ∃ s' ≤ s, cause s' e') (hl : DIV {e | landmark g e})
    {e e' e'' : E} (he : nonBase θ swarm cause coincident landmark g y e) (h' : e' ≤ e)
    (hθ : θ < (atomsBelow e').encard) (h'' : e'' ≤ e) (hp : precedes e' e'') :
    ¬ IsTelic precedes {e | nonBase θ swarm cause coincident landmark g y e} :=
  (isQuasiHomogeneous_nonBase hs hw hc hl).not_isTelic he h' hθ h'' hp

end Events

theorem exists_nonBase_atom :
    ∃ y e : Finset ℕ, IsAtom y ∧ nonBase 1 (fun _ ↦ True) (fun (_ : Unit) _ ↦ True)
      (fun (_ : Unit) _ _ ↦ True) (fun _ _ ↦ True) () y e := by
  refine ⟨{0}, {0, 1}, (Finset.isAtom_singleton 0), ⟨trivial, ?_⟩,
    ⟨(), trivial, trivial⟩, trivial⟩
  rw [atomsBelow_finset, (Finset.singleton_injective.injOn).encard_image]
  simp [Set.encard_pair]

/-! ### The size of a gerund, §4 -/

/-- The heads of the paper's hierarchy: Cinque's, a mirative head and a scalarity head. -/
inductive Head
  | cinque (h : Cartography.Head)
  | mirative
  | scalarity
  deriving DecidableEq

open Head

/-- The paper's hierarchy, from the lowest head to the highest: Cinque's, with scalarity just
above his past tense and mirativity just below his evaluative mood. -/
def hierarchy : Spine Head :=
  ((Cartography.Head.hierarchy.below .modEpistemic).map cinque).append
    [scalarity, cinque .modEpistemic, cinque .moodEvidential, mirative, cinque .moodEvaluative,
      cinque .moodSpeechAct]

theorem map_cinque_sublist_hierarchy :
    (Cartography.Head.hierarchy.map cinque).heads.Sublist hierarchy.heads := by
  decide +kernel

/-- The heads an alternant projects above its verb phrase: tense, and the scalarity and mirativity
of the non-base alternant (§4.1). -/
def projected : Alternant → List Head
  | .base => [cinque .tPast]
  | .nonBase => [cinque .tPast, scalarity, mirative]

/-- The spine of a gerund, the hierarchy up to the highest head the alternant projects (§4.1). -/
def gerund (a : Alternant) : Spine Head :=
  hierarchy.take (((projected a).map fun h ↦ hierarchy.height h + 1).foldr max 0)

theorem gerund_base : gerund .base = hierarchy.below scalarity := by decide +kernel

theorem gerund_nonBase : gerund .nonBase = hierarchy.below (cinque .moodEvaluative) := by
  decide +kernel

theorem filter_notMem_gerund_base : (gerund .nonBase).heads.filter (· ∉ gerund .base) =
    [scalarity, cinque .modEpistemic, cinque .moodEvidential, mirative] := by
  decide +kernel

/-- The head of a projection the paper names. -/
def Examples.Projection.head : Examples.Projection → Head
  | .speechAct => cinque .moodSpeechAct
  | .evaluation => cinque .moodEvaluative
  | .mirativity => mirative
  | .epistemicModality => cinque .modEpistemic
  | .scalarEvaluation => scalarity
  | .deicticTense => cinque .tPast
  | .habitualAspect => cinque .aspHabitual
  | .continuativeAspectI => cinque .aspContinuative
  | .durativeAspect => cinque .aspDurative
  | .prospectiveAspect => cinque .aspProspective

/-- An adverb is good in a gerund exactly when its head is on the gerund's spine, (51)–(60). -/
theorem gerund_rows : ∀ d ∈ Examples.all, ∀ a ∈ Examples.alternant d,
    ∀ p ∈ Examples.projection d, (d.judgment = .acceptable ↔ p.head ∈ gerund a) := by
  decide +kernel

/-! ### The sentence, (70)–(71), and its diagnostics, §3 -/

open TonhauserEtAl2013 Trivalent

section Sentence

variable {W α : Type*} [Preorder α] [DecidableLT α] (v : W → α) (lo hi : α) (A M : W → Prop)
  [DecidablePred M] (p : Alternant → W → Prop) [∀ a, DecidablePred (p a)]

/-- What a head does to a proposition: the scalarity head (71a) leaves it defined where the
intensity `v` is above the upper threshold of normalcy `hi`, and the mirative head (71b) where
the mirativity condition `M` holds. -/
def Head.denote : Head → (W → Trivalent) → W → Trivalent
  | .scalarity => Trivalent.restrict fun w ↦ hi < v w
  | .mirative => Trivalent.restrict M
  | .cinque _ => id

/-- The sentence of an alternant: the proposition `p` of (70) under the heads the alternant
projects. -/
def sentence (a : Alternant) : W → Trivalent :=
  (projected a).foldl (fun φ h ↦ h.denote v hi M φ) fun w ↦ ofProp (p a w)

theorem sentence_base : sentence v hi M p .base = fun w ↦ ofProp (p .base w) := rfl

theorem sentence_nonBase : sentence v hi M p .nonBase =
    Trivalent.restrict M (Trivalent.restrict (fun w ↦ hi < v w) fun w ↦ ofProp (p .nonBase w)) :=
  rfl

/-- The proposition a content of the alternant is, `A` that of locatum abundance. -/
def Examples.Content.prop : Content → W → Prop
  | .abundance => A
  | .scalarity => fun w ↦ hi < v w
  | .mirativity => M

/-- A reply that rejects the content `c` of a sentence: a plain denial is coherent when the
sentence can be false where `c` fails, and *Hey, wait a minute* when the sentence presupposes
`c`. -/
def Examples.Response.Coherent (φ : W → Trivalent) (c : W → Prop) : Response → Prop
  | .denial => ∃ w, φ w = .false ∧ ¬ c w
  | .waitAMinute => (gapExt φ)ᶜ ⊆ {w | c w}

variable {v lo hi A M p}

theorem coherent_iff (hp : ∀ w, p .nonBase w → A w) (h : ∃ w, hi < v w ∧ M w ∧ ¬ A w)
    (r : Response) (c : Content) :
    r.Coherent (sentence v hi M p .nonBase) (c.prop v hi A M) ↔
      (r = .denial ↔ c = .abundance) := by
  obtain ⟨w, hS, hM, hA⟩ := h
  cases r <;> cases c <;> simp only [Response.Coherent, Content.prop, sentence_nonBase,
    restrict_eq_false_iff, gapExt_restrict, Set.compl_union, reduceCtorEq]
  · simpa using ⟨w, ⟨hM, hS, fun h ↦ hA (hp w h)⟩, hA⟩
  · simpa using fun _ _ hS _ ↦ hS
  · simpa using fun _ hM _ _ ↦ hM
  · simpa [Set.subset_def] using ⟨w, hM, hS, hA⟩
  · simp [Set.subset_def]
  · simp [Set.subset_def]

/-- A plain *no* denies locatum abundance, which the sentence entails, and not scalarity or
mirativity, which it presupposes; *Hey, wait a minute* rejects those two, (17)–(19), (45)–(47). -/
theorem denial_rows (hp : ∀ w, p .nonBase w → A w) (h : ∃ w, hi < v w ∧ M w ∧ ¬ A w) :
    ∀ d ∈ Examples.all, ∀ r ∈ Examples.response d, ∀ c ∈ Examples.content d,
      (d.judgment = .acceptable ↔
        r.Coherent (sentence v hi M p .nonBase) (c.prop v hi A M)) := by
  have key : ∀ d ∈ Examples.all, ∀ r ∈ Examples.response d, ∀ c ∈ Examples.content d,
      (d.judgment = .acceptable ↔ (r = .denial ↔ c = .abundance)) := by
    decide +kernel
  simpa only [coherent_iff hp h] using key

theorem compl_gapExt_sentence_subset_iff (h : ∃ w, ¬ hi < v w) (a : Alternant) :
    (gapExt (sentence v hi M p a))ᶜ ⊆ {w | hi < v w} ↔ a = .nonBase := by
  obtain ⟨w, hw⟩ := h
  cases a
  · simpa [sentence_base, Set.subset_def] using ⟨w, hw⟩
  · simp [sentence_nonBase, Set.subset_def]

/-- A modifier that asks for an unusually high degree is good without a licensing context exactly
with the non-base alternant, whose sentence presupposes one, (27), (30)–(32), (35). -/
theorem modifier_rows (h : ∃ w, ¬ hi < v w) :
    ∀ d ∈ Examples.all, Examples.modifier d ≠ none → ∀ a ∈ Examples.alternant d,
      (d.judgment = .acceptable ↔ (gapExt (sentence v hi M p a))ᶜ ⊆ {w | hi < v w}) := by
  have key : ∀ d ∈ Examples.all, Examples.modifier d ≠ none → ∀ a ∈ Examples.alternant d,
      (d.judgment = .acceptable ↔ a = .nonBase) := by
    decide +kernel
  simpa only [compl_gapExt_sentence_subset_iff h] using key

theorem compl_gapExt_restrict_sentence_nonempty_iff (h : lo ≤ hi) (hv : ∃ w, v w < lo)
    (a : Alternant) :
    (gapExt (Trivalent.restrict (fun w ↦ v w < lo) (sentence v hi M p a)))ᶜ.Nonempty ↔
      a = .base := by
  obtain ⟨w, hw⟩ := hv
  cases a
  · simpa [sentence_base, Set.Nonempty] using ⟨w, hw⟩
  · simpa [sentence_nonBase, Set.Nonempty] using
      fun w hlo _ hhi ↦ lt_irrefl _ ((hlo.trans_le h).trans hhi)

-- (36), (38)–(40)
theorem even_rows (h : lo ≤ hi) (hv : ∃ w, v w < lo) :
    ∀ d ∈ Examples.all, d.feature? "diagnostic" = some "not even" → ∀ a ∈ Examples.alternant d,
      (d.judgment = .acceptable ↔
        (gapExt (Trivalent.restrict (fun w ↦ v w < lo) (sentence v hi M p a)))ᶜ.Nonempty) := by
  have key : ∀ d ∈ Examples.all, d.feature? "diagnostic" = some "not even" →
      ∀ a ∈ Examples.alternant d, (d.judgment = .acceptable ↔ a = .base) := by
    decide +kernel
  simpa only [compl_gapExt_restrict_sentence_nonempty_iff h hv] using key

theorem not_subset_compl_of_image_subset {R : SetRel W W} {m c : Set W}
    (hR : ∀ w, (R.image {w}).Nonempty) (hm : ∀ w ∉ m, R.image {w} ⊆ mᶜ) (hc : c.Nonempty)
    (hloc : R.image c ⊆ m) : ¬ c ⊆ mᶜ := by
  intro hcm
  obtain ⟨w, hw⟩ := hc
  obtain ⟨v, hv⟩ := hR w
  exact hm w (hcm hw) hv (hloc (SetRel.image_mono (Set.singleton_subset_iff.2 hw) hv))

theorem not_subset_of_image_subset_compl_gapExt {R : SetRel W W} {c : Set W}
    (hR : ∀ w, (R.image {w}).Nonempty) (hm : ∀ w, ¬ M w → R.image {w} ⊆ {v | ¬ M v})
    (hc : c.Nonempty) (hloc : R.image c ⊆ (gapExt (sentence v hi M p .nonBase))ᶜ) :
    ¬ c ⊆ {w | ¬ M w} :=
  not_subset_compl_of_image_subset (m := {w | M w}) hR hm hc fun w hw ↦ by
    have := hloc hw
    simp only [sentence_nonBase, Set.mem_compl_iff, mem_gapExt, restrict_eq_undefined_iff,
      not_or, not_not] at this
    exact this.1

end Sentence

theorem exists_speaker_consistent :
    ∃ (R : SetRel Bool Bool) (speaker holder c : Set Bool), (∀ w, (R.image {w}).Nonempty) ∧
      (∀ w ∉ holder, R.image {w} ⊆ holderᶜ) ∧ c.Nonempty ∧ R.image c ⊆ speaker ∧ c ⊆ holderᶜ :=
  ⟨SetRel.id, .univ, ∅, .univ, fun w ↦ ⟨w, by simp⟩, fun _ _ _ _ h ↦ h, ⟨true, trivial⟩,
    Set.subset_univ _, fun _ _ h ↦ h⟩

/-- The diagnostic a row answers: an unembedded sentence in a context neutral about the content,
or a belief report whose holder's state denies it. -/
def testOf (d : Datum) :
    Option (Option TonhauserEtAl2013.Examples.Context × Option TonhauserEtAl2013.Examples.Holder) :=
  (d.parse? "diagnostic" [("nur so", (some .neutral, none))]).orElse
    fun _ ↦ d.parse? "holder" [("negative", (none, some .negative))]

/-- Of the classes of projective content, the judgments of the non-base rows fit exactly the one
with obligatory local effect and no strong contextual felicity constraint. -/
theorem nonBase_class_eq_C (k : TonhauserEtAl2013.Examples.ProjectiveClass) :
    (∀ d ∈ Examples.all, Examples.alternant d = some .nonBase → ∀ t ∈ testOf d,
      (d.judgment = .acceptable ↔ ¬ k.Excludes t.1 t.2)) ↔ k = .c := by
  revert k
  decide +kernel

/-! ### The participating verb classes, §2 -/

open ArgumentStructure

/-- The verb classes of (11). -/
def participatingClasses : List LevinClass :=
  [.lightEmission, .soundEmission, .substanceEmission, .soundExistence, .entitySpecificModeOfBeing,
    .modeOfBeingInvolvingMotion, .swarm]

theorem participates_swarm_iff :
    ∀ c ∈ participatingClasses, c.Participates .swarm ↔ c ≠ .modeOfBeingInvolvingMotion := by
  decide +kernel

theorem modeOfBeingInvolvingMotion_stars_swarm :
    LevinClass.modeOfBeingInvolvingMotion.Stars .swarm := by
  decide

end HoleFraser2026
