module

public import Linglib.Semantics.Aspect.Viewpoint.Basic
public import Linglib.Semantics.Modality.ConversationalBackground.Necessity
public import Linglib.Semantics.Mereology.Basic
public import Linglib.Data.Examples.Ferreira2016
public import Linglib.Data.Examples.Readers

/-!
# Ferreira (2016): The semantic ingredients of imperfectivity

Many languages express progressive and habitual readings with one imperfective form, as the
Italian *Gianni fumava* 'Gianni was smoking / used to smoke'. Ferreira derives both readings from
one operator built from three ingredients. The temporal ingredient is ongoingness: the reference
interval lies within the run time of an event. The modal ingredient is Portner's: the event exists
in every best world of a circumstantial modal base for the event description at the reference
interval, ranked by an ordering source of propositions that the eventuality is not interrupted.
The mereological ingredient is a number parameter: the singular operator keeps the minimal events
of the description, and the plural operator its sums of non-overlapping events, so that the
progressive is about a single ongoing event and the habitual about an ongoing plurality. The
operator is the modal imperfective of the event semantics, `Aspect.imperfective`, over Portner's
best worlds, applied to the description refined for number.

So *John was crossing the street* is true when a bus stops him, but *John was crossing the
Atlantic* is false of an ordinary swimmer, and *John plays soccer* is true of a regular player
until an accident leaves him unable to move his legs; these scenarios [decide the paper's
judgments](##truthValue_rows). A singular event of a description is never a plural one
(`sg_disjoint_pl`). Statives have no minimal elements, so their imperfectives [cannot be
progressive](##not_IMP_atomize_of_nonatomic), which is why imperfective statives pattern with
habituals. Over a modal base that admits only the actual world, the operator is [Kratzer's
extensional imperfective](##IMP_eq_unbounded_of_isTotallyRealistic), the reference interval within
the run time of an actual event.

## Implementation notes

* The number parameter is an operator on predicates of events: the singular is
  `Mereology.atomize`, the minimal elements, and the plural is `PL`, (12).
* The modal base and ordering source are `Modality.ConversationalBackground`s projected from the
  description and the reference interval, as in (53), and the progressive's event-relative form is
  `Aspect.InProgress`.
* Ongoingness is inclusion, `i ⊆ τ(e)`, the relation of `Aspect.imperfective`; over the world of
  evaluation alone it is Kratzer's extensional `Aspect.unbounded` (`Aspect.imperfective_id`).
* The run time of a sum is the convex hull of the run times of its parts, so Ferreira's inclusion
  of an interval in a plural interval (31) is inclusion in the hull, and (33) holds. The habitual
  scenario takes its events to be sets of games ordered by inclusion.

## TODO

* The boundedness presuppositions (105) and (109), adverbs of quantification (§2.4), the
  temporal convexity of statives (96)–(98), and counterfactuals (§3) are not formalized.

## References

* [ferreira-2016]
* [portner-1998]
* [kratzer-1998]
* [kratzer-1991]
-/

@[expose] public section

open scoped PremiseOrdering

namespace Ferreira2016

open Modality Event Mereology

/-! ### The mereological ingredients -/

section Number

variable {E : Type*} [SemilatticeSup E] [OrderBot E] {P : Set E} {e : E}

/-- `PL` (12): the sums in `P` of pairwise non-overlapping proper parts that are also in `P`. -/
def PL (P : Set E) : Set E :=
  {e | e ∈ P ∧ ∃ s : Finset E, ∃ hs : s.Nonempty, (∀ x ∈ s, x < e ∧ x ∈ P) ∧
    (s : Set E).Pairwise (fun x y ↦ Disjoint x y) ∧ s.sup' hs id = e}

/-- No singular event of a description is a plural one. -/
theorem sg_disjoint_pl : Disjoint (atomize P) (PL P) := by
  rw [Set.disjoint_left]
  rintro e hmin ⟨-, s, ⟨x, hx⟩, hs, -⟩
  exact (hs x hx).1.not_ge (hmin.2 (hs x hx).2 (hs x hx).1.le)

end Number

/-! ### The imperfective (111) -/

section Imp

variable {E W T : Type*} [LinearOrder T] {τ : E → NonemptyInterval T}

/-- `IMP` (111), with Portner's `BEST` (52), (53): in every best world of the circumstantial base
for the description `P` at the reference interval, ranked by the ordering source, the reference
interval lies within the run time of an event of type `N (P v)`. -/
def IMP (τ : E → NonemptyInterval T) (N : Set E → Set E)
    (circ ord : (W → E → Prop) → NonemptyInterval T → ConversationalBackground W) (P : W → E → Prop)
        :
    W → NonemptyInterval T → Prop :=
  Aspect.imperfective τ (fun t ↦ {p | p.2 ∈ (circ P t).bestWorlds (ord P t) p.1})
    fun v ↦ (· ∈ N {e | P v e})

variable {N : Set E → Set E} {circ ord : (W → E → Prop) → NonemptyInterval T →
    ConversationalBackground W}
  {P : W → E → Prop} {w : W} {t : NonemptyInterval T}

theorem IMP_iff : IMP τ N circ ord P w t ↔
    ∀ v ∈ (circ P t).bestWorlds (ord P t) w, ∃ e, t ≤ τ e ∧ e ∈ N {e | P v e} :=
  Aspect.imperfective_iff

/-- Over a modal base that admits only the world of evaluation, the imperfective is Kratzer's
extensional one: the reference interval lies within the run time of an actual event. -/
theorem IMP_eq_unbounded_of_isTotallyRealistic (h : ∀ P t, (circ P t).IsTotallyRealistic) :
    IMP τ N circ ord P w = Aspect.unbounded τ (· ∈ N {e | P w e}) := by
  ext t
  rw [IMP_iff, (h P t).bestWorlds_eq_singleton (ord P t) w, Aspect.unbounded_iff]
  simp

/-- A non-atomic description, every event of which has a proper part of the same description, as
statives are (94), has no progressive imperfective wherever the modal base has a best world. -/
theorem not_IMP_atomize_of_nonatomic [PartialOrder E] (hP : ∀ v e, P v e → ∃ e' < e, P v e')
    (hne : ((circ P t).bestWorlds (ord P t) w).Nonempty) : ¬ IMP τ atomize circ ord P w t := by
  intro h
  obtain ⟨v, hv⟩ := hne
  obtain ⟨e, -, hmin⟩ := IMP_iff.1 h v hv
  obtain ⟨e', hlt, he'⟩ := hP v e hmin.1
  exact hlt.not_ge (hmin.2 he' hlt.le)

end Imp

/-! ### Progressives (45), (46)

Events are intervals of natural numbers. John's crossing so far ends at time `1`; a complete
crossing is the interval `[0, 3]`. -/

/-- The complete crossing. -/
def crossing : NonemptyInterval ℕ := ⟨(0, 3), by decide⟩

/-- The reference interval, while John is still crossing. -/
def now : NonemptyInterval ℕ := ⟨(1, 1), le_rfl⟩

theorem now_le_crossing : now ≤ crossing := NonemptyInterval.le_def.2 ⟨by decide, by decide⟩

/-- The worlds of the crossing scenarios: in `crosses` John gets across, in `stopped` he does
not. -/
inductive Crossing
  | crosses
  | stopped
  deriving DecidableEq, Fintype

/-- *John cross the street* (or *the Atlantic*): a complete crossing in the world where he gets
across. -/
def cross (v : Crossing) (e : NonemptyInterval ℕ) : Prop := v = .crosses ∧ e = crossing

theorem atomize_cross : crossing ∈ atomize {e | cross .crosses e} :=
  ⟨⟨rfl, rfl⟩, fun _ ⟨_, hy⟩ _ ↦ hy ▸ le_rfl⟩

/-- The street (45): the facts about John and the street exclude neither world, and the ordering
source prefers the world where nothing interrupts him. -/
def streetBase : (Crossing → NonemptyInterval ℕ → Prop) → NonemptyInterval ℕ →
    ConversationalBackground Crossing :=
  fun _ _ _ ↦ ∅

/-- `NI`: John is not interrupted. -/
def notInterrupted : (Crossing → NonemptyInterval ℕ → Prop) → NonemptyInterval ℕ →
    ConversationalBackground Crossing :=
  fun _ _ _ ↦ {{.stopped}ᶜ}

/-- The Atlantic (46): the facts about John and the ocean exclude his getting across. -/
def atlanticBase : (Crossing → NonemptyInterval ℕ → Prop) → NonemptyInterval ℕ →
    ConversationalBackground Crossing :=
  fun _ _ _ ↦ {{.crosses}ᶜ}

theorem IMP_street : IMP id atomize streetBase notInterrupted cross .stopped now := by
  rw [IMP_iff]
  intro v hv
  have hacc : v ∈ ConversationalBackground.accessibleWorlds
      (streetBase cross now ⊔ notInterrupted cross now) .stopped := by
    rw [← ConversationalBackground.bestWorlds_eq_accessibleWorlds_sup ⟨.crosses, by
      simp [ConversationalBackground.accessibleWorlds_sup, streetBase, notInterrupted]⟩]
    exact hv
  obtain rfl : v = .crosses := by
    cases v
    · rfl
    · simp [ConversationalBackground.accessibleWorlds_sup, streetBase, notInterrupted] at hacc
  exact ⟨crossing, now_le_crossing, atomize_cross⟩

theorem not_IMP_atlantic : ¬ IMP id atomize atlanticBase notInterrupted cross .stopped now := by
  rw [IMP_iff]
  intro h
  have hbest : Crossing.stopped ∈ (atlanticBase cross now).bestWorlds (notInterrupted cross now)
      .stopped := by
    refine ConversationalBackground.mem_bestWorlds.2 ⟨by simp [atlanticBase], fun v hv _ ↦ ?_⟩
    have : v = .stopped := by cases v <;> simp_all [atlanticBase]
    exact this ▸ (≤[_]).le_refl _
  obtain ⟨e, -, he⟩ := h _ hbest
  exact absurd he.1.1 (by decide)

/-! ### Habituals (54)

The events are sets of games, ordered by inclusion, and a set of games runs from its first to its
last game. In `plays` John plays at times `0`, `2`, `4` and `6`; in `accident` he cannot move his
legs after time `2`. The sentence is uttered at time `3`. -/

/-- The run time of a set of games, from its first game to its last. -/
def hull (s : Finset ℕ) : NonemptyInterval ℕ :=
  if h : s.Nonempty then ⟨(s.min' h, s.max' h), Finset.min'_le_max' _ h⟩ else ⟨(0, 0), le_rfl⟩

/-- The worlds of the soccer scenario. -/
inductive Soccer
  | plays
  | accident
  deriving DecidableEq, Fintype

/-- The games John plays in a world. -/
def played : Soccer → Finset ℕ
  | .plays => {0, 2, 4, 6}
  | .accident => {0, 2}

/-- *John play soccer*: a nonempty set of the games John plays. -/
def playSoccer (v : Soccer) (e : Finset ℕ) : Prop := e.Nonempty ∧ e ⊆ played v

/-- The utterance time. -/
def utterance : NonemptyInterval ℕ := ⟨(3, 3), le_rfl⟩

/-- The facts of (59), which exclude neither world. -/
def soccerBase : (Soccer → Finset ℕ → Prop) → NonemptyInterval ℕ → ConversationalBackground Soccer
    :=
  fun _ _ _ ↦ ∅

/-- The facts of (61): John cannot move his legs. -/
def accidentBase : (Soccer → Finset ℕ → Prop) → NonemptyInterval ℕ → ConversationalBackground Soccer
    :=
  fun _ _ _ ↦ {{.accident}}

/-- The ordering source (60): nothing interrupts John's playing. -/
def keepsPlaying : (Soccer → Finset ℕ → Prop) → NonemptyInterval ℕ → ConversationalBackground Soccer
    :=
  fun _ _ _ ↦ {{.accident}ᶜ}

theorem pl_playSoccer : ({0, 2, 4, 6} : Finset ℕ) ∈ PL {e | playSoccer .plays e} := by
  refine ⟨⟨⟨0, by decide⟩, subset_rfl⟩, {({0, 2} : Finset ℕ), ({4, 6} : Finset ℕ)},
    ⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_, by decide⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨Finset.ssubset_iff_subset_ne.2 ⟨by decide, by decide⟩, ⟨0, by decide⟩, by decide⟩
    · exact ⟨Finset.ssubset_iff_subset_ne.2 ⟨by decide, by decide⟩, ⟨4, by decide⟩, by decide⟩
  · have hdisj : Disjoint ({0, 2} : Finset ℕ) {4, 6} := by decide
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Set.pairwise_insert.2 ⟨Set.pairwise_singleton _ _, fun y hy _ ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact ⟨hdisj, hdisj.symm⟩

theorem utterance_le_hull : utterance ≤ hull ({0, 2, 4, 6} : Finset ℕ) := by
  unfold hull
  split_ifs with h
  · exact NonemptyInterval.le_def.2 ⟨by simp, by simp [utterance]⟩
  · exact absurd ⟨0, by decide⟩ h

theorem not_utterance_le_hull {e : Finset ℕ} (he : playSoccer .accident e) :
    ¬ utterance ≤ hull e := by
  intro h
  unfold hull at h
  split_ifs at h with hne
  swap
  · exact hne he.1
  have hmax : e.max' hne ∈ ({0, 2} : Finset ℕ) := he.2 (Finset.max'_mem _ _)
  have h3 : 3 ≤ e.max' hne := (NonemptyInterval.le_def.1 h).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmax
  omega

theorem IMP_soccer : IMP hull PL soccerBase keepsPlaying playSoccer .plays utterance := by
  rw [IMP_iff]
  intro v hv
  have hacc : v ∈ ConversationalBackground.accessibleWorlds
      (soccerBase playSoccer utterance ⊔ keepsPlaying playSoccer utterance) .plays := by
    rw [← ConversationalBackground.bestWorlds_eq_accessibleWorlds_sup ⟨.plays, by
      simp [ConversationalBackground.accessibleWorlds_sup, soccerBase, keepsPlaying]⟩]
    exact hv
  obtain rfl : v = .plays := by
    cases v
    · rfl
    · simp [ConversationalBackground.accessibleWorlds_sup, soccerBase, keepsPlaying] at hacc
  exact ⟨_, utterance_le_hull, pl_playSoccer⟩

theorem not_IMP_accident :
    ¬ IMP hull PL accidentBase keepsPlaying playSoccer .plays utterance := by
  rw [IMP_iff]
  intro h
  have hbest : Soccer.accident ∈ (accidentBase playSoccer utterance).bestWorlds
      (keepsPlaying playSoccer utterance) .plays := by
    refine ConversationalBackground.mem_bestWorlds.2 ⟨by simp [accidentBase], fun v hv _ ↦ ?_⟩
    have : v = .accident := by simpa [accidentBase] using hv
    exact this ▸ (≤[_]).le_refl _
  obtain ⟨e, he, hpl⟩ := h _ hbest
  exact not_utterance_le_hull hpl.1 he

/-! ### The paper's judgments -/

/-- The imperfective decides the paper's judgments: the street and a regular player's habit are
true, the Atlantic and the habit after the accident false. -/
theorem truthValue_rows :
    (IMP id atomize streetBase notInterrupted cross .stopped now ↔
        Examples.ex45.verdict = some true) ∧
      (IMP id atomize atlanticBase notInterrupted cross .stopped now ↔
        Examples.ex46.verdict = some true) ∧
      (IMP hull PL soccerBase keepsPlaying playSoccer .plays utterance ↔
        Examples.ex54.verdict = some true) ∧
      (IMP hull PL accidentBase keepsPlaying playSoccer .plays utterance ↔
        Examples.ex54_accident.verdict = some true) :=
  ⟨iff_of_true IMP_street (by decide), iff_of_false not_IMP_atlantic (by decide),
    iff_of_true IMP_soccer (by decide), iff_of_false not_IMP_accident (by decide)⟩

end Ferreira2016
