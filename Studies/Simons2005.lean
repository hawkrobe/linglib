module

public import Linglib.Core.Data.Set.Cover
public import Studies.KratzerShimoyama2002

/-!
# Simons (2005): Dividing things up: the semantics of *or* and the modal/*or* interaction

[simons-2005] takes an *or* coordination to denote the set `C` of its disjuncts' denotations and
to divide up a set of worlds `S` by them: `C` super covers `S`, each disjunct meeting `S` and the
disjuncts together covering it. With `R w` the worlds accessible from `w`, *Jane must sing or
dance* is true at `w` when the disjuncts super cover `R w`, and *Jane may sing or dance* when they
super cover some `S ⊆ R w`, which holds exactly when each disjunct is possible. Unembedded, *φ or
ψ* is true at `w` when the disjuncts super cover some `S` containing `w`, and the pragmatic
Genuineness constraint adds `S ⊆ R w` for the speaker's epistemic possibilities.

The modals are compared with those of [kratzer-shimoyama-2002], which say that some alternative
is possible, or that some alternative holds throughout the accessible worlds, and leave the
requirement that every alternative be possible to an implicature. The possibility modal here is
theirs together with its implicature. Their necessity modal with its implicature entails the one
here, and not conversely.

A genuine *or* coordination entails the possibility modal over its disjuncts. Where what is
possibly possible is possible, the genuine coordination *might φ or might ψ* therefore entails
that `φ` and `ψ` are both possible, which is its free-choice reading ([zimmermann-2000]). With
*might* relative to another agent the entailment fails.

Disjuncts are expected to be alternatives to one another, which three enhanced super covers make
precise. The strongest, the Alternativeness constraint, asks that each disjunct contain a world of
`S` that no other disjunct contains: these are the minimal covers of `S`. The other two, that no
disjunct include another and that none include `S`, hold of every minimal cover with two members.
A disjunct that entails another within a set `E` leaves no minimal cover of a part of `E`. Here `E`
may be everything, the speaker's epistemic possibilities under Genuineness, or the accessible
worlds of a modal. In the last case the modal sentence is true and its disjuncts fail to divide
the accessible worlds minimally.

## Implementation notes

* Propositions are sets of worlds and the accessible worlds are `R w`, read as a relation through
  `SetRel.cgraph R` for the modals of [kratzer-shimoyama-2002], whose alternatives are predicates:
  the comparison takes a set `A` of predicates and the disjuncts `Set.ofPred '' A`. In Kratzer's
  ordering semantics the g-closest worlds take the place of the accessible worlds, which is a
  choice of `R`.
* The three enhanced super covers are stated without new definitions: the No Total Overlap
  constraint (107) is mathlib's `IsAntichain (· ⊆ ·)` on the disjuncts, the Non-Containment
  constraint (106) is `∀ X ∈ C, ¬ S ⊆ X`, and the Alternativeness constraint (109) is
  `Set.IsMinCover`.
* The unification of the two modals in a footnote of §2, applied to a single proposition, makes
  `MUST[φ]` require the accessible worlds to be nonempty, which (14) does not.

## TODO

* The syntax of §§3–4, ATB movement of the modal and the Rule of Independent Composition (51),
  and the disjunctive readings of narrow *or* sentences (§5.2).
* The truth conditions without the Limit Assumption (§8.3).
* The judgments (98)–(104) and (110)–(113) as `Data/Examples` rows paired with models of their
  entailments.

## References

* [simons-2005]
* [kratzer-shimoyama-2002]
* [zimmermann-2000]
-/

@[expose] public section

namespace Simons2005

open Set ModalLogic KratzerShimoyama2002

variable {W : Type*}

/-! ### Super covers (§2.2) -/

section SuperCover

variable {C : Set (Set W)} {S A B : Set W}

/-- A super cover of `S`, §2.2: `C` is nonempty, each of its members meets `S`, and each member
of `S` belongs to one of them. -/
def IsSuperCover (C : Set (Set W)) (S : Set W) : Prop :=
  C.Nonempty ∧ (∀ c ∈ C, (c ∩ S).Nonempty) ∧ S ⊆ ⋃₀ C

theorem IsSuperCover.subset_sUnion (h : IsSuperCover C S) : S ⊆ ⋃₀ C :=
  h.2.2

theorem IsSuperCover.nonempty (h : IsSuperCover C S) : S.Nonempty :=
  let ⟨c, hc⟩ := h.1
  (h.2.1 c hc).mono Set.inter_subset_right

theorem isSuperCover_pair_iff :
    IsSuperCover {A, B} S ↔ (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty ∧ S ⊆ A ∪ B := by
  simp [IsSuperCover, and_assoc]

theorem exists_isSuperCover_iff :
    (∃ S' ⊆ S, IsSuperCover C S') ↔ C.Nonempty ∧ ∀ c ∈ C, (c ∩ S).Nonempty := by
  refine ⟨fun ⟨S', hS', hC, h, _⟩ ↦ ⟨hC, fun c hc ↦ (h c hc).mono
    (Set.inter_subset_inter_right _ hS')⟩, fun ⟨hC, h⟩ ↦ ⟨S ∩ ⋃₀ C, Set.inter_subset_left, hC,
      fun c hc ↦ ?_, Set.inter_subset_right⟩⟩
  obtain ⟨v, hvc, hvS⟩ := h c hc
  exact ⟨v, hvc, hvS, c, hc, hvc⟩

theorem exists_mem_isSuperCover_iff {v : W} :
    (∃ S' ⊆ S, v ∈ S' ∧ IsSuperCover C S') ↔
      v ∈ S ∧ v ∈ ⋃₀ C ∧ ∀ c ∈ C, (c ∩ S).Nonempty :=
  ⟨fun ⟨_, hS', hv, h⟩ ↦ ⟨hS' hv, h.subset_sUnion hv, (exists_isSuperCover_iff.1 ⟨_, hS', h⟩).2⟩,
    fun ⟨hvS, hvC, h⟩ ↦ ⟨S ∩ ⋃₀ C, Set.inter_subset_left, ⟨hvS, hvC⟩, hvC.imp fun _ ↦ And.left,
      fun c hc ↦ (h c hc).imp fun _ hu ↦ ⟨hu.1, hu.2, c, hc, hu.1⟩, Set.inter_subset_right⟩⟩

end SuperCover

/-! ### Non-disjunctive readings (§2) -/

/-- `MAY[φ or ψ]`, (12): the disjuncts super cover some set of accessible worlds. -/
def may (R : W → Set W) (C : Set (Set W)) : Set W := {w | ∃ S ⊆ R w, IsSuperCover C S}

/-- `MUST[φ or ψ]`, (16): the disjuncts super cover the accessible worlds. -/
def must (R : W → Set W) (C : Set (Set W)) : Set W := {w | IsSuperCover C (R w)}

variable {R : W → Set W} {C : Set (Set W)} {A : Set (W → Prop)} {w : W}

-- (13)
theorem mem_may_iff : w ∈ may R C ↔ C.Nonempty ∧ ∀ c ∈ C, (c ∩ R w).Nonempty :=
  exists_isSuperCover_iff

-- (9), (10)
theorem may_singleton (p : Set W) : may R {p} = {w | (p ∩ R w).Nonempty} := by
  ext w
  simp [mem_may_iff]

theorem mem_must_singleton_iff {p : Set W} : w ∈ must R {p} ↔ (R w).Nonempty ∧ R w ⊆ p := by
  simp only [must, IsSuperCover, Set.mem_ofPred_eq, Set.singleton_nonempty, Set.mem_singleton_iff,
    forall_eq, Set.sUnion_singleton, true_and]
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨h.mono Set.inter_subset_right, hp⟩,
    fun ⟨h, hp⟩ ↦ ⟨(Set.inter_eq_right.2 hp).symm ▸ h, hp⟩⟩

-- p. 272
theorem must_subset_may : must R C ⊆ may R C :=
  fun _ h ↦ ⟨_, subset_rfl, h⟩

-- p. 278
theorem mem_may_image_setOf_iff :
    w ∈ may R (Set.ofPred '' A) ↔ A.Nonempty ∧ distribution (.cgraph R) A w := by
  simp only [mem_may_iff, Set.image_nonempty, Set.forall_mem_image, distribution, Diamond,
    SetRel.mem_cgraph]
  exact and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ exists_congr fun v ↦ and_comm

-- p. 278
theorem mem_must_image_setOf_iff :
    w ∈ must R (Set.ofPred '' A) ↔
      A.Nonempty ∧ necessarily (.cgraph R) A w ∧ distribution (.cgraph R) A w := by
  simp only [must, IsSuperCover, Set.mem_ofPred_eq, necessarily, distribution, Box, Diamond,
    SetRel.mem_cgraph, Set.image_nonempty, Set.forall_mem_image, Set.subset_def, Set.mem_sUnion,
    Set.exists_mem_image, Set.inter_nonempty]
  exact and_congr_right fun _ ↦ and_comm.trans
    (and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ exists_congr fun v ↦ and_comm)

/-- `MAY` over a set of alternatives is the possibility modal of [kratzer-shimoyama-2002]
together with its implicature. -/
theorem mem_may_iff_possibly_and_implicature :
    w ∈ may R (Set.ofPred '' A) ↔
      possibly (.cgraph R) A w ∧ implicature (possibly (.cgraph R)) A w := by
  refine mem_may_image_setOf_iff.trans ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨?_, fun S hS ↦ ?_⟩,
    fun ⟨hT, hI⟩ ↦ ⟨?_, distribution_of_possibly _ hT hI⟩⟩
  · exact (h p hp).imp fun v hv ↦ ⟨hv.1, p, hp, hv.2⟩
  · obtain ⟨q, hqA, hqS⟩ := Set.exists_of_ssubset hS
    exact (reason_iff (possibly_mono _) hS.subset).2 fun _ ↦
      (h q hqA).imp fun v hv ↦ ⟨hv.1, q, ⟨hqA, hqS⟩, hv.2⟩
  · obtain ⟨-, -, p, hp, -⟩ := hT
    exact ⟨p, hp⟩

-- p. 278: their necessity modal with its implicature, where some world is accessible
theorem mem_must_of_necessarily (hT : necessarily (.cgraph R) A w)
    (hI : implicature (necessarily (.cgraph R)) A w) (hR : (R w).Nonempty) :
    w ∈ must R (Set.ofPred '' A) := by
  obtain ⟨v, hv⟩ := hR
  obtain ⟨p, hp, -⟩ := hT v hv
  exact mem_must_image_setOf_iff.2 ⟨⟨p, hp⟩, hT, distribution_of_necessarily _ hT hI ⟨v, hv⟩⟩

-- p. 278
theorem exists_mem_must_not_implicature :
    ∃ (R : Bool → Set Bool) (A : Set (Bool → Prop)) (w : Bool),
      w ∈ must R (Set.ofPred '' A) ∧ ¬ implicature (necessarily (.cgraph R)) A w := by
  refine ⟨fun _ ↦ Set.univ, {fun _ ↦ True, fun v ↦ v = true}, true,
    mem_must_image_setOf_iff.2 ⟨⟨_, .inl rfl⟩, fun _ _ ↦ ⟨_, .inl rfl, trivial⟩, ?_⟩, fun h ↦ ?_⟩
  · rintro p (rfl | rfl) <;> exact ⟨true, trivial, by trivial⟩
  · have hne : (fun v : Bool ↦ v = true) ≠ fun _ ↦ True := fun h ↦ by simpa using congrFun h false
    have hS : ({fun _ ↦ True} : Set (Bool → Prop)) ⊂ {fun _ ↦ True, fun v ↦ v = true} :=
      ⟨Set.singleton_subset_iff.2 (.inl rfl), fun h ↦ hne (h (.inr rfl))⟩
    obtain ⟨p, ⟨hp, hpS⟩, hpv⟩ := (reason_iff (necessarily_mono _) hS.subset).1 (h _ hS)
      (fun _ _ ↦ ⟨_, rfl, trivial⟩) false trivial
    rcases hp with rfl | rfl
    exacts [hpS rfl, Bool.noConfusion hpv]

/-! ### Jane's permissions and obligations (§2)

The worlds record whether Jane sings and whether she dances. -/

namespace Jane

/-- Jane sings. -/
def sing : Set (Bool × Bool) := {w | w.1 = true}

/-- Jane dances. -/
def dance : Set (Bool × Bool) := {w | w.2 = true}

/-- Every course of action is permitted. -/
def anything : Bool × Bool → Set (Bool × Bool) := fun _ ↦ Set.univ

/-- Jane must either sing without dancing or dance without singing. -/
def exactlyOne : Bool × Bool → Set (Bool × Bool) := fun _ ↦ {(true, false), (false, true)}

-- p. 277
theorem may_not_must :
    (false, false) ∈ may anything {sing, dance} ∧ (false, false) ∉ must anything {sing, dance} := by
  refine ⟨mem_may_iff.2 ⟨⟨sing, .inl rfl⟩, ?_⟩, fun h ↦ ?_⟩
  · rintro c (rfl | rfl)
    · exact ⟨(true, false), rfl, trivial⟩
    · exact ⟨(false, true), rfl, trivial⟩
  · obtain ⟨c, hc, hv⟩ := h.subset_sUnion (Set.mem_univ (false, false))
    rcases hc with rfl | rfl <;> exact Bool.noConfusion hv

-- p. 272
theorem must_not_obligatory :
    (true, true) ∈ must exactlyOne {sing, dance} ∧
      ¬ exactlyOne (true, true) ⊆ sing ∧ ¬ exactlyOne (true, true) ⊆ dance := by
  refine ⟨⟨⟨sing, .inl rfl⟩, ?_, ?_⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rintro c (rfl | rfl)
    · exact ⟨(true, false), rfl, .inl rfl⟩
    · exact ⟨(false, true), rfl, .inr rfl⟩
  · rintro v (rfl | rfl)
    · exact ⟨sing, .inl rfl, rfl⟩
    · exact ⟨dance, .inr rfl, rfl⟩
  · exact Bool.noConfusion (h (.inr rfl) : (false, true) ∈ sing)
  · exact Bool.noConfusion (h (.inl rfl) : (true, false) ∈ dance)

end Jane

/-! ### Disjunctive readings (§5) -/

/-- A genuine *or* coordination, (93): it is true at `w` when `w` lies in a set of the speaker's
epistemic possibilities `R w` that its disjuncts super cover. -/
def genuineOr (R : W → Set W) (C : Set (Set W)) : Set W :=
  {w | ∃ S ⊆ R w, w ∈ S ∧ IsSuperCover C S}

/-- An unembedded *or* coordination, (62): it is true at `w` when `w` lies in a set its disjuncts
super cover. -/
def orCoordination (C : Set (Set W)) : Set W := genuineOr (fun _ ↦ Set.univ) C

theorem mem_genuineOr_iff :
    w ∈ genuineOr R C ↔ w ∈ R w ∧ w ∈ ⋃₀ C ∧ ∀ c ∈ C, (c ∩ R w).Nonempty :=
  exists_mem_isSuperCover_iff

/-- An unembedded *or* coordination is classical disjunction of consistent disjuncts: true where
some disjunct is, provided that none is contradictory. -/
theorem mem_orCoordination_iff : w ∈ orCoordination C ↔ w ∈ ⋃₀ C ∧ ∀ c ∈ C, c.Nonempty := by
  simp [orCoordination, mem_genuineOr_iff]

-- a footnote of §5.1
theorem orCoordination_eq_empty (h : ∅ ∈ C) : orCoordination C = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hw ↦
    (mem_orCoordination_iff.1 hw).2 ∅ h |>.ne_empty rfl

-- p. 301
theorem genuineOr_subset_may : genuineOr R C ⊆ may R C :=
  fun _ ⟨S, hS, _, h⟩ ↦ ⟨S, hS, h⟩

/-- If what is possibly possible is possible, the genuine coordination of *might* sentences, (96),
entails that each prejacent is possible, (97). -/
theorem mem_may_of_mem_genuineOr {Φ : Set (Set W)} (htrans : ∀ v ∈ R w, R v ⊆ R w)
    (h : w ∈ genuineOr R ((fun φ ↦ may R {φ}) '' Φ)) : w ∈ may R Φ := by
  obtain ⟨hΦ, h⟩ := mem_may_iff.1 (genuineOr_subset_may h)
  refine mem_may_iff.2 ⟨hΦ.of_image, fun φ hφ ↦ ?_⟩
  obtain ⟨v, hv, hvR⟩ := h _ (Set.mem_image_of_mem _ hφ)
  rw [may_singleton] at hv
  exact hv.mono (Set.inter_subset_inter_right _ (htrans v hvR))

-- p. 302
theorem exists_mem_genuineOr_notMem_may :
    ∃ (R Rₐ : Fin 4 → Set (Fin 4)) (φ ψ : Set (Fin 4)),
      0 ∈ genuineOr R {may Rₐ {φ}, may Rₐ {ψ}} ∧ 0 ∉ may Rₐ {φ, ψ} := by
  refine ⟨fun _ ↦ {0, 1}, fun v ↦ if v = 0 then {2} else {3}, {2}, {3},
    mem_genuineOr_iff.2 ⟨.inl rfl, ⟨_, .inl rfl, by simp [may_singleton]⟩, ?_⟩, fun h ↦ ?_⟩
  · rintro c (rfl | rfl)
    · exact ⟨0, by simp [may_singleton], .inl rfl⟩
    · exact ⟨1, by simp [may_singleton], .inr rfl⟩
  · obtain ⟨v, hv3, hv⟩ := (mem_may_iff.1 h).2 {3} (.inr rfl)
    simp_all

/-! ### Alternativeness (§6) -/

variable {S E A B : Set W}

/-- The enhanced super covers of the Alternativeness constraint, (109), are the minimal covers:
`C` covers `S`, each member of `C` meets `S`, and each contains a member of `S` that no other
contains. -/
theorem isMinCover_iff_forall_exists_forall_notMem :
    IsMinCover C S ↔ S ⊆ ⋃₀ C ∧ (∀ X ∈ C, (X ∩ S).Nonempty) ∧
      ∀ X ∈ C, ∃ x ∈ X ∩ S, ∀ Y ∈ C, Y ≠ X → x ∉ Y := by
  refine isMinCover_iff_inter_sdiff.trans (and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun X hX ↦ ?_,
    fun X hX ↦ ?_⟩, fun h X hX ↦ ?_⟩)
  · exact (h X hX).imp fun x hx ↦ ⟨hx.2.1, hx.1⟩
  · obtain ⟨x, hxS, hxX, hx⟩ := h X hX
    exact ⟨x, ⟨hxX, hxS⟩, fun Y hY hYX hxY ↦ hx ⟨Y, ⟨hY, hYX⟩, hxY⟩⟩
  · obtain ⟨x, ⟨hxX, hxS⟩, hx⟩ := h.2 X hX
    exact ⟨x, hxS, hxX, fun ⟨Y, ⟨hY, hYX⟩, hxY⟩ ↦ hx Y hY hYX hxY⟩

-- (98)–(100) with `E` everything; (102)–(104), (108) with `E` the epistemic possibilities
theorem exists_subset_of_inter_subset (hAB : A ∩ E ⊆ B) (hSE : S ⊆ E) (h : S ⊆ A ∪ B) :
    ∃ X ∈ ({A, B} : Set (Set W)), S ⊆ X :=
  ⟨B, .inr rfl, fun _ hv ↦ (h hv).elim (fun hvA ↦ hAB ⟨hvA, hSE hv⟩) id⟩

/-- A disjunct that entails another within `E` leaves no set within `E` that the disjuncts
minimally cover: the epistemic entailment with a third disjunct, (103), which meets the other
constraints, and the modal sentences of §6.2 with `E` the accessible worlds. -/
theorem not_isMinCover_of_inter_subset (hA : A ∈ C) (hB : B ∈ C) (hAB : A ≠ B)
    (hE : A ∩ E ⊆ B) (hSE : S ⊆ E) : ¬ IsMinCover C S :=
  fun h ↦ hAB (h.eq_of_inter_subset hA hB ((Set.inter_subset_inter_right _ hSE).trans hE))

-- (110), (111): permission to do `A` only together with `B`
theorem mem_may_and_forall_not_isMinCover (hAB : A ≠ B) (hA : (A ∩ R w).Nonempty)
    (hE : A ∩ R w ⊆ B) : w ∈ may R {A, B} ∧ ∀ S ⊆ R w, ¬ IsMinCover {A, B} S :=
  ⟨mem_may_iff.2 ⟨⟨A, .inl rfl⟩, by
      rintro c (rfl | rfl)
      exacts [hA, hA.imp fun v hv ↦ ⟨hE hv, hv.2⟩]⟩,
    fun _ ↦ not_isMinCover_of_inter_subset (.inl rfl) (.inr rfl) hAB hE⟩

-- (112), (113): an obligation to do `B` with permission to do `A`
theorem mem_must_and_not_isMinCover (hAB : A ≠ B) (hA : (A ∩ R w).Nonempty) (hB : R w ⊆ B) :
    w ∈ must R {A, B} ∧ ¬ IsMinCover {A, B} (R w) :=
  ⟨isSuperCover_pair_iff.2 ⟨hA, hA.imp fun _ hv ↦ ⟨hB hv.2, hv.2⟩, hB.trans Set.subset_union_right⟩,
    fun h ↦ h.not_subset (Set.nontrivial_pair hAB) (.inr rfl) hB⟩

/-! #### Henry (103)

Henry may be a graduate student, chronically stressed, or upset that the Steelers lost, and the
speaker believes all graduate students are chronically stressed. The worlds number the
combinations the speaker leaves open. -/

namespace Henry

/-- Henry is a graduate student. -/
def student : Set (Fin 4) := {0, 3}

/-- Henry is chronically stressed. -/
def stressed : Set (Fin 4) := {0, 1}

/-- Henry is upset that the Steelers lost. -/
def upset : Set (Fin 4) := {2}

/-- The speaker's epistemic possibilities: Henry is no unstressed graduate student. -/
def epistemic : Set (Fin 4) := {0, 1, 2}

-- (103)
theorem epistemic_entailment_plus :
    IsSuperCover {student, stressed, upset} epistemic ∧ 0 ∈ epistemic ∧
      IsAntichain (· ⊆ ·) {student, stressed, upset} ∧
      (∀ X ∈ ({student, stressed, upset} : Set (Set (Fin 4))), ¬ epistemic ⊆ X) ∧
      ∀ S ⊆ epistemic, ¬ IsMinCover {student, stressed, upset} S := by
  refine ⟨⟨⟨_, .inl rfl⟩, ?_, ?_⟩, .inl rfl, ?_, ?_, fun S hS ↦
    not_isMinCover_of_inter_subset (.inl rfl) (.inr (.inl rfl)) ?_ ?_ hS⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨⟨0, by simp [student, epistemic]⟩, ⟨0, by simp [stressed, epistemic]⟩,
      ⟨2, by simp [upset, epistemic]⟩⟩
  · intro v hv
    simp only [epistemic, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨student, .inl rfl, by simp [student]⟩
    · exact ⟨stressed, .inr (.inl rfl), by simp [stressed]⟩
    · exact ⟨upset, .inr (.inr rfl), by simp [upset]⟩
  · rintro X (rfl | rfl | rfl) Y (rfl | rfl | rfl) hXY h
    · exact hXY rfl
    · exact absurd (h (show (3 : Fin 4) ∈ student by simp [student])) (by simp [stressed])
    · exact absurd (h (show (0 : Fin 4) ∈ student by simp [student])) (by simp [upset])
    · exact absurd (h (show (1 : Fin 4) ∈ stressed by simp [stressed])) (by simp [student])
    · exact hXY rfl
    · exact absurd (h (show (0 : Fin 4) ∈ stressed by simp [stressed])) (by simp [upset])
    · exact absurd (h (show (2 : Fin 4) ∈ upset by simp [upset])) (by simp [student])
    · exact absurd (h (show (2 : Fin 4) ∈ upset by simp [upset])) (by simp [stressed])
    · exact hXY rfl
  · rintro X (rfl | rfl | rfl) h
    · simpa [student, epistemic] using h (show (1 : Fin 4) ∈ epistemic by simp [epistemic])
    · simpa [stressed, epistemic] using h (show (2 : Fin 4) ∈ epistemic by simp [epistemic])
    · simpa [upset, epistemic] using h (show (0 : Fin 4) ∈ epistemic by simp [epistemic])
  · exact fun h ↦ absurd (h ▸ (show (3 : Fin 4) ∈ student by simp [student])) (by simp [stressed])
  · intro v ⟨hv, hvE⟩
    simp only [student, epistemic, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hvE
    rcases hv with rfl | rfl
    · simp [stressed]
    · simp at hvE

end Henry

end Simons2005
