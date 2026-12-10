module

public import Linglib.Phonology.OptimalityTheory.Grammar.Relation
public import Linglib.Phonology.OptimalityTheory.Typology

/-!
# Comparative tableaux

The comparison of a desired winner with a competitor on each constraint is an elementary ranking
condition: the constraint prefers the winner, prefers the loser, or assigns both the same
violations. A candidate is optimal under a ranking exactly when the ranking satisfies its ERC
against every competitor, so the rankings under which a candidate wins are the rankings of a
grammar, and so is each class of a typology.

## Main definitions

* `OptimalityTheory.ercOfProfiles`: the ERC of a winner and a loser given by their violations.
* `OptimalityTheory.Tableau.ercs`: the ERCs of a candidate of a tableau against the candidates.
* `OptimalityTheory.Grammar.Enumeration.ofWinner`: the grammar that they present, under which
  the candidate is optimal.
* `OptimalityTheory.ConstraintSystem.ercGrammar`: the ERCs of every winner of a language.

## Main results

* `OptimalityTheory.satisfiedBy_ercOfProfiles_iff_le`: a ranking satisfies the ERC of a winner
  and a loser iff the winner's violations, read in the order of the ranking, are
  lexicographically at most the loser's.
* `OptimalityTheory.Ranking.Enumeration.mem_optimal_iff_satisfiedBy`: a candidate is optimal
  under a ranking iff the ranking satisfies its ERC against every competitor.
* `OptimalityTheory.Grammar.Enumeration.mem_extent_ofWinner`: the rankings of the grammar of a
  winner are those under which it is optimal.
* `OptimalityTheory.ConstraintSystem.forall_ercGrammar_satisfiedBy_iff`: the rankings satisfying
  the ERCs of a language are those with that language.
* `OptimalityTheory.ConstraintSystem.isExtent_setOf_typology`: each class of a typology is the
  set of rankings of a grammar.
* `OptimalityTheory.Grammar.Enumeration.ofRel_le_ofWinner_iff`: the grammar of a transitive
  antisymmetric relation lies below the grammar of a winner iff each of the winner's ERCs holds
  of the relation.

## References

* [A. Prince, *Entailed Ranking Arguments* (2002)][prince-2002]
* [N. Merchant and A. Prince, *The Mother of All Tableaux* (2022)][merchant-prince-2022]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ}

/-! ### The ERCs of violation profiles and tableaux -/

/-- The ERC of a winner and a loser given by their violation vectors: the coordinatewise sign of
the loser's violations less the winner's, as in Riggle's Definition 3. -/
def ercOfProfiles (winner loser : ι → ℕ) : ERC ι :=
  fun k => SignType.sign ((loser k : ℤ) - (winner k : ℤ))

theorem ercOfProfiles_eq_W_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .W ↔ w k < l k := by
  simp only [ercOfProfiles, SignType.pos_eq_one, sign_eq_one_iff]; omega

theorem ercOfProfiles_eq_L_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .L ↔ l k < w k := by
  simp only [ercOfProfiles, SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; omega

theorem ercOfProfiles_eq_e_iff (w l : ι → ℕ) (k : ι) :
    ercOfProfiles w l k = .e ↔ w k = l k := by
  simp only [ercOfProfiles, SignType.zero_eq_zero, sign_eq_zero_iff]; omega

@[simp] theorem mem_W_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).W ↔ w k < l k :=
  ERC.mem_W.trans (ercOfProfiles_eq_W_iff w l k)

@[simp] theorem mem_L_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).L ↔ l k < w k :=
  ERC.mem_L.trans (ercOfProfiles_eq_L_iff w l k)

@[simp] theorem mem_support_ercOfProfiles [Fintype ι] {w l : ι → ℕ} {k : ι} :
    k ∈ (ercOfProfiles w l).support ↔ w k ≠ l k :=
  ERC.mem_support.trans (ercOfProfiles_eq_e_iff w l k).not

/-- Swapping winner and loser negates the ERC, which is Prince's *negative* of an ERC, his
(20). -/
theorem ercOfProfiles_swap (w l : ι → ℕ) :
    ercOfProfiles l w = -ercOfProfiles w l := by
  funext k
  rw [Pi.neg_apply, ercOfProfiles, ercOfProfiles, ← neg_sub, Left.sign_neg]

theorem lex_nonneg_ercOfProfiles_iff (w l : ViolationProfile n) :
    toLex (fun _ => (0 : ERCVal)) ≤ toLex (ercOfProfiles (ofLex w) (ofLex l)) ↔ w ≤ l :=
  Pi.toLex_le_toLex_iff_forall.trans <|
    (forall_congr' fun p => imp_congr
      ((ERCVal.lt_zero_iff _).trans (ercOfProfiles_eq_L_iff w l p))
      (exists_congr fun q => and_congr_right fun _ =>
        (ERCVal.zero_lt_iff _).trans (ercOfProfiles_eq_W_iff w l q))).trans
    (Pi.toLex_le_toLex_iff_forall (x := ofLex w) (y := ofLex l)).symm

/-- A ranking satisfies the ERC of a winner and a loser iff the winner's violations, read in the
order of the ranking, are lexicographically at most the loser's. -/
theorem satisfiedBy_ercOfProfiles_iff_le (r : Ranking.Enumeration ι n) (w l : ι → ℕ) :
    (ercOfProfiles w l).SatisfiedBy r ↔ toLex (w ∘ r) ≤ toLex (l ∘ r) :=
  lex_nonneg_ercOfProfiles_iff (toLex (w ∘ r)) (toLex (l ∘ r))

/-- The sign vector of the ERC of a winner and a loser is lexicographically positive in the order
of a ranking iff the winner's violations, read in that order, are strictly below the loser's. -/
theorem lex_pos_ercOfProfiles_iff_lt (r : Ranking.Enumeration ι n) (w l : ι → ℕ) :
    toLex 0 < toLex (ercOfProfiles w l ∘ r) ↔ toLex (w ∘ r) < toLex (l ∘ r) := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
  refine and_congr (satisfiedBy_ercOfProfiles_iff_le r w l) (not_congr ?_)
  simp only [toLex_inj, funext_iff]
  exact forall_congr' fun p ↦ eq_comm.trans (ercOfProfiles_eq_e_iff w l (r p))

/-- A candidate is optimal under a ranking iff the ranking satisfies its ERC against every
competitor. -/
theorem Ranking.Enumeration.mem_optimal_iff_satisfiedBy {C : Type*} (σ : Ranking.Enumeration ι n)
    (T : Tableau C ι) (s : Finset C) (w : C) :
    w ∈ σ.optimal T s ↔ w ∈ s ∧ ∀ l ∈ s, (ercOfProfiles (T w) (T l)).SatisfiedBy σ :=
  Ranking.Enumeration.mem_optimal_iff.trans <| and_congr_right fun _ ↦ forall₂_congr fun l _ ↦
    (satisfiedBy_ercOfProfiles_iff_le σ (T w) (T l)).symm

/-- A ranking argument: when `c` is optimal under a ranking, every constraint preferring a
competitor `d` is dominated by some constraint preferring `c`. -/
theorem Ranking.Enumeration.exists_dominates_of_mem_optimal {C : Type*} {T : Tableau C ι}
    {σ : Ranking.Enumeration ι n} {s : Finset C} {c d : C} {j : ι}
    (h : c ∈ σ.optimal T s) (hd : d ∈ s)
    (hj : T d j < T c j) : ∃ i, T c i < T d i ∧ σ.Dominates i j :=
  ((ERC.satisfiedBy_iff_dominance σ _).1
    (((σ.mem_optimal_iff_satisfiedBy T s c).1 h).2 d hd) j
    ((ercOfProfiles_eq_L_iff _ _ j).2 hj)).imp fun _ hw ↦
      ⟨(ercOfProfiles_eq_W_iff _ _ _).1 hw.1, hw.2⟩

/-- When `i` is the only constraint preferring an optimal candidate `c` to a competitor `d`, `i`
dominates every constraint preferring `d`. -/
theorem Ranking.Enumeration.dominates_of_mem_optimal {C : Type*} {T : Tableau C ι}
    {σ : Ranking.Enumeration ι n} {s : Finset C} {c d : C} {i j : ι}
    (h : c ∈ σ.optimal T s) (hd : d ∈ s)
    (hi : ∀ k, T c k < T d k → k = i) (hj : T d j < T c j) : σ.Dominates i j := by
  obtain ⟨w, hw, hdom⟩ := Ranking.Enumeration.exists_dominates_of_mem_optimal h hd hj
  exact hi w hw ▸ hdom

/-- The ERCs of a candidate `w` of a tableau among the candidates `s`: its ERC against each of
them. Its ERC against itself is neutral on every constraint. -/
def Tableau.ercs {C : Type*} (T : Tableau C ι) (s : Finset C) (w : C) : Set (ERC ι) :=
  (fun l ↦ ercOfProfiles (T w) (T l)) '' s

theorem Tableau.mem_ercs {C : Type*} {T : Tableau C ι} {s : Finset C} {w : C} {α : ERC ι} :
    α ∈ T.ercs s w ↔ ∃ l ∈ s, ercOfProfiles (T w) (T l) = α :=
  Iff.rfl

/-- The *ERC grammar* of the language of a ranking: the ERC of each winner of each input against
every candidate of that input ([merchant-prince-2022]). -/
def ConstraintSystem.ercGrammar {I O : Type*} (S : ConstraintSystem I O ι)
    (r : Ranking.Enumeration ι n) :
    Set (ERC ι) :=
  ⋃ i, ⋃ w ∈ S.language r i, (S.marks i).ercs (S.gen i) w

theorem ConstraintSystem.mem_ercGrammar {I O : Type*} {S : ConstraintSystem I O ι}
    {r : Ranking.Enumeration ι n} {α : ERC ι} :
    α ∈ S.ercGrammar r ↔ ∃ i, ∃ w ∈ S.language r i, ∃ o ∈ S.gen i,
      ercOfProfiles (S.marks i w) (S.marks i o) = α := by
  simp only [ConstraintSystem.ercGrammar, Set.mem_iUnion, Tableau.mem_ercs, exists_prop]

/-- The rankings that satisfy the ERC grammar of a language are exactly those with that
language, so the ERC grammar characterizes the ranking grammar ([merchant-prince-2022]). -/
theorem ConstraintSystem.forall_ercGrammar_satisfiedBy_iff {I O : Type*}
    {S : ConstraintSystem I O ι} {r r' : Ranking.Enumeration ι n} :
    (∀ α ∈ S.ercGrammar r, α.SatisfiedBy r') ↔ S.language r' = S.language r := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h α hα ↦ ?_⟩
  · rcases (S.gen i).eq_empty_or_nonempty with he | hne
    · have h0 (ρ : Ranking.Enumeration ι n) : S.language ρ i = ∅ :=
        Finset.eq_empty_of_forall_notMem fun o ho ↦
          Finset.notMem_empty o (he ▸ ConstraintSystem.language_subset ho)
      rw [h0, h0]
    · obtain ⟨w, hw⟩ := ConstraintSystem.language_nonempty (r := r) hne
      have hw' : w ∈ S.language r' i :=
        (r'.mem_optimal_iff_satisfiedBy (S.marks i) (S.gen i) w).2
          ⟨ConstraintSystem.language_subset hw, fun o ho ↦
            h _ (ConstraintSystem.mem_ercGrammar.2 ⟨i, w, hw, o, ho, rfl⟩)⟩
      ext o
      rw [ConstraintSystem.mem_language_iff_of_mem hw', ConstraintSystem.mem_language_iff_of_mem hw]
  · obtain ⟨i, w, hw, o, ho, rfl⟩ := ConstraintSystem.mem_ercGrammar.1 hα
    exact ((r'.mem_optimal_iff_satisfiedBy (S.marks i) (S.gen i) w).1
      (by rw [h]; exact hw : w ∈ S.language r' i)).2 o ho

/-! ### The grammar of a winner -/

section Winner

variable {C : Type*} {T : Tableau C ι} {candidates : Finset C} {w : C}
  {σ : Ranking.Enumeration ι n}

/-- The grammar of a winner among the candidates of a tableau, presented by its ERC against each
candidate. `T c k` is the number of violations of the constraint `k` by the candidate `c`. -/
def Grammar.Enumeration.ofWinner (T : Tableau C ι) (candidates : Finset C)
    (w : C) : Grammar.Enumeration ι n :=
  .ofERCs (T.ercs candidates w)

/-- The rankings of the grammar of a winner are those under which it is optimal. -/
theorem Grammar.Enumeration.mem_extent_ofWinner (hw : w ∈ candidates) :
    σ ∈ (Grammar.Enumeration.ofWinner T candidates w).extent ↔
      w ∈ filtration T candidates (List.ofFn σ) := by
  rw [← Ranking.Enumeration.optimal_eq_filtration, σ.mem_optimal_iff_satisfiedBy,
    and_iff_right hw]
  exact ⟨fun h l hl ↦ h ⟨l, Finset.mem_coe.2 hl, rfl⟩, by rintro h _ ⟨l, hl, rfl⟩; exact h l hl⟩

/-- Two winners are optimal together under no ranking when an ERC of the one and an ERC of the
other fuse to an ERC with an `L` and no `W`. -/
theorem Grammar.Enumeration.ofWinner_inf_ofWinner_eq_bot [Nonempty ι] {C' : Type*}
    {T' : Tableau C' ι} {candidates' : Finset C'} {w' : C'} {d : C} {d' : C'}
    (hd : d ∈ candidates) (hd' : d' ∈ candidates')
    (h : ((ercOfProfiles (T w) (T d)).fuse
      (ercOfProfiles (T' w') (T' d'))).IsContradictory) :
    (Grammar.Enumeration.ofWinner T candidates w ⊓
      Grammar.Enumeration.ofWinner T' candidates' w' : Grammar.Enumeration ι n) =
      ⊥ :=
  Grammar.Enumeration.ofERCs_inf_ofERCs_eq_bot ⟨d, Finset.mem_coe.2 hd, rfl⟩
    ⟨d', Finset.mem_coe.2 hd', rfl⟩ h

end Winner

/-- A ranking picks a candidate whose violations differ from every rival's iff it is a ranking of
the candidate's grammar ([prince-2002]). -/
theorem ConstraintSystem.picksAt_iff_mem_extent_ofWinner {I O : Type*}
    {S : ConstraintSystem I O ι} {σ : Ranking.Enumeration ι n} {i : I} {o : O} (ho : o ∈ S.gen i)
    (hvp : ∀ o' ∈ S.gen i, o' ≠ o → (S.marks i o) ≠ (S.marks i o')) :
    S.PicksAt σ i o ↔ σ ∈ (Grammar.Enumeration.ofWinner (S.marks i) (S.gen i) o).extent := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ConstraintSystem.picksAt_iff.2 ⟨ho, fun o' ho' hne ↦ ?_⟩⟩
  · obtain ⟨o', ho', rfl⟩ := hα
    refine (satisfiedBy_ercOfProfiles_iff_le σ _ _).2 ?_
    rcases eq_or_ne o' o with rfl | hne
    · exact le_rfl
    · exact ((ConstraintSystem.picksAt_iff.1 h).2 o' (Finset.mem_coe.1 ho') hne).le
  · refine lt_of_le_of_ne ((satisfiedBy_ercOfProfiles_iff_le σ _ _).1
      (h ⟨o', Finset.mem_coe.2 ho', rfl⟩)) fun heq ↦ hvp o' ho' hne (funext fun c ↦ ?_)
    simpa using congrFun (toLex_inj.1 heq) (σ.symm c)

/-! ### The grammars of a typology -/

/-- Each class of a typology is the set of rankings of a grammar: the rankings with a given
language are those satisfying its ERC grammar ([merchant-prince-2022]). -/
theorem ConstraintSystem.isExtent_setOf_typology {I O ι : Type*} (S : ConstraintSystem I O ι)
    (r : Ranking.Enumeration ι n) : Order.IsExtent ERC.SatisfiedBy {r' | S.typology r r'} :=
  ⟨S.ercGrammar r, Set.ext fun _ ↦
    ConstraintSystem.forall_ercGrammar_satisfiedBy_iff.trans eq_comm⟩

section Rel

variable [DecidableEq ι] {r : ι → ι → Prop}

/-- The grammar of a diagram lies below the grammar of a winner iff each of the winner's ERCs
holds of the diagram: the winner is optimal under every ranking that extends the diagram. -/
theorem Grammar.Enumeration.ofRel_le_ofWinner_iff [Fintype ι] [IsTrans ι r] [Std.Antisymm r]
    {C : Type*} {T : Tableau C ι} {candidates : Finset C} {w : C}
    (hn : Fintype.card ι = n := by simp) :
    (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n) ≤
        Grammar.Enumeration.ofWinner T candidates w ↔
      ∀ d ∈ candidates, (ercOfProfiles (T w) (T d)).Holds r := by
  rw [Grammar.Enumeration.ofWinner, Concept.le_ofAttributes_iff]
  exact ⟨fun h d hd ↦ (Grammar.Enumeration.mem_intent_ofRel hn).1 (h ⟨d, Finset.mem_coe.2 hd, rfl⟩),
    by rintro h _ ⟨d, hd, rfl⟩; exact (Grammar.Enumeration.mem_intent_ofRel hn).2 (h d hd)⟩

end Rel

end OptimalityTheory
