module

public import Linglib.Pragmatics.BidirectionalOT.Basic

/-!
# The mutual recursion of the two principles

In the weak version of bidirection as [blutner-2000] states it, the speaker's side is evaluated
against the pairs the hearer's side keeps and the hearer's against those the speaker's keeps: `Q`
collects the pairs that `I` does not block for the speaker, the Q-principle, and `I` the pairs
that `Q` does not block for the hearer, the I-principle.

The recursion has a solution for every pair of preferences, as a fixed point of a monotone map.
When each of the two has a transitive preference well-founded on the generator, the two sides of
a solution meet in a stable set of the generator. So a stable set exists even where the
preference of either is not well-founded, and the speaker and the hearer rank the pairs against
each other; it is then a stable matching of forms with meanings, and need not be the only one.

## Main definitions

* `BidirectionalOT.IsWeakSolution`: a solution of the mutual recursion.

## Main results

* `BidirectionalOT.IsWeakSolution.eq_of_forall_not_hearer`: when the hearer has no preferences,
  the mutual recursion is one step of the speaker's side.
* `BidirectionalOT.IsWeakSolution.unique`: a well-founded preference gives the mutual recursion at
  most one solution.
* `BidirectionalOT.IsWeakSolution.isStableSet_inter`: when each of the two has a transitive and
  well-founded preference, the pairs satisfying both principles are a stable set.
* `BidirectionalOT.exists_isStableSet`: a stable set then exists.
* `BidirectionalOT.isStableSet_iff_exists_isWeakSolution`: the stable sets are then exactly the
  sets in which the two sides of a solution meet.
* `BidirectionalOT.IsWeakSolution.inter_eq_superoptimalSet`: when the preference of either is
  well-founded as well, the pairs satisfying both principles are the super-optimal pairs.

## References

* [blutner-2000]
* [jaeger-2002]
* [gale-shapley-1962]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual Relation
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Blutner's mutual recursion -/

section Weak

variable (pairs : Set (F × M)) (P : Preferences F M)

/-- In the weak version of bidirection `Q` collects the pairs that `I` does not block for the
speaker and `I` the pairs that `Q` does not block for the hearer. -/
def IsWeakSolution (Q I : Set (F × M)) : Prop :=
  undominated P.speaker pairs I = Q ∧ undominated P.hearer pairs Q = I

theorem exists_isWeakSolution : ∃ Q I, IsWeakSolution pairs P Q I :=
  let Φ : Set (F × M) →o Set (F × M) :=
    ⟨undominated P.speaker pairs ∘ undominated P.hearer pairs,
      (undominated_antitone _ pairs).comp (undominated_antitone _ pairs)⟩
  ⟨Φ.gfp, undominated P.hearer pairs Φ.gfp, Φ.map_gfp, rfl⟩

namespace IsWeakSolution

variable {pairs P} {Q I Q' I' : Set (F × M)} {p : F × M}

theorem mem_left (h : IsWeakSolution pairs P Q I) :
    p ∈ Q ↔ p ∈ pairs ∧ ¬ Dominates P.speaker I p := by
  rw [← h.1, mem_undominated]

theorem mem_right (h : IsWeakSolution pairs P Q I) :
    p ∈ I ↔ p ∈ pairs ∧ ¬ Dominates P.hearer Q p := by
  rw [← h.2, mem_undominated]

theorem left_subset (h : IsWeakSolution pairs P Q I) : Q ⊆ pairs := fun _ hx ↦ (h.mem_left.1 hx).1

theorem right_subset (h : IsWeakSolution pairs P Q I) : I ⊆ pairs := fun _ hx ↦ (h.mem_right.1 hx).1

theorem strongOptimalSet_subset_inter (h : IsWeakSolution pairs P Q I) :
    strongOptimalSet pairs P ⊆ Q ∩ I := fun _ hp ↦
  ⟨h.mem_left.2 ⟨hp.1, fun hb ↦ hp.2 ((dominates_any_iff ..).2 (.inl (hb.mono h.right_subset)))⟩,
    h.mem_right.2 ⟨hp.1, fun hb ↦ hp.2 ((dominates_any_iff ..).2 (.inr (hb.mono h.left_subset)))⟩⟩

/-- When the hearer has no preferences, the hearer's side keeps the whole generator and the
speaker's side the strongly optimal pairs. -/
theorem eq_of_forall_not_hearer (hh : ∀ q p, ¬ P.hearer q p) (h : IsWeakSolution pairs P Q I) :
    I = pairs ∧ Q = strongOptimalSet pairs P := by
  have hI : I = pairs := by
    rw [← h.2]
    exact Set.ext fun p ↦ and_iff_left fun ⟨q, _, hq⟩ ↦ hh q p hq
  refine ⟨hI, ?_⟩
  rw [← h.1, hI]
  exact Set.ext fun p ↦ and_congr_right fun _ ↦ not_congr
    ⟨fun hb ↦ (dominates_any_iff ..).2 (.inl hb),
      fun hb ↦ ((dominates_any_iff ..).1 hb).resolve_right fun ⟨q, _, hq⟩ ↦ hh q p hq⟩

/-- With a well-founded preference, the mutual recursion has at most one solution: a
disagreement with no disagreement preferred to it is decided by the agreement below it. -/
theorem unique (hwf : pairs.WellFoundedOn P.any) (h : IsWeakSolution pairs P Q I)
    (h' : IsWeakSolution pairs P Q' I') : Q = Q' ∧ I = I' := by
  suffices hall : ∀ p, (p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I') from
    ⟨Set.ext fun p ↦ (hall p).1, Set.ext fun p ↦ (hall p).2⟩
  by_contra hne
  have hD : {p | ¬ ((p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I'))}.Nonempty := not_forall.1 hne
  have hDp : {p | ¬ ((p ∈ Q ↔ p ∈ Q') ∧ (p ∈ I ↔ p ∈ I'))} ⊆ pairs := fun p hp ↦
    by_contra fun hpG ↦ hp ⟨by simp [h.mem_left, h'.mem_left, hpG],
      by simp [h.mem_right, h'.mem_right, hpG]⟩
  obtain ⟨p, hp, hmin⟩ := hwf.exists_forall_not hDp hD
  have hbelow : ∀ q, P.any q p → (q ∈ Q ↔ q ∈ Q') ∧ (q ∈ I ↔ q ∈ I') :=
    fun q hq ↦ not_not.1 fun hn ↦ hmin q hn hq
  exact hp ⟨by rw [h.mem_left, h'.mem_left, dominates_congr fun q hq ↦ (hbelow q (.inl hq)).2],
    by rw [h.mem_right, h'.mem_right, dominates_congr fun q hq ↦ (hbelow q (.inr hq)).1]⟩

/-- Along a transitive relation, `B` and `A ∩ B` block the same pairs, where `A` is what `B` leaves
unblocked: a blocker in `B` with no blocker in `B` preferred to it is itself unblocked by `B`. -/
private theorem dominates_inter_iff {r : F × M → F × M → Prop} [IsTrans (F × M) r]
    (hwf : pairs.WellFoundedOn r) {A B : Set (F × M)} (hA : undominated r pairs B = A)
    (hB : B ⊆ pairs) : Dominates r (A ∩ B) p ↔ Dominates r B p := by
  refine ⟨.mono Set.inter_subset_right, fun hb ↦ ?_⟩
  obtain ⟨q, ⟨hqB, hqp⟩, hmin⟩ := hwf.exists_forall_not (s := {q ∈ B | r q p})
    ((Set.sep_subset _ _).trans hB) hb
  exact ⟨q, ⟨hA ▸ ⟨hB hqB, fun ⟨s, hsB, hsq⟩ ↦ hmin s ⟨hsB, _root_.trans hsq hqp⟩ hsq⟩, hqB⟩, hqp⟩

variable [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]

/-- When each of the two has a transitive preference well-founded on the generator, the pairs
satisfying both principles are a stable set of the generator under the preference of either. The
preference of either need not be well-founded. -/
theorem isStableSet_inter (hs : pairs.WellFoundedOn P.speaker)
    (hh : pairs.WellFoundedOn P.hearer) (h : IsWeakSolution pairs P Q I) :
    IsStableSet P.any pairs (Q ∩ I) := by
  change undominated P.any pairs (Q ∩ I) = Q ∩ I
  ext p
  have hq := dominates_inter_iff (r := P.speaker) (p := p) hs h.1 h.right_subset
  have hi := dominates_inter_iff (r := P.hearer) (p := p) hh h.2 h.left_subset
  rw [Set.inter_comm] at hi
  simp only [mem_undominated, Set.mem_inter_iff, h.mem_left, h.mem_right, dominates_any_iff,
    not_or, hq, hi]
  tauto

/-- When each of the two has transitive preferences and preference is well-founded on the
generator, the pairs satisfying both principles of the mutual recursion are exactly the
super-optimal pairs. -/
theorem inter_eq_superoptimalSet (hwf : pairs.WellFoundedOn P.any)
    (h : IsWeakSolution pairs P Q I) : Q ∩ I = superoptimalSet pairs P :=
  eq_superoptimalSet_of_isStableSet pairs P hwf
    (h.isStableSet_inter (hwf.mono (fun _ _ ↦ Or.inl) subset_rfl)
      (hwf.mono (fun _ _ ↦ Or.inr) subset_rfl))

end IsWeakSolution

/-- A stable set exists whenever each of the two has a transitive preference well-founded on the
generator, as when each ranks finitely many pairs: the mutual recursion has a solution for every
pair of preferences, and its two sides meet in a stable set. -/
theorem exists_isStableSet [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]
    (hs : pairs.WellFoundedOn P.speaker) (hh : pairs.WellFoundedOn P.hearer) :
    ∃ V, IsStableSet P.any pairs V :=
  let ⟨_, _, h⟩ := exists_isWeakSolution pairs P
  ⟨_, h.isStableSet_inter hs hh⟩

variable {pairs P} in
/-- When each of the two has a transitive preference, every stable set of the generator is where
the two sides of a solution of the mutual recursion meet: the hearer's side is what the stable
set leaves unblocked for the hearer. -/
theorem exists_isWeakSolution_inter_eq [IsTrans (F × M) P.speaker] [IsTrans (F × M) P.hearer]
    {V : Set (F × M)} (hV : IsStableSet P.any pairs V) :
    ∃ Q I, IsWeakSolution pairs P Q I ∧ Q ∩ I = V := by
  obtain ⟨hVG, hint, hext⟩ := isStableSet_iff.1 hV
  have hVI : V ⊆ undominated P.hearer pairs V := fun p hp ↦
    ⟨hVG hp, fun hd ↦ hint p hp ((dominates_any_iff P).2 (.inr hd))⟩
  have hinter : undominated P.speaker pairs (undominated P.hearer pairs V) ∩
      undominated P.hearer pairs V = V := by
    ext p
    refine ⟨fun ⟨hpQ, hpI⟩ ↦ not_not.1 fun hpV ↦ ?_, fun hp ↦ ⟨⟨hVG hp, ?_⟩, hVI hp⟩⟩
    · rcases (dominates_any_iff P).1 (hext p hpI.1 hpV) with hd | hd
      · exact hpQ.2 (hd.mono hVI)
      · exact hpI.2 hd
    · rintro ⟨q, hqI, hqp⟩
      refine hint p hp ((dominates_any_iff P).2 (.inl ?_))
      by_cases hqV : q ∈ V
      · exact ⟨q, hqV, hqp⟩
      · rcases (dominates_any_iff P).1 (hext q hqI.1 hqV) with ⟨v, hv, hvq⟩ | hd
        · exact ⟨v, hv, _root_.trans hvq hqp⟩
        · exact absurd hd hqI.2
  have hmem : ∀ {x}, x ∈ V ↔ x ∈ undominated P.speaker pairs (undominated P.hearer pairs V) ∧
      x ∈ undominated P.hearer pairs V := fun {x} ↦ by rw [← Set.mem_inter_iff, hinter]
  refine ⟨_, _, ⟨rfl, ?_⟩, hinter⟩
  ext p
  refine ⟨fun hp ↦ ⟨hp.1, fun ⟨v, hv, hvp⟩ ↦ hp.2 ⟨v, ?_, hvp⟩⟩, fun hp ↦ ⟨hp.1, ?_⟩⟩
  · exact (hmem.1 hv).1
  · rintro ⟨q, hqQ, hqp⟩
    have hqI : q ∈ undominated P.hearer pairs V :=
      ⟨hqQ.1, fun ⟨v, hv, hvq⟩ ↦ hp.2 ⟨v, hv, _root_.trans hvq hqp⟩⟩
    exact hp.2 ⟨q, hmem.2 ⟨hqQ, hqI⟩, hqp⟩

variable {pairs P} in
/-- When each of the two has a transitive preference well-founded on the generator, the stable
sets of the generator are exactly the sets in which the two sides of a solution of the mutual
recursion meet. -/
theorem isStableSet_iff_exists_isWeakSolution [IsTrans (F × M) P.speaker]
    [IsTrans (F × M) P.hearer] (hs : pairs.WellFoundedOn P.speaker)
    (hh : pairs.WellFoundedOn P.hearer) {V : Set (F × M)} :
    IsStableSet P.any pairs V ↔ ∃ Q I, IsWeakSolution pairs P Q I ∧ Q ∩ I = V :=
  ⟨exists_isWeakSolution_inter_eq, fun ⟨_, _, h, hV⟩ ↦ hV ▸ h.isStableSet_inter hs hh⟩

/-- A finite generator has a stable set under any two strict rankings, by the speaker and by the
hearer. -/
theorem exists_isStableSet_of_finite [IsStrictOrder (F × M) P.speaker]
    [IsStrictOrder (F × M) P.hearer] (h : pairs.Finite) : ∃ V, IsStableSet P.any pairs V :=
  exists_isStableSet pairs P h.wellFoundedOn h.wellFoundedOn

end Weak

end BidirectionalOT
