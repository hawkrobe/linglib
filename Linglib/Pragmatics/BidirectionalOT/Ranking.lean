module

public import Linglib.Phonology.OptimalityTheory.Evaluation
public import Linglib.Pragmatics.BidirectionalOT.Preferences

/-!
# The two sides of a ranking

Under a ranking of constraints the harmony of a candidate is its violation profile, and the
optimal candidates of a finite set are those of least profile. They are the candidates that the
set does not block, a candidate of lower profile being preferred. When the candidates are
form-meaning pairs, the hearer's side of the evaluation keeps a pair exactly when it is optimal
among the pairs of its form, which is the evaluation of an input's outputs in optimality theory,
and the speaker's side when it is optimal among the pairs of its meaning.

## Main results

* `BidirectionalOT.coe_optimal`: the optimal candidates under a ranking are the unblocked ones.
* `BidirectionalOT.mem_unblockedSet_hearer_iff`, `BidirectionalOT.mem_unblockedSet_speaker_iff`:
  each side of the preferences of a ranking keeps the pairs optimal among those of their form, or
  of their meaning.

## References

* [prince-smolensky-1993]
* [blutner-2000]
* [jaeger-2002]
-/

@[expose] public section

namespace BidirectionalOT

open OptimalityTheory Preferences

variable {C ι F M : Type*} {n : ℕ} (σ : Ranking.Enumeration ι n)

/-- The optimal candidates under a ranking are those no candidate of lower profile blocks. -/
theorem coe_optimal (T : Tableau C ι) (s : Finset C) :
    (↑(σ.optimal T s) : Set C) =
      unblockedSet (fun d c ↦ σ.profile T d < σ.profile T c) ↑s ↑s := by
  ext c
  simp only [Finset.mem_coe, Ranking.Enumeration.mem_optimal_iff, mem_unblockedSet, Blocks,
    not_exists, not_and, not_lt]

variable (T : Tableau (F × M) ι) (pairs : Finset (F × M)) {p : F × M}

/-- The hearer's side keeps a pair exactly when it is optimal among the pairs of its form. -/
theorem mem_unblockedSet_hearer_iff [DecidableEq F] :
    p ∈ unblockedSet (ofHarmony (σ.profile T)).hearer ↑pairs ↑pairs ↔
      p ∈ σ.optimal T (pairs.filter (·.1 = p.1)) := by
  rw [Ranking.Enumeration.mem_optimal_iff, Finset.mem_filter]
  exact ⟨fun ⟨hp, hb⟩ ↦ ⟨⟨hp, rfl⟩, fun d hd ↦ not_lt.1 fun hlt ↦
      hb ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2, hlt⟩⟩,
    fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, fun ⟨q, hq, hc, hlt⟩ ↦
      (h q (Finset.mem_filter.2 ⟨hq, hc⟩)).not_gt hlt⟩⟩

/-- The speaker's side keeps a pair exactly when it is optimal among the pairs of its meaning. -/
theorem mem_unblockedSet_speaker_iff [DecidableEq M] :
    p ∈ unblockedSet (ofHarmony (σ.profile T)).speaker ↑pairs ↑pairs ↔
      p ∈ σ.optimal T (pairs.filter (·.2 = p.2)) := by
  rw [Ranking.Enumeration.mem_optimal_iff, Finset.mem_filter]
  exact ⟨fun ⟨hp, hb⟩ ↦ ⟨⟨hp, rfl⟩, fun d hd ↦ not_lt.1 fun hlt ↦
      hb ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2, hlt⟩⟩,
    fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, fun ⟨q, hq, hc, hlt⟩ ↦
      (h q (Finset.mem_filter.2 ⟨hq, hc⟩)).not_gt hlt⟩⟩

end BidirectionalOT
