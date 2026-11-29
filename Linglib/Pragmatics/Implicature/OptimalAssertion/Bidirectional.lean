module

public import Linglib.Pragmatics.Bidirectional
public import Linglib.Pragmatics.Implicature.OptimalAssertion

/-!
# Optimal assertions and bidirectional optimality

An assertion and the information state of its speaker make a form-meaning pair. We take as
generator the pairs `(φ, s)` of an alternative `φ` and a state `s` with `s ⊆ φ`, the Maxim of
Quality, and as harmony the assertion itself, a stronger proposition being more harmonic. The
Q-principle then blocks a pair by a stronger alternative the speaker is certain of, and the
I-principle blocks nothing, since the pairs of one form are equally harmonic.

## Main definitions

* `Implicature.admissiblePairs`: the generator, the alternatives paired with the states of the
  speakers who are certain of them.

## Main results

* `Implicature.mem_strongOptimalSet_admissiblePairs`: the strongly optimal pairs are the optimal
  assertions among the alternatives, each with a state in which it is optimal.
* `Implicature.superoptimalSet_admissiblePairs`: when strength is well-founded on the
  alternatives, the super-optimal pairs are the strongly optimal ones, so that weak bidirection
  adds nothing to the Maxim of Quantity.

## References

* [blutner-2000]
* [horn-1984]
* [spector-2007]
-/

@[expose] public section

namespace Implicature

open BidirectionalOT Set

variable {W : Type*} {alts : Set (Set W)} {φ s : Set W}

/-- The alternatives paired with the states of the speakers who are certain of them. -/
def admissiblePairs (alts : Set (Set W)) : Set (Set W × Set W) := {p | p.1 ∈ alts ∧ p.2 ⊆ p.1}

@[simp] theorem mem_admissiblePairs : (φ, s) ∈ admissiblePairs alts ↔ φ ∈ alts ∧ s ⊆ φ := .rfl

/-- The strongly optimal pairs, with strength as harmony, are the optimal assertions among the
alternatives, each with a state in which it is optimal. -/
theorem mem_strongOptimalSet_admissiblePairs :
    (φ, s) ∈ strongOptimalSet (admissiblePairs alts) Prod.fst ↔
      φ ∈ alts ∧ IsOptimalAssertion alts φ s := by
  rw [isOptimalAssertion_iff, strongOptimalSet, mem_unblockedSet, mem_admissiblePairs]
  refine ⟨fun ⟨⟨hφ, hs⟩, hb⟩ ↦ ⟨hφ, hs, fun ψ hψ hsψ hlt ↦
      hb ⟨(ψ, s), mem_admissiblePairs.2 ⟨hψ, hsψ⟩, .inr rfl, hlt⟩⟩,
    fun ⟨hφ, hs, hq⟩ ↦ ⟨⟨hφ, hs⟩, ?_⟩⟩
  rintro ⟨⟨ψ, t⟩, hψ, hc | hc, hlt⟩
  · obtain rfl : ψ = φ := hc
    exact lt_irrefl _ hlt
  · obtain rfl : t = s := hc
    exact hq ψ (mem_admissiblePairs.1 hψ).1 (mem_admissiblePairs.1 hψ).2 hlt

/-- When strength is well-founded on the alternatives, weak bidirection keeps the strongly optimal
pairs only. -/
theorem superoptimalSet_admissiblePairs (h : (Prod.fst '' admissiblePairs alts).IsWF) :
    superoptimalSet (admissiblePairs alts) Prod.fst =
      strongOptimalSet (admissiblePairs alts) Prod.fst := by
  refine (eq_superoptimalSet_of_isFixedPt _ _ h ?_).symm
  ext p
  rw [mem_unblockedSet]
  refine ⟨fun ⟨hp, hb⟩ ↦ ⟨hp, fun hG ↦ ?_⟩,
    fun hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono (unblockedSet_subset ..))⟩⟩
  obtain ⟨q, ⟨hq, hc, hlt⟩, hmin⟩ := (h.mono (image_mono (sep_subset _ _))).exists_forall_not_lt
    (s := {q ∈ admissiblePairs alts | Competes q p ∧ q.1 < p.1}) hG
  have hqp : SameMeaning q p := hc.resolve_left fun hc ↦ hlt.ne hc
  refine hb ⟨q, ⟨hq, ?_⟩, hc, hlt⟩
  rintro ⟨r, hr, hc | hc, hrq⟩
  · exact hrq.ne hc
  · exact hmin r ⟨hr, .inr (hc.trans hqp), hrq.trans hlt⟩ hrq

end Implicature
