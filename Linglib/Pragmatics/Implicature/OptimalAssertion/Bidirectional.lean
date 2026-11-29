module

public import Linglib.Pragmatics.BidirectionalOT.Recursion
public import Linglib.Pragmatics.Implicature.OptimalAssertion

/-!
# Optimal assertions and bidirectional optimality

An assertion and the information state of its speaker make a form-meaning pair. We take as
generator the pairs `(φ, s)` of an alternative `φ` and a state `s` with `s ⊆ φ`, the Maxim of
Quality, and as harmony the assertion itself, a stronger proposition being more harmonic. The
speaker then prefers a stronger alternative she is certain of, and the hearer has no preferences,
since the pairs of one form are equally harmonic. Strong bidirection, the mutual recursion and
weak bidirection therefore all keep the same pairs, the optimal assertions.

## Main definitions

* `Implicature.admissiblePairs`: the generator, the alternatives paired with the states of the
  speakers who are certain of them.

## Main results

* `Implicature.mem_strongOptimalSet_admissiblePairs`: the strongly optimal pairs are the optimal
  assertions among the alternatives, each with a state in which it is optimal.
* `Implicature.IsWeakSolution.eq_strongOptimalSet_admissiblePairs`: the speaker's side of the
  mutual recursion keeps the strongly optimal pairs.
* `Implicature.superoptimalSet_admissiblePairs`: when strength is well-founded on the
  alternatives, the super-optimal pairs are the strongly optimal ones.

## References

* [blutner-2000]
* [horn-1984]
* [spector-2007]
-/

@[expose] public section

namespace Implicature

open BidirectionalOT BidirectionalOT.Preferences Set

variable {W : Type*} {alts : Set (Set W)} {φ s : Set W}

/-- The alternatives paired with the states of the speakers who are certain of them. -/
def admissiblePairs (alts : Set (Set W)) : Set (Set W × Set W) := {p | p.1 ∈ alts ∧ p.2 ⊆ p.1}

@[simp] theorem mem_admissiblePairs : (φ, s) ∈ admissiblePairs alts ↔ φ ∈ alts ∧ s ⊆ φ := .rfl

/-- With strength as harmony the hearer has no preferences. -/
theorem not_hearer_ofHarmony_fst (q p : Set W × Set W) :
    ¬ (ofHarmony (Prod.fst : Set W × Set W → Set W)).hearer q p :=
  fun ⟨h, hlt⟩ ↦ hlt.ne h

/-- The strongly optimal pairs, with strength as harmony, are the optimal assertions among the
alternatives, each with a state in which it is optimal. -/
theorem mem_strongOptimalSet_admissiblePairs :
    (φ, s) ∈ strongOptimalSet (admissiblePairs alts) (ofHarmony Prod.fst) ↔
      φ ∈ alts ∧ IsOptimalAssertion alts φ s := by
  rw [mem_strongOptimalSet, isOptimalAssertion_iff]
  refine ⟨fun ⟨⟨hφ, hs⟩, hsp, _⟩ ↦ ⟨hφ, hs, fun ψ hψ hsψ hlt ↦ hsp (ψ, s) ⟨hψ, hsψ⟩ ⟨rfl, hlt⟩⟩,
    fun ⟨hφ, hs, hq⟩ ↦ ⟨⟨hφ, hs⟩, fun ⟨ψ, t⟩ hψ ⟨hc, hlt⟩ ↦ ?_,
      fun q _ ↦ not_hearer_ofHarmony_fst q _⟩⟩
  obtain rfl : t = s := hc
  exact hq ψ hψ.1 hψ.2 hlt

/-- The mutual recursion of the two principles is one step of the speaker's side. -/
theorem IsWeakSolution.eq_strongOptimalSet_admissiblePairs {Q I : Set (Set W × Set W)}
    (h : IsWeakSolution (admissiblePairs alts) (ofHarmony Prod.fst) Q I) :
    I = admissiblePairs alts ∧ Q = strongOptimalSet (admissiblePairs alts) (ofHarmony Prod.fst) :=
  h.eq_of_forall_not_hearer not_hearer_ofHarmony_fst

/-- When strength is well-founded on the alternatives, weak bidirection keeps the strongly optimal
pairs only. -/
theorem superoptimalSet_admissiblePairs (h : (Prod.fst '' admissiblePairs alts).IsWF) :
    superoptimalSet (admissiblePairs alts) (ofHarmony Prod.fst) =
      strongOptimalSet (admissiblePairs alts) (ofHarmony Prod.fst) :=
  superoptimalSet_eq_strongOptimalSet (fun a b c hab hbc ↦ .inl (_root_.trans
    (hab.resolve_right (not_hearer_ofHarmony_fst a b))
    (hbc.resolve_right (not_hearer_ofHarmony_fst b c)))) (wellFoundedOn_ofHarmony h)

end Implicature
