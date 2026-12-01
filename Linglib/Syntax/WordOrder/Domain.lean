/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.UpperLower.Closure

/-!
# Processing domains

A relation among the words of a sentence, such as the combination of a mother's immediate
constituents or the dependency of one word on another, is processed in a domain: the smallest
connected sequence of words that holds the words the relation needs. For a set `s` of positions
this is the set of positions lying between two members of `s`, the intersection of the upper and
the lower closure of `s`. The domain of two words is the unordered interval between them, and a
nonempty domain is the closed interval from its first position to its last.

## Main definitions

* `WordOrder.domain`: the positions between two members of a set of positions.

## Main results

* `WordOrder.coe_domain`: the domain is the upper closure intersected with the lower closure.
* `WordOrder.domain_pair`: the domain of two positions is the unordered interval between them.
* `WordOrder.domain_eq_Icc`: a nonempty domain runs from its first position to its last.

## References

* [hawkins-2004]
* [hawkins-2014]
-/

@[expose] public section

namespace WordOrder

open Finset

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] {s t : Finset ι} {x v w : ι}

/-- The domain of a relation among the words at the positions `s` is the smallest connected
sequence of positions containing them. -/
def domain (s : Finset ι) : Finset ι := s.biUnion fun a ↦ s.biUnion fun b ↦ Icc a b

theorem mem_domain : x ∈ domain s ↔ (∃ a ∈ s, a ≤ x) ∧ ∃ b ∈ s, x ≤ b := by
  simp only [domain, mem_biUnion, mem_Icc]
  exact ⟨fun ⟨a, ha, b, hb, h₁, h₂⟩ ↦ ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩,
    fun ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩ ↦ ⟨a, ha, b, hb, h₁, h₂⟩⟩

theorem coe_domain (s : Finset ι) :
    (domain s : Set ι) = ↑(upperClosure (s : Set ι)) ∩ ↑(lowerClosure (s : Set ι)) := by
  ext x
  simp [mem_domain]

theorem ordConnected_domain (s : Finset ι) : (domain s : Set ι).OrdConnected := by
  rw [coe_domain]
  exact (UpperSet.upper _).ordConnected.inter (LowerSet.lower _).ordConnected

theorem subset_domain (s : Finset ι) : s ⊆ domain s := fun x hx ↦
  mem_domain.2 ⟨⟨x, hx, le_rfl⟩, x, hx, le_rfl⟩

@[gcongr]
theorem domain_mono (h : s ⊆ t) : domain s ⊆ domain t := fun _ hx ↦
  mem_domain.2 ((mem_domain.1 hx).imp (fun ⟨a, ha, h'⟩ ↦ ⟨a, h ha, h'⟩)
    fun ⟨b, hb, h'⟩ ↦ ⟨b, h hb, h'⟩)

@[simp] theorem domain_empty : domain (∅ : Finset ι) = ∅ := rfl

@[simp] theorem domain_Icc (a b : ι) : domain (Icc a b) = Icc a b :=
  (subset_domain _).antisymm' fun x hx ↦ by
    obtain ⟨⟨a', ha', h₁⟩, b', hb', h₂⟩ := mem_domain.1 hx
    exact mem_Icc.2 ⟨(mem_Icc.1 ha').1.trans h₁, h₂.trans (mem_Icc.1 hb').2⟩

theorem domain_eq_Icc (h : s.Nonempty) : domain s = Icc (s.min' h) (s.max' h) := by
  ext x
  rw [mem_domain, mem_Icc]
  exact ⟨fun ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩ ↦ ⟨(s.min'_le a ha).trans h₁, h₂.trans (s.le_max' b hb)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨_, s.min'_mem h, h₁⟩, _, s.max'_mem h, h₂⟩⟩

@[simp] theorem domain_domain (s : Finset ι) : domain (domain s) = domain s := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · rfl
  · rw [domain_eq_Icc h, domain_Icc]

@[simp] theorem domain_pair (v w : ι) : domain {v, w} = uIcc v w := by
  ext x
  simp [mem_domain, mem_uIcc, inf_le_iff, le_sup_iff]

@[simp] theorem domain_singleton (v : ι) : domain {v} = {v} := by
  simpa using domain_pair v v

theorem card_domain_pair_nat (v w : ℕ) : #(domain {v, w}) = Nat.dist v w + 1 := by
  rw [domain_pair, Nat.card_uIcc, Nat.dist]
  omega

theorem card_domain_pair_fin {n : ℕ} (v w : Fin n) : #(domain {v, w}) = Nat.dist v w + 1 := by
  rw [domain_pair, Fin.card_uIcc, Nat.dist]
  omega

end WordOrder
