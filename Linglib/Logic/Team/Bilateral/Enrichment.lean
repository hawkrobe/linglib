module

public import Linglib.Logic.Team.Bilateral.Semantics

/-!
# Pragmatic enrichment in bilateral state-based modal logic

The pragmatic enrichment `[α]⁺` of a classical formula conjoins the non-emptiness atom `NE` to
each of its subformulas, so that a state supports an enriched formula only when every subformula
is witnessed by a non-empty state. Enrichment strengthens a classical formula in both
polarities. Its effect shows on disjunctions: a state supporting an enriched disjunction splits
into two non-empty parts, one supporting each disjunct.

## Main definitions

* `Bilateral.Formula.enrich`: the enrichment function.

## Main results

* `Bilateral.den_enrich_subset`: enrichment strengthens a classical formula in both polarities.
* `Bilateral.nonempty_of_support_enrich`: only non-empty states support an enriched formula.
* `Bilateral.pro_enrich_disj_subset`: an enriched disjunction is supported only by the unions of a
  non-empty state supporting one disjunct with a non-empty state supporting the other.

## Implementation notes

The source defines enrichment on classical formulas without `⊥`. Here it is total: `NE` is sent to
itself and `⊥` to `⊥ ∧ NE`, which no state supports.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped SetFamily Bilattice

namespace Bilateral

open Team ModalLogic

variable {W Atom : Type*}

/-- The pragmatic enrichment `[φ]⁺` conjoins `NE` to every subformula of `φ` ([aloni-2022]
Definition 6). -/
def Formula.enrich : Formula Atom → Formula Atom
  | .atom p => .conj (.atom p) .ne
  | .bot => .conj .bot .ne
  | .ne => .ne
  | .neg φ => .conj (.neg φ.enrich) .ne
  | .conj φ ψ => .conj (.conj φ.enrich ψ.enrich) .ne
  | .disj φ ψ => .conj (.disj φ.enrich ψ.enrich) .ne
  | .poss φ => .conj (.poss φ.enrich) .ne

variable [DecidableEq W] {M : KripkeModel W Atom} {φ ψ : Formula Atom} {s : Finset W}

theorem nonempty_of_support_enrich (h : support M φ.enrich s) : s.Nonempty := by
  cases φ with
  | ne => exact h
  | _ => exact h.2

/-- Enrichment strengthens a classical formula in both polarities ([aloni-2022] Fact 1). -/
theorem den_enrich_subset : ∀ {φ : Formula Atom}, φ.IsClassical →
    (φ.enrich.den M).pro ⊆ (φ.den M).pro ∧ (φ.enrich.den M).con ⊆ (φ.den M).con
  | .atom _, _ => ⟨fun _ h ↦ h.1, fun _ h ↦ antiSupport_conj_ne.1 h⟩
  | .bot, _ => ⟨fun _ h ↦ h.1, fun _ h ↦ antiSupport_conj_ne.1 h⟩
  | .ne, h => h.elim
  | .neg φ, h =>
    have ih := den_enrich_subset (φ := φ) h
    ⟨fun _ hs ↦ ih.2 hs.1, fun _ hs ↦ ih.1 (antiSupport_conj_ne.1 hs)⟩
  | .conj φ ψ, h =>
    have ih₁ := den_enrich_subset (φ := φ) h.1
    have ih₂ := den_enrich_subset (φ := ψ) h.2
    ⟨fun _ hs ↦ ⟨ih₁.1 hs.1.1, ih₂.1 hs.1.2⟩,
      fun _ hs ↦ Set.sups_subset ih₁.2 ih₂.2 (antiSupport_conj_ne.1 hs)⟩
  | .disj φ ψ, h =>
    have ih₁ := den_enrich_subset (φ := φ) h.1
    have ih₂ := den_enrich_subset (φ := ψ) h.2
    ⟨fun _ hs ↦ Set.sups_subset ih₁.1 ih₂.1 hs.1,
      fun _ hs ↦ ⟨ih₁.2 (antiSupport_conj_ne.1 hs).1, ih₂.2 (antiSupport_conj_ne.1 hs).2⟩⟩
  | .poss φ, h =>
    have ih := den_enrich_subset (φ := φ) h
    ⟨fun _ hs ↦ poss_mono ih.1 hs.1, fun _ hs w hw ↦ ih.2 (antiSupport_conj_ne.1 hs w hw)⟩

theorem support_of_support_enrich (h : φ.IsClassical) (hs : support M φ.enrich s) :
    support M φ s :=
  (den_enrich_subset h).1 hs

theorem antiSupport_of_antiSupport_enrich (h : φ.IsClassical) (hs : antiSupport M φ.enrich s) :
    antiSupport M φ s :=
  (den_enrich_subset h).2 hs

/-- An enriched disjunction is supported only by the unions of a non-empty state supporting one
disjunct with a non-empty state supporting the other. -/
theorem pro_enrich_disj_subset (hφ : φ.IsClassical) (hψ : ψ.IsClassical) :
    ((Formula.disj φ ψ).enrich.den M).pro ⊆
      ((φ.den M).pro ∩ ne) ⊻ ((ψ.den M).pro ∩ ne) := fun _ h ↦
  Set.sups_subset (s₂ := (φ.den M).pro ∩ ne) (t₂ := (ψ.den M).pro ∩ ne)
    (fun _ h ↦ ⟨support_of_support_enrich hφ h, nonempty_of_support_enrich h⟩)
    (fun _ h ↦ ⟨support_of_support_enrich hψ h, nonempty_of_support_enrich h⟩) h.1

end Bilateral
