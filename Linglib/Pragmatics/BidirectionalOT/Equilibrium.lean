module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Linglib.Pragmatics.SignalingGame.Equilibrium

/-!
# Strong bidirection as equilibrium

A speaker who chooses a form and a hearer who chooses a meaning play a game whose combinations of
strategies are the form-meaning pairs. When both are paid the harmony of the pair, a more
harmonic pair paying more, the equilibria of the game are the strongly optimal pairs of the full
generator: no player gains by changing her own choice exactly when neither the speaker nor the
hearer prefers a competing pair.

## Main definitions

* `BidirectionalOT.payoff`: the game paying both players the harmony of the pair.

## Main results

* `BidirectionalOT.isEquilibrium_payoff_iff`: the equilibria are the strongly optimal pairs.
* `BidirectionalOT.exists_isEquilibrium`: one exists when the harmonies are well-founded.

## Implementation notes

A linear order on harmonies is assumed, so that not being less harmonic is being at least as
harmonic.

## References

* [dekker-van-rooy-2000]
* [osborne-rubinstein-1994]
-/

@[expose] public section

namespace BidirectionalOT

open Preferences SignalingGame Set OrderDual

universe u

variable {F M : Type u} {α : Type*}

/-- Both players are paid the harmony of the pair, a more harmonic pair paying more. -/
def payoff (f : F × M → α) (_ : Player) (a : ∀ i, Action F M i) : αᵒᵈ :=
  toDual (f (profileEquiv a))

section Strong

variable [LinearOrder α] {f : F × M → α} {a : ∀ i, Action F M i}

/-- A combination of a form and a meaning is an equilibrium of the game paying both players the
harmony exactly when the pair is strongly optimal on the full generator. -/
theorem isEquilibrium_payoff_iff :
    IsEquilibrium (payoff f) a ↔ profileEquiv a ∈ strongOptimalSet univ (ofHarmony f) := by
  rw [mem_strongOptimalSet]
  constructor
  · intro h
    refine ⟨trivial, fun ⟨r, m⟩ _ ⟨hc, hlt⟩ ↦ ?_, fun ⟨r, m⟩ _ ⟨hc, hlt⟩ ↦ ?_⟩
    · obtain rfl : m = a .hearer := hc
      exact hlt.not_ge (h .speaker r)
    · obtain rfl : r = a .speaker := hc
      exact hlt.not_ge (h .hearer m)
  · rintro ⟨-, hs, hh⟩ i x
    cases i
    · exact not_lt.1 fun hlt ↦ hs (x, a .hearer) trivial ⟨rfl, hlt⟩
    · exact not_lt.1 fun hlt ↦ hh (a .speaker, x) trivial ⟨rfl, hlt⟩

/-- The game paying both players the harmony has an equilibrium when the harmonies are
well-founded. -/
theorem exists_isEquilibrium [Nonempty F] [Nonempty M] (hf : (f '' univ).IsWF) :
    ∃ a : ∀ i, Action F M i, IsEquilibrium (payoff f) a := by
  obtain ⟨p, -, hp⟩ := hf.exists_forall_not_lt univ_nonempty
  refine ⟨profileEquiv.symm p, isEquilibrium_payoff_iff.2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact mem_strongOptimalSet.2
    ⟨trivial, fun q _ h ↦ hp q trivial h.2, fun q _ h ↦ hp q trivial h.2⟩

end Strong

end BidirectionalOT
