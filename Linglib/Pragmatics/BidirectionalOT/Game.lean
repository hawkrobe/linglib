module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Linglib.Pragmatics.SignalingGame.Equilibrium
public import Mathlib.Tactic.DeriveFintype

/-!
# Interpretation games

An interpretation game is played by a speaker, who chooses a form, and a hearer, who chooses a
meaning, so that a combination of their strategies is a form-meaning pair. With a harmony as the
payoff of both, the equilibria of the game are the strongly optimal pairs of the full generator,
and one exists whenever the harmonies are well-founded.

## Main definitions

* `BidirectionalOT.Player`, `BidirectionalOT.Action`: the two players and what each chooses.
* `BidirectionalOT.profileEquiv`: a combination of strategies is a pair.
* `BidirectionalOT.payoff`: both players are paid the harmony of the pair.

## Main results

* `BidirectionalOT.isEquilibrium_payoff_iff`: a combination is an equilibrium exactly when its
  pair is strongly optimal.
* `BidirectionalOT.exists_isEquilibrium`: a game with well-founded harmonies has an equilibrium.

## Implementation notes

A linear order on harmonies is assumed, so that not being less harmonic is being at least as
harmonic: an equilibrium compares payoffs by `≤` and blocking by `<`.

## References

* [dekker-van-rooy-2000]
* [osborne-rubinstein-1994]
-/

@[expose] public section

namespace BidirectionalOT

open Preferences SignalingGame Set OrderDual

universe u

variable {F M : Type u} {α : Type*}

/-! ### Interpretation games -/

/-- The two players of an interpretation game. -/
inductive Player where
  | speaker
  | hearer
  deriving DecidableEq, Fintype

/-- The other player. -/
def Player.other : Player → Player
  | .speaker => .hearer
  | .hearer => .speaker

/-- The speaker chooses a representation and the hearer a meaning. -/
abbrev Action (F M : Type u) : Player → Type u
  | .speaker => F
  | .hearer => M

/-- A profile of an interpretation game is a representation-meaning pair. -/
def profileEquiv : (∀ i, Action F M i) ≃ F × M where
  toFun a := (a .speaker, a .hearer)
  invFun p
    | .speaker => p.1
    | .hearer => p.2
  left_inv a := by funext i; cases i <;> rfl
  right_inv _ := rfl

@[simp] theorem profileEquiv_update_speaker (a : ∀ i, Action F M i) (r : F) :
    profileEquiv (Function.update a .speaker r) = (r, a .hearer) := rfl

@[simp] theorem profileEquiv_update_hearer (a : ∀ i, Action F M i) (m : M) :
    profileEquiv (Function.update a .hearer m) = (a .speaker, m) := rfl

/-- Both players are paid the harmony of the pair, a more harmonic pair paying more. -/
def payoff (f : F × M → α) (_ : Player) (a : ∀ i, Action F M i) : αᵒᵈ :=
  toDual (f (profileEquiv a))

section Strong

variable [LinearOrder α] {f : F × M → α} {a : ∀ i, Action F M i}

/-- A profile is strongly optimal if and only if it is a Nash equilibrium of the game both
players of which are paid the harmony: Observation 1 of [dekker-van-rooy-2000]. -/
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

/-- An interpretation game with well-founded harmonies has a Nash equilibrium: Observation 2 of
[dekker-van-rooy-2000]. -/
theorem exists_isEquilibrium [Nonempty F] [Nonempty M] (hf : (f '' univ).IsWF) :
    ∃ a : ∀ i, Action F M i, IsEquilibrium (payoff f) a := by
  obtain ⟨p, -, hp⟩ := hf.exists_forall_not_lt univ_nonempty
  refine ⟨profileEquiv.symm p, isEquilibrium_payoff_iff.2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact mem_strongOptimalSet.2
    ⟨trivial, fun q _ h ↦ hp q trivial h.2, fun q _ h ↦ hp q trivial h.2⟩

end Strong

end BidirectionalOT
