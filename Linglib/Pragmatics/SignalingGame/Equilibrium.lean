module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.DeriveFintype

/-!
# Equilibria

A game in strategic form has agents `i : ι`, each with a type `A i` of strategies, and a payoff
`u i : (∀ i, A i) → β` for each agent on the combinations of strategies. A combination `a` is an
equilibrium when no agent gains by changing her own strategy alone,
`u i (Function.update a i x) ≤ u i a`. It is a coordination equilibrium when no agent gains by any
one agent's changing hers, and a strict equilibrium when every agent loses by changing her own.

A strict equilibrium and a coordination equilibrium are equilibria. When the agents share one
payoff, the equilibria are the coordination equilibria
(`SignalingGame.isCoordinationEquilibrium_const_iff`), and they include every combination at which
the payoff is greatest (`SignalingGame.isCoordinationEquilibrium_const_of_forall_le`).

For a game between a speaker and a hearer, `SignalingGame.Player` names the two agents,
`SignalingGame.Action` gives the speaker a form to choose and the hearer a meaning, and a
combination of their strategies is a pair of a form and a meaning
(`SignalingGame.profileEquiv`).

## Implementation notes

There is no structure for a game: the predicates take the family of payoffs, where
[osborne-rubinstein-1994] take a preference relation for each player, for any number of
agents, since the audience of a signal may have several members. The strict equilibria are the
proper equilibria of [lewis-1969], who also introduces coordination equilibria.

## References

* [osborne-rubinstein-1994]
* [nash-1951]
* [lewis-1969]
-/

@[expose] public section

open Function

namespace SignalingGame

variable {ι β : Type*} [DecidableEq ι] {A : ι → Type*} {u : ι → (∀ i, A i) → β} {v : (∀ i, A i) → β}
  {a : ∀ i, A i}

section LE

variable [LE β]

/-- A combination of strategies is an equilibrium when no agent gains by changing her own strategy
alone. -/
def IsEquilibrium (u : ι → (∀ i, A i) → β) (a : ∀ i, A i) : Prop :=
  ∀ i (x : A i), u i (update a i x) ≤ u i a

/-- A combination of strategies is a coordination equilibrium when no agent gains by any one
agent's changing her strategy alone. -/
def IsCoordinationEquilibrium (u : ι → (∀ i, A i) → β) (a : ∀ i, A i) : Prop :=
  ∀ i j (x : A j), u i (update a j x) ≤ u i a

theorem IsCoordinationEquilibrium.isEquilibrium (h : IsCoordinationEquilibrium u a) :
    IsEquilibrium u a :=
  fun i ↦ h i i

/-- Under a shared payoff the coordination equilibria are the equilibria. -/
theorem isCoordinationEquilibrium_const_iff :
    IsCoordinationEquilibrium (fun _ : ι ↦ v) a ↔ IsEquilibrium (fun _ : ι ↦ v) a :=
  ⟨IsCoordinationEquilibrium.isEquilibrium, fun h _ j ↦ h j⟩

/-- A combination at which a shared payoff is greatest is a coordination equilibrium. -/
theorem isCoordinationEquilibrium_const_of_forall_le (h : ∀ b, v b ≤ v a) :
    IsCoordinationEquilibrium (fun _ : ι ↦ v) a :=
  fun _ _ _ ↦ h _

end LE

/-- A combination of strategies is a strict equilibrium when every agent loses by changing her own
strategy alone. -/
def IsStrictEquilibrium [LT β] (u : ι → (∀ i, A i) → β) (a : ∀ i, A i) : Prop :=
  ∀ i (x : A i), x ≠ a i → u i (update a i x) < u i a

variable [Preorder β]

theorem IsStrictEquilibrium.isEquilibrium (h : IsStrictEquilibrium u a) : IsEquilibrium u a :=
  fun i x ↦ by
    by_cases hx : x = a i
    · rw [hx, update_eq_self]
    · exact (h i x hx).le

theorem isEquilibrium_iff_isMaxOn :
    IsEquilibrium u a ↔ ∀ i, IsMaxOn (fun x ↦ u i (update a i x)) Set.univ (a i) := by
  simp only [IsEquilibrium, isMaxOn_iff, Set.mem_univ, true_imp_iff, update_eq_self]

/-! ### A speaker and a hearer -/

section TwoPlayers

universe w

variable {F M : Type w}

/-- The two players of a game between a speaker and a hearer. -/
inductive Player where
  | speaker
  | hearer
  deriving DecidableEq, Fintype

/-- The other player. -/
def Player.other : Player → Player
  | .speaker => .hearer
  | .hearer => .speaker

/-- What each player chooses: the speaker a form and the hearer a meaning. -/
abbrev Action (F M : Type w) : Player → Type w
  | .speaker => F
  | .hearer => M

/-- A combination of the two players' strategies is a pair of a form and a meaning. -/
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

end TwoPlayers

end SignalingGame
