module

public import Studies.DekkerVanRooy2000
public import Linglib.Pragmatics.BidirectionalOT.Computable
public import Linglib.Pragmatics.SignalingGame.SignalingSystem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Van Rooy (2004): Signalling games select Horn strategies

A light form `f` can express a frequent state `t` and a rare state `t'`, and two heavier forms
express one state each. A sender strategy sends a form in each state and a receiver strategy
interprets each form. Communication that succeeds pays a benefit `B`, less a cost `C` when the
form is heavy, and a strategy pair is paid its expectation, the frequent state having probability
`α`.

The equilibria of this game are two strategy pairs, both strict. In the Horn pair the light form
expresses the frequent state and a heavy form the rare one, and in the anti-Horn pair the light
form expresses the rare state. The Horn pair pays more exactly when the frequent state is the more
probable one. Its form-meaning pairs are the super-optimal pairs of bidirectional optimality
theory, of which only the pair of the light form and the frequent state is strongly optimal.

In a population whose members are senders half of the time and receivers the other half, a
strategy is evolutionarily stable when no other strategy does as well against it, or does as well
against it and no worse against itself. A strict equilibrium is evolutionarily stable, so both the
Horn and the anti-Horn strategy are, and evolutionary stability does not choose between them.

## Implementation notes

* The sender and receiver strategies are the four and the two of the paper's tables, the heavy
  forms keeping their meanings, and not all functions between states and forms.
* The utility of success is the paper's qualitative one, `B` or `B - C`. The paper's numbers are
  `B = 1`, `C = 1/2` and `α = 4/5`.
* Evolutionary stability compares a strategy with every other one, since no strategy does
  strictly better against itself than itself.

## TODO

* The selection of the Horn strategy by correlated pairing and by mutation, on the replicator
  dynamics of `SignalingGame.replicator`.
* The signalling game with private information, in which the receiver's payoff depends on what
  the signal tells her of the state.

## References

* [van-rooy-2004]
* [dekker-van-rooy-2000]
* [blutner-2000]
* [lewis-1969]
-/

@[expose] public section

namespace VanRooy2004

open SignalingGame BidirectionalOT BidirectionalOT.Preferences DekkerVanRooy2000

/-! ### The game -/

/-- The frequent state `t` and the rare state `t'`. -/
inductive State where
  | t
  | t'
  deriving DecidableEq, Fintype

/-- The light form `f`, and the heavy forms `f'` and `f''`. -/
inductive Form where
  | f
  | f'
  | f''
  deriving DecidableEq, Fintype

/-- The sender strategies. -/
inductive Sender where
  | S1
  | S2
  | S3
  | S4
  deriving DecidableEq, Fintype

/-- The receiver strategies. -/
inductive Receiver where
  | R1
  | R2
  deriving DecidableEq, Fintype

/-- The form a sender strategy sends in each state. -/
def Sender.form : Sender → State → Form
  | .S1, .t => .f
  | .S1, .t' => .f'
  | .S2, _ => .f
  | .S3, .t => .f''
  | .S3, .t' => .f
  | .S4, .t => .f''
  | .S4, .t' => .f'

/-- The state a receiver strategy takes each form to express: `f'` always expresses `t'` and
`f''` always `t`. -/
def Receiver.state : Receiver → Form → State
  | .R1, .f => .t
  | .R2, .f => .t'
  | _, .f' => .t'
  | _, .f'' => .t

variable (α B C : ℝ)

/-- The cost of a form, nothing for the light one. -/
def cost : Form → ℝ
  | .f => 0
  | _ => C

/-- Success pays the benefit less the cost of the form, and failure nothing. -/
def utility (S : Sender) (R : Receiver) (x : State) : ℝ :=
  if R.state (S.form x) = x then B - cost C (S.form x) else 0

/-- The expected utility of a strategy pair, the frequent state having probability `α`. -/
def expectedUtility (S : Sender) (R : Receiver) : ℝ :=
  α * utility B C S R .t + (1 - α) * utility B C S R .t'

/-- The game both players of which are paid the expected utility. -/
def game (_ : Player) (a : ∀ i, Action Sender Receiver i) : ℝ :=
  expectedUtility α B C (a .speaker) (a .hearer)

variable {α B C}

/-- Unfolds the expected utility of a given strategy pair. -/
local macro "unfold_utility" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [expectedUtility, utility, Sender.form, Receiver.state, cost, reduceCtorEq,
    ↓reduceIte] $[$loc]?)

theorem isEquilibrium_game_iff_forall {a : ∀ i, Action Sender Receiver i} :
    IsEquilibrium (game α B C) a ↔
      (∀ S, expectedUtility α B C S (a .hearer) ≤ expectedUtility α B C (a .speaker) (a .hearer)) ∧
        ∀ R, expectedUtility α B C (a .speaker) R ≤
          expectedUtility α B C (a .speaker) (a .hearer) :=
  ⟨fun h ↦ ⟨h .speaker, h .hearer⟩, fun h i ↦ by cases i <;> [exact h.1; exact h.2]⟩

/-- The equilibria are the Horn pair and the anti-Horn pair. -/
theorem isEquilibrium_game_iff (hα : 0 < α) (hα' : α < 1) (hC : 0 < C) (hB : C < B)
    {a : ∀ i, Action Sender Receiver i} :
    IsEquilibrium (game α B C) a ↔
      profileEquiv a = (.S1, .R1) ∨ profileEquiv a = (.S3, .R2) := by
  have h1 : 0 < α * (B - C) := mul_pos hα (sub_pos.2 hB)
  have h2 : 0 < (1 - α) * (B - C) := mul_pos (sub_pos.2 hα') (sub_pos.2 hB)
  have h3 : 0 < α * C := mul_pos hα hC
  have h4 : 0 < (1 - α) * C := mul_pos (sub_pos.2 hα') hC
  rw [isEquilibrium_game_iff_forall]
  change _ ↔ (a .speaker, a .hearer) = _ ∨ (a .speaker, a .hearer) = _
  generalize a .speaker = S
  generalize a .hearer = R
  constructor
  · rintro ⟨hS, hR⟩
    have hS1 := hS .S1
    have hS3 := hS .S3
    have hR1 := hR .R1
    have hR2 := hR .R2
    cases S <;> cases R <;> unfold_utility at hS1 hS3 hR1 hR2 <;>
      first
        | exact .inl rfl
        | exact .inr rfl
        | (exfalso; nlinarith)
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · refine ⟨fun S ↦ ?_, fun R ↦ ?_⟩
      · cases S <;> unfold_utility <;> nlinarith
      · cases R <;> unfold_utility <;> nlinarith
    · refine ⟨fun S ↦ ?_, fun R ↦ ?_⟩
      · cases S <;> unfold_utility <;> nlinarith
      · cases R <;> unfold_utility <;> nlinarith

-- both equilibria are strict
theorem IsEquilibrium.isStrictEquilibrium_game (hα : 0 < α) (hα' : α < 1) (hC : 0 < C)
    (hB : C < B) {a : ∀ i, Action Sender Receiver i} (h : IsEquilibrium (game α B C) a) :
    IsStrictEquilibrium (game α B C) a := by
  have h1 : 0 < α * (B - C) := mul_pos hα (sub_pos.2 hB)
  have h2 : 0 < (1 - α) * (B - C) := mul_pos (sub_pos.2 hα') (sub_pos.2 hB)
  have h3 : 0 < α * C := mul_pos hα hC
  have h4 : 0 < (1 - α) * C := mul_pos (sub_pos.2 hα') hC
  obtain h | h := (isEquilibrium_game_iff hα hα' hC hB).1 h <;>
    have hs : a .speaker = _ := congrArg Prod.fst h <;>
    have hr : a .hearer = _ := congrArg Prod.snd h <;>
    rintro (_ | _) x hx
  all_goals
    first
      | (change expectedUtility α B C x (a .hearer) < expectedUtility α B C (a .speaker) (a .hearer)
         rw [hs, hr]
         rw [hs] at hx)
      | (change expectedUtility α B C (a .speaker) x <
           expectedUtility α B C (a .speaker) (a .hearer)
         rw [hs, hr]
         rw [hr] at hx)
    cases x <;> first | exact absurd rfl hx | (unfold_utility; nlinarith)

/-- The Horn pair pays more than the anti-Horn pair exactly when the frequent state is the more
probable one. -/
theorem expectedUtility_antiHorn_lt_horn_iff (hC : 0 < C) :
    expectedUtility α B C .S3 .R2 < expectedUtility α B C .S1 .R1 ↔ 1 - α < α := by
  unfold_utility
  constructor <;> intro h <;> nlinarith

-- the tables of the game of partial information
example : expectedUtility (4 / 5) 1 (1 / 2) .S1 .R1 = 9 / 10 ∧
    expectedUtility (4 / 5) 1 (1 / 2) .S3 .R2 = 3 / 5 ∧
    expectedUtility (4 / 5) 1 (1 / 2) .S1 .R2 = 1 / 10 ∧
    expectedUtility (4 / 5) 1 (1 / 2) .S3 .R1 = 2 / 5 := by
  unfold_utility
  norm_num

/-! ### Bidirectional optimality -/

/-- The pairs of a form and a state it can express. -/
def generator : Finset (Form × State) := {(.f, .t), (.f, .t'), (.f', .t'), (.f'', .t)}

/-- The harmony of a pair counts a heavy form and a rare state. -/
def harmony : Form × State → ℕ
  | (.f, .t) => 0
  | (.f, .t') => 1
  | (_, .t) => 1
  | (_, .t') => 2

/-- The form-meaning pairs of the Horn strategy are the super-optimal pairs. -/
theorem superoptimalSet_generator :
    superoptimalSet ↑generator (ofHarmony harmony) = Set.range fun x ↦ (Sender.S1.form x, x) := by
  have h : superoptimal generator (ofHarmony harmony) =
      Finset.univ.image fun x ↦ (Sender.S1.form x, x) := by decide
  rw [← coe_superoptimal, h, Finset.coe_image, Finset.coe_univ, Set.image_univ]

-- only the light form with the frequent state is strongly optimal
theorem strongOptimal_generator :
    strongOptimal generator (ofHarmony harmony) = {(.f, .t)} := by
  decide

-- every sender strategy but the pooling one belongs to a signaling system
theorem exists_signalingSystem_iff {S : Sender} :
    (∃ A : SignalingSystem (Equiv.refl State) Form, A.communicator = S.form) ↔ S ≠ .S2 := by
  rw [SignalingSystem.exists_communicator_eq_iff]
  revert S
  decide

/-! ### Evolutionary stability -/

section Evolution

variable {A S R : Type*}

/-- A strategy is evolutionarily stable when every other strategy does worse against it, or as
well against it and worse against itself than it does. -/
def IsEvolutionarilyStable (U : A → A → ℝ) (a : A) : Prop :=
  ∀ b ≠ a, U b a ≤ U a a ∧ (U b a = U a a → U b b < U a b)

theorem IsEvolutionarilyStable.of_forall_lt {U : A → A → ℝ} {a : A}
    (h : ∀ b ≠ a, U b a < U a a) : IsEvolutionarilyStable U a :=
  fun b hb ↦ ⟨(h b hb).le, fun he ↦ absurd he (h b hb).ne⟩

/-- The payoff of a strategy against another when each is the sender half of the time. -/
noncomputable def symmetrized (V : S → R → ℝ) (p q : S × R) : ℝ := (V p.1 q.2 + V q.1 p.2) / 2

/-- A strict equilibrium of a game with a shared payoff is evolutionarily stable in the population
whose members take either role. -/
theorem isEvolutionarilyStable_symmetrized {V : S → R → ℝ} {s : S} {r : R}
    (hs : ∀ x ≠ s, V x r < V s r) (hr : ∀ y ≠ r, V s y < V s r) :
    IsEvolutionarilyStable (symmetrized V) (s, r) := by
  classical
  refine .of_forall_lt fun ⟨x, y⟩ hne ↦ ?_
  have hx : V x r ≤ V s r := by
    by_cases h : x = s
    · rw [h]
    · exact (hs x h).le
  have hy : V s y ≤ V s r := by
    by_cases h : y = r
    · rw [h]
    · exact (hr y h).le
  simp only [symmetrized]
  by_cases h : x = s
  · subst h
    have := hr y fun h ↦ hne (by rw [h])
    linarith
  · have := hs x h
    linarith

end Evolution

/-- The Horn and the anti-Horn strategy are both evolutionarily stable. -/
theorem isEvolutionarilyStable_horn_and_antiHorn (hα : 0 < α) (hα' : α < 1) (hC : 0 < C)
    (hB : C < B) :
    IsEvolutionarilyStable (symmetrized (expectedUtility α B C)) (.S1, .R1) ∧
      IsEvolutionarilyStable (symmetrized (expectedUtility α B C)) (.S3, .R2) := by
  have h1 : 0 < α * (B - C) := mul_pos hα (sub_pos.2 hB)
  have h2 : 0 < (1 - α) * (B - C) := mul_pos (sub_pos.2 hα') (sub_pos.2 hB)
  have h3 : 0 < α * C := mul_pos hα hC
  have h4 : 0 < (1 - α) * C := mul_pos (sub_pos.2 hα') hC
  constructor
  · refine isEvolutionarilyStable_symmetrized (fun x hx ↦ ?_) fun y hy ↦ ?_
    · cases x <;> first | exact absurd rfl hx | (unfold_utility; nlinarith)
    · cases y <;> first | exact absurd rfl hy | (unfold_utility; nlinarith)
  · refine isEvolutionarilyStable_symmetrized (fun x hx ↦ ?_) fun y hy ↦ ?_
    · cases x <;> first | exact absurd rfl hx | (unfold_utility; nlinarith)
    · cases y <;> first | exact absurd rfl hy | (unfold_utility; nlinarith)

-- the coordination game between the Horn and the anti-Horn strategy
example : symmetrized (expectedUtility (4 / 5) 1 (1 / 2)) (.S1, .R1) (.S1, .R1) = 9 / 10 ∧
    symmetrized (expectedUtility (4 / 5) 1 (1 / 2)) (.S3, .R2) (.S3, .R2) = 3 / 5 ∧
    symmetrized (expectedUtility (4 / 5) 1 (1 / 2)) (.S1, .R1) (.S3, .R2) = 1 / 4 := by
  simp only [symmetrized]
  unfold_utility
  norm_num

end VanRooy2004
