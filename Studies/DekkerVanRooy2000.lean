module

public import Linglib.Pragmatics.BidirectionalOT.Basic
public import Linglib.Pragmatics.SignalingGame.Equilibrium
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.DeriveFintype

/-!
# Dekker and van Rooy (2000): Bi-directional optimality theory: an application of game theory

An interpretation game is played by a speaker, who chooses a representation, and a hearer, who
chooses a meaning, so that a profile of the game is a representation-meaning pair. A harmony on
the pairs gives both players their preferences: the speaker compares the representations of one
meaning and the hearer the meanings of one representation. With the harmony as a shared payoff,
the Nash equilibria of the game are the strongly optimal pairs, and one exists whenever the
harmonies are well-founded.

Weak optimality is the same solution concept in another game. Updating the preferences removes
what a player prefers to a profile that the other player leaves for an equilibrium. When the
updates of the game of a harmony reach a fixed point, its equilibria are the super-optimal pairs.
With a reflexive preferred to a pronoun and the coreferent reading to the disjoint one, the game
has one equilibrium and its update two, the pronoun being paired with the disjoint reading.

## Implementation notes

* A profile is a pair, which `profileEquiv` identifies with the combination of strategies of
  `SignalingGame.IsEquilibrium`. The players' preferences are `BidirectionalOT.Preferences`, a
  strict relation on profiles for each, since the updated preferences come from no payoff, and a
  Nash equilibrium of preferences is a strongly optimal pair of the full generator.
* A linear order on harmonies is assumed where equilibrium is stated with payoffs, so that not
  being less harmonic is being at least as harmonic.

## TODO

* The procedure with the sets of optimal and blocked pairs, and its agreement with the updates.
* That the updates of a finite game reach a fixed point.

## References

* [dekker-van-rooy-2000]
* [blutner-2000]
* [jaeger-2002]
* [osborne-rubinstein-1994]
-/

@[expose] public section

namespace DekkerVanRooy2000

open BidirectionalOT BidirectionalOT.Preferences SignalingGame Set OrderDual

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

/-- Observation 1: a profile is strongly optimal if and only if it is a Nash equilibrium. -/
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

/-- Observation 2: an interpretation game with well-founded harmonies has a Nash equilibrium. -/
theorem exists_isEquilibrium [Nonempty F] [Nonempty M] (hf : (f '' univ).IsWF) :
    ∃ a : ∀ i, Action F M i, IsEquilibrium (payoff f) a := by
  obtain ⟨p, -, hp⟩ := hf.exists_forall_not_lt univ_nonempty
  refine ⟨profileEquiv.symm p, isEquilibrium_payoff_iff.2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact mem_strongOptimalSet.2
    ⟨trivial, fun q _ h ↦ hp q trivial h.2, fun q _ h ↦ hp q trivial h.2⟩

end Strong

/-! ### Preferences and their update -/

/-- The preference of a player. -/
def _root_.BidirectionalOT.Preferences.of (P : Preferences F M) :
    Player → F × M → F × M → Prop
  | .speaker => P.speaker
  | .hearer => P.hearer

/-- The Nash equilibria of preferences, the profiles to which no player prefers another: the
strongly optimal pairs of the full generator. -/
abbrev nash (P : Preferences F M) : Set (F × M) := strongOptimalSet univ P

/-- (25): the updated preferences drop what a player prefers to a profile that the other player
leaves for a Nash equilibrium. -/
def updatePrefs (P : Preferences F M) : Preferences F M where
  speaker y z := P.speaker y z ∧ ∀ x ∈ nash P, ¬ P.hearer x y
  hearer y z := P.hearer y z ∧ ∀ x ∈ nash P, ¬ P.speaker x y

section Update

variable {P Q : Preferences F M} {i : Player} {p q x y z : F × M} {j k : ℕ}

theorem mem_nash : p ∈ nash P ↔ ∀ i q, ¬ P.of i q p :=
  mem_strongOptimalSet.trans
    ⟨fun h i q ↦ by cases i <;> [exact h.2.1 q trivial; exact h.2.2 q trivial],
      fun h ↦ ⟨trivial, fun q _ ↦ h .speaker q, fun q _ ↦ h .hearer q⟩⟩

theorem any_iff_exists_of : P.any q p ↔ ∃ i, P.of i q p :=
  ⟨fun h ↦ h.elim (fun h ↦ ⟨.speaker, h⟩) fun h ↦ ⟨.hearer, h⟩,
    fun ⟨i, h⟩ ↦ by cases i <;> [exact .inl h; exact .inr h]⟩

theorem of_updatePrefs :
    (updatePrefs P).of i y z ↔ P.of i y z ∧ ∀ x ∈ nash P, ¬ P.of i.other x y := by
  cases i <;> rfl

instance [DecidableRel P.speaker] [DecidableRel P.hearer] (i : Player) : DecidableRel (P.of i) := by
  cases i <;> assumption

instance [Fintype F] [Fintype M] [DecidableRel P.speaker] [DecidableRel P.hearer] :
    DecidablePred (· ∈ nash P) :=
  fun _ ↦ decidable_of_iff _ mem_nash.symm

instance [Fintype F] [Fintype M] [DecidableRel P.speaker] [DecidableRel P.hearer] :
    DecidableRel (updatePrefs P).speaker :=
  fun y z ↦ inferInstanceAs (Decidable (P.speaker y z ∧ ∀ x ∈ nash P, ¬ P.hearer x y))

instance [Fintype F] [Fintype M] [DecidableRel P.speaker] [DecidableRel P.hearer] :
    DecidableRel (updatePrefs P).hearer :=
  fun y z ↦ inferInstanceAs (Decidable (P.hearer y z ∧ ∀ x ∈ nash P, ¬ P.speaker x y))

theorem nash_anti (h : ∀ i q p, Q.of i q p → P.of i q p) : nash P ⊆ nash Q :=
  fun _ hp ↦ mem_nash.2 fun i q hq ↦ mem_nash.1 hp i q (h i q _ hq)

theorem iterate_updatePrefs_le (h : j ≤ k) (hk : (updatePrefs^[k] P).of i x y) :
    (updatePrefs^[j] P).of i x y := by
  induction k, h using Nat.le_induction with
  | base => exact hk
  | succ k _ ih =>
    rw [Function.iterate_succ_apply'] at hk
    exact ih (of_updatePrefs.1 hk).1

theorem nash_iterate_updatePrefs_mono (h : j ≤ k) :
    nash (updatePrefs^[j] P) ⊆ nash (updatePrefs^[k] P) :=
  nash_anti fun _ _ _ ↦ iterate_updatePrefs_le h

theorem iterate_updatePrefs_of_mem_nash (hx : x ∈ nash (updatePrefs^[j] P))
    (hxy : (updatePrefs^[j] P).of i x y) (h : j ≤ k) : (updatePrefs^[k] P).of i x y := by
  induction k, h using Nat.le_induction with
  | base => exact hxy
  | succ k hjk ih =>
    rw [Function.iterate_succ_apply']
    exact of_updatePrefs.2
      ⟨ih, fun w _ hw ↦ mem_nash.1 (nash_iterate_updatePrefs_mono hjk hx) i.other w hw⟩

theorem exists_mem_nash_of_not_iterate_updatePrefs (hxy : P.of i x y)
    (hk : ¬ (updatePrefs^[k] P).of i x y) :
    ∃ j < k, ∃ w ∈ nash (updatePrefs^[j] P), (updatePrefs^[j] P).of i.other w x := by
  induction k with
  | zero => exact absurd hxy hk
  | succ k ih =>
    by_cases h : (updatePrefs^[k] P).of i x y
    · rw [Function.iterate_succ_apply'] at hk
      obtain ⟨w, hw, hwx⟩ :
          ∃ w ∈ nash (updatePrefs^[k] P), (updatePrefs^[k] P).of i.other w x := by
        by_contra! hne
        exact hk (of_updatePrefs.2 ⟨h, hne⟩)
      exact ⟨k, k.lt_succ_self, w, hw, hwx⟩
    · obtain ⟨j, hj, hw⟩ := ih h
      exact ⟨j, hj.trans k.lt_succ_self, hw⟩

end Update

/-- Observation 3: when the updates of the game of a harmony reach a fixed point, its Nash
equilibria are the super-optimal pairs. -/
theorem nash_iterate_updatePrefs_eq_superoptimalSet [LT α] [IsTrans α (· < ·)] {f : F × M → α}
    (hf : (f '' univ).IsWF) {n : ℕ}
    (hn : updatePrefs^[n + 1] (ofHarmony f) = updatePrefs^[n] (ofHarmony f)) :
    nash (updatePrefs^[n] (ofHarmony f)) = superoptimalSet univ (ofHarmony f) := by
  set P := ofHarmony f
  have hfix : ∀ i y z, (updatePrefs^[n] P).of i y z →
      ∀ x ∈ nash (updatePrefs^[n] P), ¬ (updatePrefs^[n] P).of i.other x y := fun i y z h ↦ by
    rw [← hn, Function.iterate_succ_apply'] at h
    exact (of_updatePrefs.1 h).2
  have htrans : ∀ i x y z, P.of i x y → P.of i y z → P.of i x z := fun i x y z hxy hyz ↦ by
    cases i <;> exact (⟨hxy.1.trans hyz.1, _root_.trans hxy.2 hyz.2⟩ : _ ∧ _)
  have hlt : ∀ i q p, P.of i q p → f q < f p := fun i q p h ↦ by cases i <;> exact h.2
  have hle : ∀ i q p, (updatePrefs^[n] P).of i q p → P.of i q p := fun i q p ↦
    iterate_updatePrefs_le (j := 0) n.zero_le
  have hsurv : ∀ i q p, q ∈ nash (updatePrefs^[n] P) → P.of i q p →
      (updatePrefs^[n] P).of i q p := fun i q p hq h ↦ by
    by_contra hne
    obtain ⟨j, hj, w, hw, hwq⟩ := exists_mem_nash_of_not_iterate_updatePrefs h hne
    exact mem_nash.1 hq i.other w (iterate_updatePrefs_of_mem_nash hw hwq hj.le)
  have hblocked : ∀ p ∉ nash (updatePrefs^[n] P),
      ∃ x ∈ nash (updatePrefs^[n] P), ∃ i, (updatePrefs^[n] P).of i x p := by
    by_contra! hne
    obtain ⟨p, ⟨hp, hpx⟩, hmin⟩ := (hf.mono (image_mono (subset_univ
      {p | p ∉ nash (updatePrefs^[n] P) ∧ ∀ x ∈ nash (updatePrefs^[n] P),
        ∀ i, ¬ (updatePrefs^[n] P).of i x p}))).exists_forall_not_lt hne
    obtain ⟨j, y, hy⟩ : ∃ j y, (updatePrefs^[n] P).of j y p := by
      by_contra! h
      exact hp (mem_nash.2 h)
    have hyN : y ∉ nash (updatePrefs^[n] P) := fun h ↦ hpx y h j hy
    obtain ⟨x, hx, i, hxy⟩ :
        ∃ x ∈ nash (updatePrefs^[n] P), ∃ i, (updatePrefs^[n] P).of i x y := by
      by_contra! h
      exact hmin y ⟨hyN, h⟩ (hlt j y p (hle j y p hy))
    by_cases hij : i = j
    · subst hij
      exact hpx x hx i (hsurv i x p hx (htrans i x y p (hle i x y hxy) (hle i y p hy)))
    · obtain rfl : i = j.other := by cases i <;> cases j <;> first | rfl | exact absurd rfl hij
      exact hfix j y p hy x hx hxy
  refine eq_superoptimalSet_of_isFixedPt univ P (wellFoundedOn_ofHarmony hf)
    (Set.ext fun p ↦ ⟨fun hb ↦ ?_, fun hp ↦ ?_⟩)
  · by_contra hp
    obtain ⟨x, hx, i, hi⟩ := hblocked p hp
    exact hb.2 ⟨x, hx, any_iff_exists_of.2 ⟨i, hle i x p hi⟩⟩
  · refine ⟨trivial, fun ⟨q, hq, hc⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := any_iff_exists_of.1 hc
    exact mem_nash.1 hp i q (hsurv i q p hq hi)

/-! ### *Bill loves himself* and *Bill loves him* (23), (24) -/

/-- The reflexive of *Bill loves himself* and the pronoun of *Bill loves him*. -/
inductive Form where
  | self
  | him
  deriving DecidableEq, Fintype

/-- The reading on which Bill loves Bill and the one on which he loves someone else. -/
inductive Reading where
  | coreferent
  | disjoint
  deriving DecidableEq, Fintype

/-- Referential economy prefers the reflexive to the pronoun. -/
def Form.cost : Form → ℕ
  | .self => 0
  | .him => 1

/-- A local antecedent is preferred, so the coreferent reading to the disjoint one. -/
def Reading.cost : Reading → ℕ
  | .coreferent => 0
  | .disjoint => 1

/-- The harmony of a pair, its two costs compared componentwise. -/
def harmony : Form × Reading → ℕ × ℕ := Prod.map Form.cost Reading.cost

local instance : DecidableLT (ℕ × ℕ) := fun _ _ ↦ decidable_of_iff _ Prod.lt_iff.symm

-- (23)
theorem nash_harmony : nash (ofHarmony harmony) = {(.self, .coreferent)} := by
  ext p
  simp only [mem_singleton_iff]
  revert p
  decide

/-- (24): in the updated game the pronoun with the disjoint reading is a Nash equilibrium too. -/
theorem nash_updatePrefs_harmony :
    nash (updatePrefs (ofHarmony harmony)) = {(.self, .coreferent), (.him, .disjoint)} := by
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  revert p
  decide

end DekkerVanRooy2000
