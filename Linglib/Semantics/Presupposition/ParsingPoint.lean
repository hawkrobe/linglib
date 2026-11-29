module

public import Linglib.Semantics.Presupposition.SyntacticEnvironment
public import Linglib.Semantics.Presupposition.Occurrence

/-!
# Parsing points

A sentence is heard from left to right, and after a trigger each further item of the string
narrows the ways the sentence may go on. A *parsing point* after the gap of a syntactic environment
is a number of items of the string after the gap. `AgreeUpTo n K K'` holds when `K'` keeps the
material of `K` before the gap and the first `n` items after it, counting the connective after a
first argument and the second argument as one item each. The *continuations* at parsing point
`n : ℕ∞` are the meanings of these environments, and at the last point, `⊤`, the meaning of the
environment itself.

At the first parsing point the continuations are the good finals, a later parsing point has fewer
continuations, and from the number of items after the gap on only the environment itself is left.
With its continuations at each parsing point a trigger of a formula is an occurrence.

## Main definitions

* `SyntacticEnvironment.AgreeUpTo n K K'`: `K'` keeps the material of `K` before the gap and the
  first `n` items after it.
* `SyntacticEnvironment.continuations I K n`: the continuations at parsing point `n`.
* `Formula.occurrences I F`: the triggers of `F` as occurrences.

## Main results

* `SyntacticEnvironment.continuations_zero`: `K.continuations I 0 = K.goodFinals I`.
* `SyntacticEnvironment.antitone_continuations`: a later parsing point has fewer continuations.

## References

* [kalomoiros-2023]
* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {Atom W : Type*}

/-- The material after the gap of an environment contains no trigger. -/
def SyntacticEnvironment.TriggerFreeFinal (K : SyntacticEnvironment Atom) : Prop :=
  ∀ c G, SyntacticEnvironment.Step.left c G ∈ K → G.triggers = []

theorem SyntacticEnvironment.triggerFreeFinal_append {K K' : SyntacticEnvironment Atom} :
    (K ++ K').TriggerFreeFinal ↔ K.TriggerFreeFinal ∧ K'.TriggerFreeFinal := by
  simp only [TriggerFreeFinal, List.mem_append, or_imp, forall_and]

theorem SyntacticEnvironment.triggerFreeFinal_singleton {s : Step Atom} :
    TriggerFreeFinal [s] ↔ ∀ c G, s = .left c G → G.triggers = [] := by
  simp only [TriggerFreeFinal, List.mem_singleton, eq_comm]

/-! ### Parsing points -/

namespace SyntacticEnvironment

/-- The number of items of the string that follow the first argument of a connective is two for a
conjunction or a disjunction, the connective and the second argument, and one for *if*, the
consequent, since *if* precedes its antecedent and its separator is forced. -/
def _root_.Presupposition.Connective.rightItems : Connective → ℕ
  | .cond => 1
  | _ => 2

/-- The number of items of the string after the gap of a step; only closing brackets, which are
forced, follow the argument of a negation and the second argument of a connective. -/
def Step.rightItems : Step Atom → ℕ
  | .left c _ => c.rightItems
  | _ => 0

/-- The number of items of the string after the gap. -/
def rightItems (K : SyntacticEnvironment Atom) : ℕ := (K.map Step.rightItems).sum

@[simp] theorem rightItems_nil : rightItems ([] : SyntacticEnvironment Atom) = 0 := rfl

@[simp] theorem rightItems_cons (s : Step Atom) (K : SyntacticEnvironment Atom) :
    rightItems (s :: K) = s.rightItems + rightItems K := by
  simp [rightItems]

theorem rightItems_append (K K' : SyntacticEnvironment Atom) :
    rightItems (K ++ K') = rightItems K + rightItems K' := by
  simp [rightItems]

/-- `s'` keeps the material of `s` before the gap and its first `n` items after it. -/
def Step.AgreeUpTo (n : ℕ) : Step Atom → Step Atom → Prop
  | .not, s' => s' = .not
  | .right c F, s' => s' = .right c F
  | .left c G, s' =>
    if n = 0 then ∃ c' G', s' = .left c' G' ∧ (c = .cond ↔ c' = .cond)
    else if n < c.rightItems then ∃ G', s' = .left c G' else s' = .left c G

/-- `AgreeUpTo n K K'` holds when `K'` keeps the material of `K` before the gap and the first `n`
items after it, so that it is `K` with a good final of the string up to the `n`-th item, the parsing
points of [kalomoiros-2023]. -/
def AgreeUpTo : ℕ → SyntacticEnvironment Atom → SyntacticEnvironment Atom → Prop
  | _, [], K' => K' = []
  | n, s :: K, K' =>
    ∃ s' K'', K' = s' :: K'' ∧ s.AgreeUpTo n s' ∧ AgreeUpTo (n - s.rightItems) K K''

theorem Step.agreeUpTo_zero_iff {s s' : Step Atom} : s.AgreeUpTo 0 s' ↔ s.SameInitialString s' := by
  cases s with
  | not => exact ⟨fun h ↦ h ▸ .not, fun h ↦ by cases h; rfl⟩
  | right c F => exact ⟨fun h ↦ h ▸ .right c F, fun h ↦ by cases h; rfl⟩
  | left c G =>
    simp only [AgreeUpTo, ite_true]
    exact ⟨fun ⟨c', G', he, hc⟩ ↦ he ▸ .left hc G G', fun h ↦ by cases h with
      | left hc _ G' => exact ⟨_, G', rfl, hc⟩⟩

theorem agreeUpTo_zero_iff {K K' : SyntacticEnvironment Atom} :
    AgreeUpTo 0 K K' ↔ SameInitialString K K' := by
  induction K generalizing K' with
  | nil => exact ⟨fun h ↦ h ▸ .nil, fun h ↦ by cases h; rfl⟩
  | cons s K ih =>
    simp only [AgreeUpTo, Nat.zero_sub, SameInitialString, List.forall₂_cons_left_iff, ih,
      Step.agreeUpTo_zero_iff]
    exact ⟨fun ⟨s', K'', he, hs, hK⟩ ↦ ⟨s', K'', hs, hK, he⟩,
      fun ⟨s', K'', hs, hK, he⟩ ↦ ⟨s', K'', he, hs, hK⟩⟩

theorem Step.AgreeUpTo.refl (n : ℕ) (s : Step Atom) : s.AgreeUpTo n s := by
  cases s with
  | not => rfl
  | right c F => rfl
  | left c G =>
    simp only [AgreeUpTo]
    split_ifs
    · exact ⟨c, G, rfl, Iff.rfl⟩
    · exact ⟨G, rfl⟩

theorem AgreeUpTo.refl (n : ℕ) (K : SyntacticEnvironment Atom) : AgreeUpTo n K K := by
  induction K generalizing n with
  | nil => rfl
  | cons s K ih => exact ⟨s, K, rfl, .refl n s, ih _⟩

theorem Step.AgreeUpTo.mono {m n : ℕ} {s s' : Step Atom} (h : s.AgreeUpTo m s') (hnm : n ≤ m) :
    s.AgreeUpTo n s' := by
  cases s with
  | not => exact h
  | right c F => exact h
  | left c G =>
    simp only [AgreeUpTo] at h ⊢
    by_cases hn0 : n = 0
    · simp only [hn0, ite_true]
      by_cases hm0 : m = 0
      · simpa [hm0] using h
      · by_cases hm : m < c.rightItems
        · simp only [hm0, hm, ite_false, ite_true] at h
          obtain ⟨G', rfl⟩ := h
          exact ⟨c, G', rfl, Iff.rfl⟩
        · simp only [hm0, hm, ite_false] at h
          exact ⟨c, G, h, Iff.rfl⟩
    · have hm0 : ¬ m = 0 := by omega
      by_cases hn : n < c.rightItems
      · by_cases hm : m < c.rightItems
        · simpa [hn0, hn, hm0, hm] using h
        · simp only [hm0, hm, ite_false] at h
          simp only [hn0, hn, ite_false, ite_true]
          exact ⟨G, h⟩
      · have hm : ¬ m < c.rightItems := by omega
        simpa [hn0, hn, hm0, hm] using h

theorem AgreeUpTo.mono {m n : ℕ} {K K' : SyntacticEnvironment Atom} (h : AgreeUpTo m K K')
    (hnm : n ≤ m) : AgreeUpTo n K K' := by
  induction K generalizing m n K' with
  | nil => exact h
  | cons s K ih =>
    obtain ⟨s', K'', rfl, hs, hK⟩ := h
    exact ⟨s', K'', rfl, hs.mono hnm, ih hK (Nat.sub_le_sub_right hnm _)⟩

theorem Step.agreeUpTo_iff_eq {n : ℕ} {s s' : Step Atom} (hn : s.rightItems ≤ n) :
    s.AgreeUpTo n s' ↔ s' = s := by
  cases s with
  | not => exact Iff.rfl
  | right c F => exact Iff.rfl
  | left c G =>
    have h1 : 1 ≤ c.rightItems := by cases c <;> decide
    have hn0 : ¬ n = 0 := by simp only [rightItems] at hn; omega
    have hn' : ¬ n < c.rightItems := by simp only [rightItems] at hn; omega
    simp only [AgreeUpTo, hn0, hn', ite_false]

theorem agreeUpTo_iff_eq {n : ℕ} {K K' : SyntacticEnvironment Atom} (hn : rightItems K ≤ n) :
    AgreeUpTo n K K' ↔ K' = K := by
  induction K generalizing n K' with
  | nil => exact Iff.rfl
  | cons s K ih =>
    rw [rightItems_cons] at hn
    simp only [AgreeUpTo, Step.agreeUpTo_iff_eq (show s.rightItems ≤ n by omega),
      ih (show rightItems K ≤ n - s.rightItems by omega)]
    exact ⟨fun ⟨_, _, he, rfl, rfl⟩ ↦ he, fun h ↦ ⟨s, K, h, rfl, rfl⟩⟩

theorem agreeUpTo_append_singleton {n : ℕ} {K L : SyntacticEnvironment Atom} {s : Step Atom} :
    AgreeUpTo n (K ++ [s]) L ↔
      ∃ K' s', L = K' ++ [s'] ∧ AgreeUpTo n K K' ∧ s.AgreeUpTo (n - rightItems K) s' := by
  induction K generalizing n L with
  | nil =>
    simp only [List.nil_append, AgreeUpTo, rightItems_nil, Nat.sub_zero]
    exact ⟨fun ⟨s', K'', he, hs, hK⟩ ↦ ⟨[], s', by rw [he, hK]; rfl, rfl, hs⟩,
      fun ⟨K', s', he, hK, hs⟩ ↦ ⟨s', [], by rw [he, hK]; rfl, hs, rfl⟩⟩
  | cons t K ih =>
    simp only [List.cons_append, AgreeUpTo, rightItems_cons, ih]
    constructor
    · rintro ⟨t', _, rfl, ht, K', s', rfl, hK, hs⟩
      exact ⟨t' :: K', s', rfl, ⟨t', K', rfl, ht, hK⟩, by rwa [Nat.sub_add_eq]⟩
    · rintro ⟨_, s', rfl, ⟨t', K', rfl, ht, hK⟩, hs⟩
      exact ⟨t', K' ++ [s'], rfl, ht, K', s', rfl, hK, by rwa [← Nat.sub_add_eq]⟩

/-! ### The continuations at a parsing point -/

variable (I : Atom → Set W)

/-- The continuations at parsing point `n` after the gap of `K`: the truth functions of the good
finals that keep the first `n` items after the gap, and at the last parsing point the sentence's
own. -/
def continuations (K : SyntacticEnvironment Atom) : ℕ∞ → Set (Set W → Set W)
  | ⊤ => {K.truth I}
  | (n : ℕ) => (·.truth I) '' {K' | AgreeUpTo n K K'}

@[simp] theorem continuations_top (K : SyntacticEnvironment Atom) :
    K.continuations I ⊤ = {K.truth I} := rfl

theorem continuations_natCast (n : ℕ) (K : SyntacticEnvironment Atom) :
    K.continuations I n = (·.truth I) '' {K' | AgreeUpTo n K K'} := rfl

/-- At the first parsing point the continuations are the good finals. -/
theorem continuations_zero (K : SyntacticEnvironment Atom) :
    K.continuations I 0 = K.goodFinals I := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, continuations_natCast, goodFinals]
  simp only [agreeUpTo_zero_iff]

theorem truth_mem_continuations (n : ℕ∞) (K : SyntacticEnvironment Atom) :
    K.truth I ∈ K.continuations I n := by
  induction n using ENat.recTopCoe with
  | top => rfl
  | coe n => exact ⟨K, AgreeUpTo.refl n K, rfl⟩

theorem antitone_continuations (K : SyntacticEnvironment Atom) : Antitone (K.continuations I) := by
  intro m n hmn
  induction n using ENat.recTopCoe with
  | top => exact Set.singleton_subset_iff.2 (truth_mem_continuations I m K)
  | coe n =>
    induction m using ENat.recTopCoe with
    | top => exact absurd hmn (WithTop.not_top_le_coe n)
    | coe m =>
      rintro _ ⟨K', hK', rfl⟩
      exact ⟨K', hK'.mono (by exact_mod_cast hmn), rfl⟩

theorem continuations_eq_top_of_le {n : ℕ} {K : SyntacticEnvironment Atom} (hn : rightItems K ≤ n) :
    K.continuations I n = K.continuations I ⊤ := by
  rw [continuations_natCast, continuations_top]
  simp only [agreeUpTo_iff_eq hn, Set.ofPred_eq_eq_singleton, Set.image_singleton]

theorem isTruthFunctional_of_mem_continuations {n : ℕ∞} {K : SyntacticEnvironment Atom}
    {f : Set W → Set W} (hf : f ∈ K.continuations I n) : IsTruthFunctional f := by
  induction n using ENat.recTopCoe with
  | top => exact hf ▸ isTruthFunctional_truth I K
  | coe n =>
    obtain ⟨K', -, rfl⟩ := hf
    exact isTruthFunctional_truth I K'

end SyntacticEnvironment

/-! ### Occurrences -/

/-- The occurrence of the trigger `trigger p p'` at the gap of `K`, with the continuations of its
parsing points. -/
def SyntacticEnvironment.occurrence (I : Atom → Set W) (K : SyntacticEnvironment Atom)
    (p p' : Atom) : Occurrence W (Set W) where
  presupposition := I p
  assertion := I p'
  continuations := K.continuations I
  truth := K.truth I
  antitone_continuations := SyntacticEnvironment.antitone_continuations I K
  continuations_top := SyntacticEnvironment.continuations_top I K

/-- The occurrences of the triggers of a formula. -/
def Formula.occurrences (I : Atom → Set W) (F : Formula Atom) : List (Occurrence W (Set W)) :=
  F.triggers.map fun t ↦ t.1.occurrence I t.2.1 t.2.2

theorem Formula.forall_mem_occurrences {I : Atom → Set W} {F : Formula Atom}
    {P : Occurrence W (Set W) → Prop} :
    (∀ o ∈ Formula.occurrences I F, P o) ↔ ∀ t ∈ F.triggers, P (t.1.occurrence I t.2.1 t.2.2) :=
  List.forall_mem_map

end Presupposition
