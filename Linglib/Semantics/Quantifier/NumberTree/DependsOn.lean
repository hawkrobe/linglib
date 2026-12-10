module

public import Linglib.Semantics.Quantifier.NumberTree.Det
public import Linglib.Core.Logic.Function.DependsOn

/-!
# The individuals a tree of numbers depends on

This file determines the individuals whose membership in the scope matters to the determiner
denotation of a tree. A tree is constant on its `n`-th row if whether it holds of an `n`-element
restrictor does not depend on the scope.

## Main definitions

* `Quantifier.NumberTree.ConstantOnRow`: `q a b ↔ q a' b'` whenever `a + b = a' + b' = n`.
* `Quantifier.NumberTree.ConstantBelow`: the tree is constant on rows `0` to `n`.

## Main results

* `Quantifier.NumberTree.dependsOn_toDet_compl_singleton_iff`: the determiner denotation of a
  tree at `A` lives on `{e}ᶜ` if and only if `e ∉ A` or the tree is constant on the row of `A`.
* `Quantifier.NumberTree.isLeast_dependsOn_toDet`: the restrictor is the least set the
  determiner denotation of a tree lives on, if the tree is not constant on the restrictor's row.

## References

* [van-benthem-1984]
-/

@[expose] public section

namespace Quantifier

namespace NumberTree

variable {q : NumberTree} {a b : ℕ}

/-! ### Constant rows and the individuals a quantifier depends on -/

/-- A quantifier is constant on the `n`-th row when whether it holds of an `n`-element restrictor
does not depend on the scope. -/
def ConstantOnRow (q : NumberTree) (n : ℕ) : Prop :=
  ∀ a b a' b', a + b = n → a' + b' = n → (q a b ↔ q a' b')

/-- A quantifier is constant on rows `0` to `n` when, on a universe of `n` individuals, it does
not depend on its arguments at all. -/
def ConstantBelow (q : NumberTree) (n : ℕ) : Prop :=
  ∀ a b a' b', a + b ≤ n → a' + b' ≤ n → (q a b ↔ q a' b')

theorem not_constantOnRow_iff {n : ℕ} :
    ¬ q.ConstantOnRow n ↔ ∃ a b, a + b + 1 = n ∧ ¬ (q (a + 1) b ↔ q a (b + 1)) := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h ?_,
    fun ⟨a, b, hab, h⟩ hc ↦ h (hc _ _ _ _ (by omega) (by omega))⟩
  simp only [not_exists, not_and, not_not] at hn
  have key : ∀ b ≤ n, (q (n - b) b ↔ q n 0) := fun b hb ↦ by
    induction b with
    | zero => rfl
    | succ b ih =>
      have := hn (n - (b + 1)) b (by omega)
      rw [show n - (b + 1) + 1 = n - b by omega] at this
      exact this.symm.trans (ih (by omega))
  intro a b a' b' h h'
  rw [show a = n - b by omega, show a' = n - b' by omega, key b (by omega), key b' (by omega)]

theorem not_constantOnRow_all_iff {n : ℕ} : ¬ NumberTree.all.ConstantOnRow n ↔ n ≠ 0 := by
  refine not_constantOnRow_iff.trans
    ⟨fun ⟨_, _, h, _⟩ ↦ by omega, fun hn ↦ ⟨0, n - 1, by omega, ?_⟩⟩
  simp [NumberTree.all]

theorem not_constantBelow_iff {n : ℕ} :
    ¬ q.ConstantBelow n ↔
      ∃ a b, a + b + 1 ≤ n ∧ (¬ (q (a + 1) b ↔ q a b) ∨ ¬ (q a (b + 1) ↔ q a b)) := by
  refine ⟨fun h ↦ by_contra fun hn ↦ h ?_, fun ⟨a, b, hab, h⟩ hc ↦ h.elim
    (· (hc _ _ _ _ (by omega) (by omega))) (· (hc _ _ _ _ (by omega) (by omega)))⟩
  simp only [not_exists, not_and, not_or, not_not] at hn
  have h0 : ∀ b ≤ n, (q 0 b ↔ q 0 0) := fun b hb ↦ by
    induction b with
    | zero => rfl
    | succ b ih => exact (hn 0 b (by omega)).2.trans (ih (by omega))
  have ha : ∀ a b, a + b ≤ n → (q a b ↔ q 0 b) := fun a b h ↦ by
    induction a with
    | zero => rfl
    | succ a ih => exact (hn a b (by omega)).1.trans (ih (by omega))
  intro a b a' b' h h'
  rw [ha a b h, ha a' b' h', h0 b (by omega), h0 b' (by omega)]

section Dependence

variable {α : Type*} [Finite α]

private theorem toDet_iff_of_ncard {A B : Set α} {n b : ℕ} (hA : A.ncard = n)
    (hAB : (A ∩ B).ncard = b) : q.toDet A B ↔ q (n - b) b := by
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  rw [toDet_apply, hAB, show (A \ B).ncard = n - b by omega]

/-- The determiner denotation of a tree depends on whether an individual is in its scope only if
the individual is in its restrictor and the tree is not constant on the restrictor's row. -/
theorem dependsOn_toDet_compl_singleton_iff (A : Set α) (e : α) :
    Set.DependsOn (q.toDet A) {e}ᶜ ↔ (e ∈ A → q.ConstantOnRow A.ncard) := by
  rw [Set.dependsOn_iff_forall_mem]
  refine ⟨fun hdep hA ↦ by_contra fun hc ↦ ?_, fun h D D' hD ↦ propext ?_⟩
  · obtain ⟨a, b, hab, hq⟩ := not_constantOnRow_iff.1 hc
    obtain ⟨S, hS, hSb⟩ := Set.exists_subset_card_eq (s := A \ {e}) (n := b)
      (by have := Set.ncard_sdiff_singleton_add_one hA; omega)
    have heS : e ∉ S := fun h ↦ (hS h).2 rfl
    have h₁ : (A ∩ S).ncard = b := by
      rw [Set.inter_eq_right.2 fun _ h ↦ (hS h).1, hSb]
    have h₂ : (A ∩ insert e S).ncard = b + 1 := by
      rw [Set.inter_eq_right.2 (Set.insert_subset hA fun _ h ↦ (hS h).1),
        Set.ncard_insert_of_notMem heS, hSb]
    have hagree : ∀ i ∈ ({e}ᶜ : Set α), i ∈ S ↔ i ∈ insert e S :=
      fun i hi ↦ (or_iff_right hi).symm
    have e₁ : q.toDet A S ↔ q (a + 1) b := by
      rw [toDet_iff_of_ncard rfl h₁, ← hab, show a + b + 1 - b = a + 1 by omega]
    have e₂ : q.toDet A (insert e S) ↔ q a (b + 1) := by
      rw [toDet_iff_of_ncard rfl h₂, ← hab, show a + b + 1 - (b + 1) = a by omega]
    exact hq (e₁.symm.trans ((Iff.of_eq (hdep hagree)).trans e₂))
  · by_cases hA : e ∈ A
    · rw [toDet_apply, toDet_apply]
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A D
      have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A D'
      exact h hA _ _ _ _ (by omega) (by omega)
    · have hs : ∀ P : Prop → Prop, {x | x ∈ A ∧ P (x ∈ D)} = {x | x ∈ A ∧ P (x ∈ D')} := fun P ↦
        Set.ext fun x ↦ by
          by_cases hx : x = e
          · subst hx; simp [hA]
          · simp only [Set.mem_ofPred_eq, hD x hx]
      rw [toDet_apply, toDet_apply]
      exact Iff.of_eq (congrArg₂ q (congrArg Set.ncard (hs Not)) (congrArg Set.ncard (hs id)))

omit [Finite α] in
/-- The determiner denotation of a tree at a restrictor `A` lives on `A`. -/
theorem dependsOn_toDet (q : NumberTree) (A : Set α) : Set.DependsOn (q.toDet A) A :=
  Set.dependsOn_iff.2 fun B ↦ propext (conservative_toDet q A B).symm

/-- The restrictor is the least set the determiner denotation of a tree depends on, when the tree
is not constant on the restrictor's row. -/
theorem isLeast_dependsOn_toDet {A : Set α} (hq : ¬ q.ConstantOnRow A.ncard) :
    IsLeast {s | Set.DependsOn (q.toDet A) s} A :=
  ⟨dependsOn_toDet q A, fun _ hs e he ↦ by_contra fun hes ↦ hq <|
    (dependsOn_toDet_compl_singleton_iff A e).1 (hs.mono (Set.subset_compl_singleton_iff.2 hes)) he⟩

theorem exists_not_dependsOn_toDet_restrictor_iff (e : α) :
    (∃ B, ¬ Set.DependsOn (fun A ↦ q.toDet A B) {e}ᶜ) ↔ ¬ q.ConstantBelow (Nat.card α) := by
  simp only [Set.dependsOn_iff_forall_mem]
  refine ⟨fun ⟨B, hB⟩ hc ↦ hB fun A A' _ ↦ propext ?_, fun hc ↦ ?_⟩
  · show q.toDet A B ↔ q.toDet A' B
    rw [toDet_apply, toDet_apply]
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard A' B
    have := Set.ncard_le_card A
    have := Set.ncard_le_card A'
    exact hc _ _ _ _ (by omega) (by omega)
  obtain ⟨a, b, hab, hq⟩ := not_constantBelow_iff.1 hc
  obtain ⟨T, hT, hTn⟩ := Set.exists_subset_card_eq (s := Set.univ \ {e}) (n := a + b)
    (by have := Set.ncard_sdiff_singleton_add_one (Set.mem_univ e)
        rw [Set.ncard_univ] at this; omega)
  obtain ⟨S, hST, hSb⟩ := Set.exists_subset_card_eq (s := T) (n := b) (by omega)
  have heT : e ∉ T := fun h ↦ (hT h).2 rfl
  have heS : e ∉ S := fun h ↦ heT (hST h)
  have hA' : (insert e T).ncard = a + b + 1 := by rw [Set.ncard_insert_of_notMem heT, hTn]
  have hagree : ∀ i ∈ ({e}ᶜ : Set α), i ∈ T ↔ i ∈ insert e T :=
    fun i hi ↦ (or_iff_right hi).symm
  rcases hq with hq | hq
  · refine ⟨S, fun hdep ↦ hq ?_⟩
    have h₁ : (T ∩ S).ncard = b := by rw [Set.inter_eq_right.2 hST, hSb]
    have h₂ : (insert e T ∩ S).ncard = b := by
      rw [Set.inter_eq_right.2 (hST.trans (Set.subset_insert e T)), hSb]
    have e₁ : q.toDet T S ↔ q a b := by
      rw [toDet_iff_of_ncard hTn h₁, show a + b - b = a by omega]
    have e₂ : q.toDet (insert e T) S ↔ q (a + 1) b := by
      rw [toDet_iff_of_ncard hA' h₂, show a + b + 1 - b = a + 1 by omega]
    exact e₂.symm.trans ((Iff.of_eq (hdep hagree)).symm.trans e₁)
  · refine ⟨insert e S, fun hdep ↦ hq ?_⟩
    have h₁ : (T ∩ insert e S).ncard = b := by
      rw [Set.inter_insert_of_notMem heT, Set.inter_eq_right.2 hST, hSb]
    have h₂ : (insert e T ∩ insert e S).ncard = b + 1 := by
      rw [Set.inter_eq_right.2 (Set.insert_subset_insert hST), Set.ncard_insert_of_notMem heS, hSb]
    have e₁ : q.toDet T (insert e S) ↔ q a b := by
      rw [toDet_iff_of_ncard hTn h₁, show a + b - b = a by omega]
    have e₂ : q.toDet (insert e T) (insert e S) ↔ q a (b + 1) := by
      rw [toDet_iff_of_ncard hA' h₂, show a + b + 1 - (b + 1) = a by omega]
    exact e₂.symm.trans ((Iff.of_eq (hdep hagree)).symm.trans e₁)

end Dependence

end NumberTree

end Quantifier
