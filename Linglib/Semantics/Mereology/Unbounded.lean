module

public import Linglib.Semantics.Mereology.Basic

/-!
# Unbounded predicates

Kiparsky's boundedness weakens the reference properties of algebraic mereology so that the
smallest and the largest members of a predicate do not count against it. A predicate on a partial
order with a least element is *divisive* if each member that is not an atom has a proper part in
the predicate, *cumulative* if each member that is not an upper bound of the predicate is a proper
part of a member, and *unbounded* if it is divisive and cumulative and some member is a proper
part of another. Bare plurals and mass nouns are unbounded; a predicate that fails one of the
three conditions is bounded.

For a quantity of individuals, the pluralities whose number lies in a set `S` of numbers, the
three conditions are conditions on `S` and on how many individuals there are.

## Main definitions

* `Mereology.Boundedness.IsDivisive`, `Mereology.Boundedness.IsCumulative`: Kiparsky's divisive
  and cumulative reference.
* `Mereology.IsUnbounded`: a predicate that is divisive, cumulative and not quantized.

## Main results

* `Mereology.Boundedness.isDivisive_iff`, `Mereology.Boundedness.isCumulative_iff`: a predicate
  is divisive iff its minimal members are atoms, and cumulative iff its maximal members are upper
  bounds of it.
* `Mereology.isUnbounded_of_cum_of_forall_le`: a cumulative predicate closed under parts other
  than the null individual is unbounded unless it is quantized.
* `Mereology.isUnbounded_card_preimage_iff`: a quantity is unbounded iff it holds of one
  individual and of all of them and not of none, and there are two individuals.
* `Mereology.not_isUnbounded_card_preimage_Ici`: the pluralities of at least `k` individuals, for
  `k` at least two, are bounded.
* `Mereology.Boundedness.isCumulative_card_preimage_Ici`,
  `Mereology.Boundedness.isDivisive_card_preimage_Ici_iff`,
  `Mereology.qua_card_preimage_Ici_iff`: the pluralities of at least `k` individuals are
  cumulative, divisive only if `k` is one or exceeds the number of individuals, and quantized
  only if at most `k` individuals exist.

## Implementation notes

Kiparsky's divisive and cumulative reference are named in `Mereology.Boundedness`, since they are
not `DIV` and `CUM`, which ask for every part of a member and for every sum of two members. A
cumulative predicate is cumulative in Kiparsky's sense (`Boundedness.IsCumulative.of_cum`). A
divisive predicate is not divisive in his sense, since it holds of the null individual, which has
no proper part; `Boundedness.IsDivisive.of_forall_le` covers a predicate closed under parts
other than the null individual. Diversity, that no member is a proper part of another, is `QUA`,
so `IsUnbounded` has its negation as a field and diversity no predicate of its own.

## References

* [kiparsky-1998]
-/

@[expose] public section

namespace Mereology

/-! ### Boundedness -/

section Boundedness

variable {α : Type*} [PartialOrder α] [OrderBot α] (s : Set α)

/-- (35a): a predicate is *divisive* if each of its members that is not an atom has a proper part
in it. -/
def Boundedness.IsDivisive : Prop := ∀ x ∈ s, ¬ IsAtom x → ∃ y < x, y ∈ s

/-- (35b): a predicate is *cumulative* if each of its members that is not its supremum is a proper
part of a member. -/
def Boundedness.IsCumulative : Prop := ∀ x ∈ s, x ∉ upperBounds s → ∃ y, x < y ∧ y ∈ s

open Boundedness

/-- (36): a predicate is *unbounded* if it is divisive and cumulative and not diverse, where by
(35c) a predicate is diverse if no member is a proper part of another, Krifka's quantization. -/
@[mk_iff]
structure IsUnbounded : Prop where
  divisive : IsDivisive s
  cumulative : IsCumulative s
  not_qua : ¬ QUA s

variable {s}

theorem Boundedness.isDivisive_iff : IsDivisive s ↔ ∀ x, Minimal (· ∈ s) x → IsAtom x := by
  refine ⟨fun h x hx ↦ by_contra fun ha ↦ ?_, fun h x hx ha ↦ ?_⟩
  · obtain ⟨y, hyx, hy⟩ := h x hx.1 ha
    exact hyx.not_ge (hx.2 hy hyx.le)
  · obtain ⟨y, hy, hyx, hxy⟩ := (not_minimal_iff hx).1 (mt (h x) ha)
    exact ⟨y, lt_of_le_not_ge hyx hxy, hy⟩

omit [OrderBot α] in
theorem Boundedness.isCumulative_iff :
    IsCumulative s ↔ ∀ x, Maximal (· ∈ s) x → x ∈ upperBounds s := by
  refine ⟨fun h x hx ↦ by_contra fun hg ↦ ?_, fun h x hx hg ↦ ?_⟩
  · obtain ⟨y, hxy, hy⟩ := h x hx.1 hg
    exact hxy.not_ge (hx.2 hy hxy.le)
  · obtain ⟨y, hy, hxy, hyx⟩ := (not_maximal_iff hx).1 (mt (h x) hg)
    exact ⟨y, lt_of_le_not_ge hxy hyx, hy⟩

theorem IsUnbounded.not_subsingleton (h : IsUnbounded s) : ¬ s.Subsingleton :=
  fun hs ↦ h.not_qua (hs.isAntichain _)

@[simp]
theorem not_isUnbounded_singleton (x : α) : ¬ IsUnbounded ({x} : Set α) :=
  fun h ↦ h.not_subsingleton Set.subsingleton_singleton

theorem Boundedness.IsDivisive.of_forall_le (h0 : ⊥ ∉ s)
    (hd : ∀ ⦃x y⦄, x ∈ s → y ≤ x → y ≠ ⊥ → y ∈ s) : IsDivisive s :=
  isDivisive_iff.2 fun _ hx ↦ ⟨fun h ↦ h0 (h ▸ hx.1), fun _ hb ↦ by_contra fun hb0 ↦
    hb.not_ge (hx.2 (hd hx.1 hb.le hb0) hb.le)⟩

theorem Boundedness.IsCumulative.of_cum {α : Type*} [SemilatticeSup α] [OrderBot α] {s : Set α}
    (hc : CUM s) : IsCumulative s :=
  isCumulative_iff.2 fun _ hx ↦ ((cum_maximal_iff_isGreatest hc).1 hx).2

/-- A cumulative predicate that holds of every part of a member other than the null individual,
and not of the null individual, is unbounded unless it is quantized. -/
theorem isUnbounded_of_cum_of_forall_le {α : Type*} [SemilatticeSup α] [OrderBot α]
    {s : Set α} (hc : CUM s) (h0 : ⊥ ∉ s) (hd : ∀ ⦃x y⦄, x ∈ s → y ≤ x → y ≠ ⊥ → y ∈ s)
    (hq : ¬ QUA s) : IsUnbounded s :=
  ⟨.of_forall_le h0 hd, .of_cum hc, hq⟩

variable [Fintype α] [DecidableEq α] [DecidableLE α] [DecidableLT α] [DecidablePred (· ∈ s)]

instance : Decidable (IsDivisive s) := inferInstanceAs (Decidable (∀ x ∈ s, _ → ∃ y < x, _))

instance : Decidable (IsCumulative s) :=
  decidable_of_iff (∀ x ∈ s, ¬ (∀ y ∈ s, y ≤ x) → ∃ y, x < y ∧ y ∈ s) Iff.rfl

instance : Decidable (QUA s) :=
  decidable_of_iff (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y) Iff.rfl

instance : Decidable (IsUnbounded s) := decidable_of_iff _ (isUnbounded_iff s).symm

end Boundedness

/-! ### Quantities

A quantity of individuals is the pluralities whose number lies in a set `S` of numbers, the
preimage of `S` under `Finset.card`. Whether it is divisive, cumulative or diverse depends on `S`
and on the number of individuals there are. -/

section Card

variable {ι : Type*} [Fintype ι] {S : Set ℕ}

open Boundedness

theorem Boundedness.isDivisive_card_preimage_iff :
    IsDivisive (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      (∀ k ∈ S, Fintype.card ι < k) ∨ (0 ∉ S ∧ 1 ∈ S) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    obtain ⟨hex, h01⟩ := hc
    have hex' : ∃ k, k ∈ S ∧ k ≤ Fintype.card ι := by simpa using hex
    obtain ⟨hmS, hmn⟩ := Nat.find_spec hex'
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := Nat.find hex') (by rw [Finset.card_univ]; exact hmn)
    by_cases h1 : Nat.find hex' = 1
    · refine h01 ⟨fun h0 ↦ ?_, h1 ▸ hmS⟩
      exact absurd (Nat.find_min' hex' ⟨h0, Nat.zero_le _⟩) (by omega)
    · obtain ⟨y, hy, hyS⟩ := h t (by simpa [ht] using hmS)
        (by rw [isAtom_finset_iff_card_eq_one, ht]; exact h1)
      have := Finset.card_lt_card hy
      exact absurd (Nat.find_min' hex' ⟨hyS, by omega⟩) (by omega)
  · rintro (h | ⟨h0, h1⟩) x hx ha
    · exact absurd (h _ hx) (Finset.card_le_univ x).not_gt
    · rw [isAtom_finset_iff_card_eq_one] at ha
      have hx0 : x.card ≠ 0 := fun h ↦ h0 (h ▸ hx)
      obtain ⟨y, hyx, hy⟩ := Finset.exists_subset_card_eq (s := x) (n := 1) (by omega)
      exact ⟨y, Finset.ssubset_iff_subset_ne.2 ⟨hyx, fun h ↦ ha (h ▸ hy)⟩, by simpa [hy] using h1⟩

theorem Boundedness.isCumulative_card_preimage_iff :
    IsCumulative (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      Fintype.card ι ∈ S ∨ ∀ k ∈ S, k ≤ Fintype.card ι → k = 0 := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    obtain ⟨hn, hex⟩ := hc
    push Not at hex
    obtain ⟨k, hkS, hkn, hk0⟩ := hex
    have hex' : ∃ d, Fintype.card ι - d ∈ S ∧ d < Fintype.card ι :=
      ⟨Fintype.card ι - k, by rwa [Nat.sub_sub_self hkn], by omega⟩
    obtain ⟨hdS, hdn⟩ := Nat.find_spec hex'
    have hd0 : Nat.find hex' ≠ 0 := fun h0 ↦ hn (by simpa [h0] using hdS)
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := Fintype.card ι - Nat.find hex') (by simp)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ t := by
      by_contra hall
      push Not at hall
      have : t = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      rw [this, Finset.card_univ] at ht
      omega
    obtain ⟨u, hau, hu⟩ := Finset.exists_superset_card_eq (s := ({a} : Finset ι))
      (n := Fintype.card ι - Nat.find hex') (by simp; omega) (by omega)
    obtain ⟨y, hty, hyS⟩ := h t (by simpa [ht] using hdS) fun hub ↦
      ha (hub (show u ∈ Finset.card ⁻¹' S by simpa [hu] using hdS) (hau (by simp)))
    have h1 := Finset.card_lt_card hty
    have h2 := Finset.card_le_univ y
    refine absurd (Nat.find_min' hex' (m := Fintype.card ι - y.card) ⟨?_, by omega⟩) (by omega)
    rwa [Nat.sub_sub_self h2]
  · rintro (hn | h0) x hx hub
    · refine ⟨Finset.univ, lt_of_le_of_ne (Finset.subset_univ x) fun h ↦ hub ?_, by simpa using hn⟩
      exact h ▸ fun y _ ↦ Finset.subset_univ y
    · refine absurd (fun y hy ↦ ?_) hub
      have := h0 _ hy (Finset.card_le_univ y)
      rw [Finset.card_eq_zero.1 this]
      exact Finset.empty_subset x

theorem qua_card_preimage_iff :
    QUA (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      ∀ k ∈ S, ∀ m ∈ S, k ≤ Fintype.card ι → m ≤ Fintype.card ι → k = m := by
  refine ⟨fun h ↦ ?_, fun h x hx y hy hne hle ↦ hne ?_⟩
  · have key : ∀ k ∈ S, ∀ m ∈ S, m ≤ Fintype.card ι → ¬ k < m := fun k hk m hm hmn hkm ↦ by
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset ι)) (n := m) (by rw [Finset.card_univ]; exact hmn)
      obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (s := t) (n := k) (by omega)
      exact h (show u ∈ Finset.card ⁻¹' S by simpa [hu] using hk)
        (show t ∈ Finset.card ⁻¹' S by simpa [ht] using hm) (fun he ↦ by rw [he] at hu; omega) hut
    intro k hk m hm hkn hmn
    exact le_antisymm (not_lt.1 (key m hm k hk hkn)) (not_lt.1 (key k hk m hm hmn))
  · exact Finset.eq_of_subset_of_card_le hle
      (h _ hy _ hx (Finset.card_le_univ y) (Finset.card_le_univ x)).le

/-- A quantity is unbounded exactly when it holds of a single individual and of all the
individuals together and not of none, and there are two individuals: the numbers in between do
not matter. -/
theorem isUnbounded_card_preimage_iff :
    IsUnbounded (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      0 ∉ S ∧ 1 ∈ S ∧ Fintype.card ι ∈ S ∧ 2 ≤ Fintype.card ι := by
  rw [isUnbounded_iff, isDivisive_card_preimage_iff, isCumulative_card_preimage_iff,
    qua_card_preimage_iff]
  refine ⟨fun ⟨hd, hc, hq⟩ ↦ ?_, fun ⟨h0, h1, hn, h2⟩ ↦ ⟨.inr ⟨h0, h1⟩, .inl hn,
    fun hq ↦ absurd (hq 1 h1 _ hn (by omega) le_rfl) (by omega)⟩⟩
  obtain ⟨k, hk, hkn⟩ : ∃ k ∈ S, k ≤ Fintype.card ι := by
    by_contra hne
    push Not at hne
    exact hq fun k hk m _ hkn _ ↦ absurd hkn (hne k hk).not_ge
  rcases hd with hd | ⟨h0, h1⟩
  · exact absurd (hd k hk) (by omega)
  refine ⟨h0, h1, hc.resolve_right fun h ↦ h0 (h k hk hkn ▸ hk), ?_⟩
  by_contra h2
  refine hq fun a ha b hb han hbn ↦ ?_
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
  have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
  omega

theorem isUnbounded_card_preimage_Ici_one_iff :
    IsUnbounded (Finset.card ⁻¹' Set.Ici 1 : Set (Finset ι)) ↔ 2 ≤ Fintype.card ι := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Ici]
  omega

/-- The pluralities of at least `k` individuals, for `k` at least two, are bounded however many
individuals there are: a bare plural on its exclusive reading, *many*, a quantity above a
standard. -/
theorem not_isUnbounded_card_preimage_Ici {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsUnbounded (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)) := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Ici]
  omega

theorem Boundedness.isCumulative_card_preimage_Ici (k : ℕ) :
    IsCumulative (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)) :=
  isCumulative_card_preimage_iff.2 <| (le_or_gt k (Fintype.card ι)).imp_right
    fun h _ hm hmn ↦ absurd (hm.trans hmn) h.not_ge

theorem Boundedness.isDivisive_card_preimage_Ici_iff {k : ℕ} :
    IsDivisive (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)) ↔ Fintype.card ι < k ∨ k = 1 := by
  rw [isDivisive_card_preimage_iff]
  simp only [Set.mem_Ici]
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact .inl (h k le_rfl)
    · exact .inr (by omega)
  · rintro (h | h)
    · exact .inl fun _ hm ↦ by omega
    · exact .inr (by omega)

theorem qua_card_preimage_Ici_iff {k : ℕ} :
    QUA (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)) ↔ Fintype.card ι ≤ k := by
  rw [qua_card_preimage_iff]
  simp only [Set.mem_Ici]
  refine ⟨fun h ↦ not_lt.1 fun hlt ↦ ?_, fun h a ha b hb han hbn ↦ by omega⟩
  exact hlt.ne (h k le_rfl _ hlt.le hlt.le le_rfl)

/-- The pluralities of at most `k` individuals are unbounded only where there are between two
and `k` individuals. -/
theorem isUnbounded_card_preimage_Icc_one_iff {k : ℕ} :
    IsUnbounded (Finset.card ⁻¹' Set.Icc 1 k : Set (Finset ι)) ↔
      2 ≤ Fintype.card ι ∧ Fintype.card ι ≤ k := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Icc]
  omega

/-- The quantity of one individual or all of them is unbounded, though it is not closed under
parts. -/
theorem isUnbounded_card_preimage_pair (h : 2 ≤ Fintype.card ι) :
    IsUnbounded (Finset.card ⁻¹' {1, Fintype.card ι} : Set (Finset ι)) :=
  isUnbounded_card_preimage_iff.2 ⟨by simp; omega, by simp, by simp, h⟩

end Card

end Mereology
