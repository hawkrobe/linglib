module

public import Linglib.Semantics.Exhaustification.InnocentInclusion

/-!
# Exhaustifying a prejacent that its alternatives cover

A prejacent `φ` is covered by alternatives when it entails their disjunction, `φ ⊆ ⋃ i, x i`. The
alternatives then cannot all be denied together with `φ`, so none of them is innocently
excludable, and when they are jointly consistent with `φ` all are innocently includable:
`exhII` conjoins them. Free choice is the case where `φ` is the disjunction of the alternatives,
a possibility modal over a disjunction with the modal over each disjunct. The prejacent need not
be that disjunction. A conditional with a disjunctive antecedent and a generic with a disjunctive
restrictor entail the disjunction of their single-disjunct alternatives without being equivalent
to it.

## Main results

* `Exhaustification.exhII_eq_inter_of_subset_union`: two covering alternatives are conjoined.
* `Exhaustification.exhII_pair`: with a further alternative that entails both, the two are
  conjoined and the further one denied.
* `Exhaustification.exhII_pair_inter`: when the further alternative is their conjunction, it is
  denied and the two are not asserted.
* `Exhaustification.exhII_insert_range`: a covering family of alternatives is conjoined.
* `Exhaustification.exhII_quantified`: a disjunction under a quantifier, with alternatives that
  weaken the quantifier, gives universal free choice.

## References

* [fox-2007]
* [bar-lev-fox-2020]
-/

@[expose] public section

namespace Exhaustification

variable {World ι : Type*}

section Pair

variable {φ d₁ d₂ c : Set World} {w₁ w₂ : World}

theorem isMinimalCover_pair (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : w₁ ∈ φ ∩ d₁ ∧ w₁ ∉ d₂ ∪ c)
    (h₂ : w₂ ∈ φ ∩ d₂ ∧ w₂ ∉ d₁ ∪ c) : IsMinimalCover {φ, d₁, d₂, c} φ {w₁, w₂} := by
  obtain ⟨⟨hw₁, hw₁₁⟩, hw₁'⟩ := h₁
  obtain ⟨⟨hw₂, hw₂₂⟩, hw₂'⟩ := h₂
  simp only [Set.mem_union, not_or] at hw₁' hw₂'
  refine ⟨by rintro v (rfl | rfl) <;> assumption, fun w hw ↦ ?_, ?_⟩
  · rcases hcov hw with h | h
    · refine ⟨w₁, by simp, altLE_iff.2 fun q hq hq' ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hw, h, absurd hq' hw₁'.1, absurd hq' hw₁'.2]
    · refine ⟨w₂, by simp, altLE_iff.2 fun q hq hq' ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [hw, absurd hq' hw₂'.1, h, absurd hq' hw₂'.2]
  · intro v hv u hu huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hu
    rcases hv with rfl | rfl <;> rcases hu with rfl | rfl
    · exact huv
    · exact absurd (altLE_iff.1 huv _ (by simp) hw₂₂) hw₁'.1
    · exact absurd (altLE_iff.1 huv _ (by simp) hw₁₁) hw₂'.1
    · exact huv

theorem exhII_pair (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : ∃ w ∈ φ ∩ d₁, w ∉ d₂ ∪ c)
    (h₂ : ∃ w ∈ φ ∩ d₂, w ∉ d₁ ∪ c) (h : ∃ w ∈ φ ∩ d₁ ∩ d₂, w ∉ c) :
    exhᴵᴱ⁺ᴵᴵ {φ, d₁, d₂, c} φ = (φ ∩ d₁ ∩ d₂) \ c := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  obtain ⟨w₀, ⟨⟨hw₀, hw₀₁⟩, hw₀₂⟩, hw₀c⟩ := h
  have hM := isMinimalCover_pair hcov hw₁ hw₂
  obtain ⟨⟨hw₁, hw₁₁⟩, hw₁'⟩ := hw₁
  obtain ⟨⟨hw₂, hw₂₂⟩, hw₂'⟩ := hw₂
  simp only [Set.mem_union, not_or] at hw₁' hw₂'
  rw [hM.exhII_eq ⟨w₀, hw₀, ?_⟩]
  · ext w
    simp [hw₁, hw₂, hw₁₁, hw₂₂, hw₁'.1, hw₁'.2, hw₂'.1, hw₂'.2]
    tauto
  · simp [hw₁, hw₂, hw₁₁, hw₂₂, hw₁'.1, hw₁'.2, hw₂'.1, hw₂'.2, hw₀, hw₀₁, hw₀₂, hw₀c]

theorem exhII_pair_inter (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : ∃ w ∈ φ ∩ d₁, w ∉ d₂)
    (h₂ : ∃ w ∈ φ ∩ d₂, w ∉ d₁) : exhᴵᴱ⁺ᴵᴵ {φ, d₁, d₂, d₁ ∩ d₂} φ = φ \ (d₁ ∩ d₂) := by
  obtain ⟨w₁, ⟨hw₁, hw₁₁⟩, hw₁'⟩ := h₁
  obtain ⟨w₂, ⟨hw₂, hw₂₂⟩, hw₂'⟩ := h₂
  have hM := isMinimalCover_pair hcov (c := d₁ ∩ d₂)
    ⟨⟨hw₁, hw₁₁⟩, fun h ↦ hw₁' (h.elim id And.right)⟩
    ⟨⟨hw₂, hw₂₂⟩, fun h ↦ hw₂' (h.elim id And.left)⟩
  have hIE : ∀ q, q ∈ IE {φ, d₁, d₂, d₁ ∩ d₂} φ ↔ q = d₁ ∩ d₂ := by
    intro q
    constructor
    · intro hq
      have := (hM.mem_IE_iff hq.1).1 hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at this
      rcases hq.1 with rfl | rfl | rfl | rfl
      exacts [absurd hw₁ this.1, absurd hw₁₁ this.1, absurd hw₂₂ this.2, rfl]
    · rintro rfl
      exact (hM.mem_IE_iff (by simp)).2 (by simp [hw₁', hw₂'])
  have hMI : ∀ d ∈ ({d₁, d₂} : Set (Set World)), ∀ w ∈ φ ∩ d, w ∉ d₁ ∩ d₂ →
      Maximal (IsConsistentInclusion {φ, d₁, d₂, d₁ ∩ d₂} φ) {φ, d} := by
    intro d hd w ⟨hw, hwd⟩ hw'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    refine ⟨⟨?_, w, ⟨hw, fun q hq ↦ ((hIE q).1 hq) ▸ hw'⟩, ?_⟩,
      fun R' ⟨hR', u, hu, huR⟩ hRR' r hr ↦ ?_⟩
    · rcases hd with rfl | rfl <;> rintro r (rfl | rfl) <;> simp
    · rintro ψ (rfl | rfl)
      exacts [hw, hwd]
    · have hud : u ∈ d := huR d (hRR' (Or.inr rfl))
      have hu' : u ∉ d₁ ∩ d₂ := hu.2 _ ((hIE _).2 rfl)
      rcases hR' hr with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hd with rfl | rfl
        · exact Or.inr rfl
        · exact absurd ⟨huR r hr, hud⟩ hu'
      · rcases hd with rfl | rfl
        · exact absurd ⟨hud, huR r hr⟩ hu'
        · exact Or.inr rfl
      · exact absurd (huR _ hr) hu'
  ext w
  constructor
  · rintro ⟨hw, hIEw, -⟩
    exact ⟨hw, hIEw _ ((hIE _).2 rfl)⟩
  · rintro ⟨hw, hw'⟩
    refine ⟨hw, fun q hq ↦ ((hIE q).1 hq) ▸ hw', fun r hr ↦ ?_⟩
    have h₁ := hr.2 _ (hMI d₁ (by simp) w₁ ⟨hw₁, hw₁₁⟩ (fun h ↦ hw₁' h.2))
    have h₂ := hr.2 _ (hMI d₂ (by simp) w₂ ⟨hw₂, hw₂₂⟩ (fun h ↦ hw₂' h.1))
    rcases h₁ with rfl | rfl
    · exact hw
    · rcases h₂ with rfl | h
      · exact hw
      · exact absurd (h ▸ hw₁₁) hw₁'

theorem cell_pair_inter (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : ∃ w ∈ φ ∩ d₁, w ∉ d₂)
    (h₂ : ∃ w ∈ φ ∩ d₂, w ∉ d₁) : cell {φ, d₁, d₂, d₁ ∩ d₂} φ = ∅ := by
  obtain ⟨w₁, ⟨hw₁, hw₁₁⟩, hw₁'⟩ := h₁
  obtain ⟨w₂, ⟨hw₂, hw₂₂⟩, hw₂'⟩ := h₂
  rw [(isMinimalCover_pair hcov (c := d₁ ∩ d₂) ⟨⟨hw₁, hw₁₁⟩, fun h ↦ hw₁' (h.elim id And.right)⟩
    ⟨⟨hw₂, hw₂₂⟩, fun h ↦ hw₂' (h.elim id And.left)⟩).cell_eq]
  ext w
  simp [hw₁, hw₂, hw₁₁, hw₂₂, hw₁', hw₂']
  tauto

theorem mem_II_pair_iff (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : ∃ w ∈ φ ∩ d₁, w ∉ d₂ ∪ c)
    (h₂ : ∃ w ∈ φ ∩ d₂, w ∉ d₁ ∪ c) (h : ∃ w ∈ φ ∩ d₁ ∩ d₂, w ∉ c) {r : Set World} :
    r ∈ II {φ, d₁, d₂, c} φ ↔ r = φ ∨ r = d₁ ∨ r = d₂ := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  obtain ⟨w₀, ⟨⟨hw₀, hw₀₁⟩, hw₀₂⟩, hw₀c⟩ := h
  have hM := isMinimalCover_pair hcov hw₁ hw₂
  obtain ⟨⟨hw₁, hw₁₁⟩, hw₁'⟩ := hw₁
  obtain ⟨⟨hw₂, hw₂₂⟩, hw₂'⟩ := hw₂
  simp only [Set.mem_union, not_or] at hw₁' hw₂'
  rw [hM.mem_II_iff ⟨w₀, hw₀, by
    simp [hw₁, hw₂, hw₁₁, hw₂₂, hw₁'.1, hw₁'.2, hw₂'.1, hw₂'.2, hw₀, hw₀₁, hw₀₂, hw₀c]⟩]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd h (not_or.2 ⟨hw₁'.2, hw₂'.2⟩)
  · rintro (rfl | rfl | rfl) <;> simp [hw₁, hw₂, hw₁₁, hw₂₂]

theorem mem_IE_pair_iff (hcov : φ ⊆ d₁ ∪ d₂) (h₁ : ∃ w ∈ φ ∩ d₁, w ∉ d₂ ∪ c)
    (h₂ : ∃ w ∈ φ ∩ d₂, w ∉ d₁ ∪ c) {q : Set World} :
    q ∈ IE {φ, d₁, d₂, c} φ ↔ q = c := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have hM := isMinimalCover_pair hcov hw₁ hw₂
  obtain ⟨⟨hw₁, hw₁₁⟩, hw₁'⟩ := hw₁
  obtain ⟨⟨hw₂, hw₂₂⟩, hw₂'⟩ := hw₂
  simp only [Set.mem_union, not_or] at hw₁' hw₂'
  refine ⟨fun hq ↦ ?_, ?_⟩
  · have := (hM.mem_IE_iff hq.1).1 hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at this
    rcases hq.1 with rfl | rfl | rfl | rfl
    exacts [absurd hw₁ this.1, absurd hw₁₁ this.1, absurd hw₂₂ this.2, rfl]
  · rintro rfl
    exact (hM.mem_IE_iff (by simp)).2 (by simp [hw₁'.2, hw₂'.2])

end Pair

section Cover

variable {φ : Set World} {x : ι → Set World}

theorem exhII_insert_range (hcov : φ ⊆ ⋃ i, x i)
    (hsep : ∀ i, ∃ w ∈ φ ∩ x i, ∀ j, j ≠ i → w ∉ x j) (h : ∃ w ∈ φ, ∀ i, w ∈ x i) :
    exhᴵᴱ⁺ᴵᴵ (insert φ (Set.range x)) φ = φ ∩ ⋂ i, x i := by
  have hM : IsMinimalCover (insert φ (Set.range x)) φ
      {w | ∃ i, w ∈ φ ∩ x i ∧ ∀ j, j ≠ i → w ∉ x j} := by
    refine ⟨fun v ⟨i, hv, _⟩ ↦ hv.1, fun w hw ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hw)
      obtain ⟨v, hv, hv'⟩ := hsep i
      refine ⟨v, ⟨i, hv, hv'⟩, altLE_iff.2 ?_⟩
      rintro q hq hvq
      rcases hq with rfl | ⟨j, rfl⟩
      · exact hw
      · by_cases hji : j = i
        · exact hji ▸ hi
        · exact absurd hvq (hv' j hji)
    · rintro v ⟨i, hv, hv'⟩ u ⟨j, hu, hu'⟩ huv
      by_cases hji : j = i
      · subst hji
        refine altLE_iff.2 ?_
        rintro q hq hvq
        rcases hq with rfl | ⟨k, rfl⟩
        · exact hu.1
        · by_cases hkj : k = j
          · exact hkj ▸ hu.2
          · exact absurd hvq (hv' k hkj)
      · exact absurd (altLE_iff.1 huv _ (Or.inr ⟨j, rfl⟩) hu.2) (hv' j hji)
  have hφ : ∀ w ∈ φ, ∃ v ∈ {w | ∃ i, w ∈ φ ∩ x i ∧ ∀ j, j ≠ i → w ∉ x j}, v ∈ φ := fun w hw ↦ by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hcov hw)
    obtain ⟨v, hv, hv'⟩ := hsep i
    exact ⟨v, ⟨i, hv, hv'⟩, hv.1⟩
  have hx : ∀ i, ∃ v ∈ {w | ∃ i, w ∈ φ ∩ x i ∧ ∀ j, j ≠ i → w ∉ x j}, v ∈ x i := fun i ↦ by
    obtain ⟨v, hv, hv'⟩ := hsep i
    exact ⟨v, ⟨i, hv, hv'⟩, hv.2⟩
  obtain ⟨w₀, hw₀, hw₀x⟩ := h
  rw [hM.exhII_eq ⟨w₀, hw₀, ?_⟩]
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hw, h⟩
      exact ⟨hw, fun i ↦ (h (x i) (Or.inr ⟨i, rfl⟩)).2 (hx i)⟩
    · rintro ⟨hw, h⟩
      refine ⟨hw, ?_⟩
      rintro q (rfl | ⟨i, rfl⟩)
      exacts [⟨fun _ ↦ hφ w hw, fun _ ↦ hw⟩, ⟨fun _ ↦ hx i, fun _ ↦ h i⟩]
  · rintro q (rfl | ⟨i, rfl⟩)
    exacts [⟨fun _ ↦ hφ w₀ hw₀, fun _ ↦ hw₀⟩, ⟨fun _ ↦ hx i, fun _ ↦ hw₀x i⟩]

end Cover

section Quantified

variable {φ s₁ s₂ sb e e₁ e₂ eb : Set World}

/-- Exhaustifying a disjunction under a quantifier yields universal free choice. The
alternatives replace the disjunction by its disjuncts and their conjunction and the quantifier by
a weaker one (`s` strong, `e` weak, `b` conjunctive). When each prejacent world verifies one of
three patterns (either disjunct's strong alternative with the weak alternatives, or the weak
alternatives alone), each pattern is realized exactly, and asserting both strong disjunct
alternatives while denying the conjunctive ones is consistent, exhaustification does exactly
that. -/
theorem exhII_quantified
    (hcov : ∀ w ∈ φ, (w ∈ s₁ ∧ w ∈ e ∧ w ∈ e₁) ∨ (w ∈ s₂ ∧ w ∈ e ∧ w ∈ e₂) ∨
      (w ∈ e ∧ w ∈ e₁ ∧ w ∈ e₂))
    (h₁ : ∃ w ∈ φ, w ∈ s₁ ∧ w ∈ e ∧ w ∈ e₁ ∧ w ∉ s₂ ∧ w ∉ sb ∧ w ∉ e₂ ∧ w ∉ eb)
    (h₂ : ∃ w ∈ φ, w ∈ s₂ ∧ w ∈ e ∧ w ∈ e₂ ∧ w ∉ s₁ ∧ w ∉ sb ∧ w ∉ e₁ ∧ w ∉ eb)
    (h₃ : ∃ w ∈ φ, w ∈ e ∧ w ∈ e₁ ∧ w ∈ e₂ ∧ w ∉ s₁ ∧ w ∉ s₂ ∧ w ∉ sb ∧ w ∉ eb)
    (h : ∃ w ∈ φ, w ∈ s₁ ∧ w ∈ s₂ ∧ w ∈ e ∧ w ∈ e₁ ∧ w ∈ e₂ ∧ w ∉ sb ∧ w ∉ eb) :
    exhᴵᴱ⁺ᴵᴵ {φ, s₁, s₂, sb, e, e₁, e₂, eb} φ = (φ ∩ s₁ ∩ s₂ ∩ e ∩ e₁ ∩ e₂) \ (sb ∪ eb) := by
  obtain ⟨w₁, hw₁, hw₁s₁, hw₁e, hw₁e₁, hw₁s₂, hw₁sb, hw₁e₂, hw₁eb⟩ := h₁
  obtain ⟨w₂, hw₂, hw₂s₂, hw₂e, hw₂e₂, hw₂s₁, hw₂sb, hw₂e₁, hw₂eb⟩ := h₂
  obtain ⟨w₃, hw₃, hw₃e, hw₃e₁, hw₃e₂, hw₃s₁, hw₃s₂, hw₃sb, hw₃eb⟩ := h₃
  obtain ⟨w₀, hw₀, hw₀s₁, hw₀s₂, hw₀e, hw₀e₁, hw₀e₂, hw₀sb, hw₀eb⟩ := h
  have hM : IsMinimalCover {φ, s₁, s₂, sb, e, e₁, e₂, eb} φ {w₁, w₂, w₃} := by
    refine ⟨by rintro v (rfl | rfl | rfl) <;> assumption, fun w hw ↦ ?_, ?_⟩
    · rcases hcov w hw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine ⟨w₁, by simp, altLE_iff.2 fun q hq hq' ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hw, h1, absurd hq' hw₁s₂, absurd hq' hw₁sb, h2, h3, absurd hq' hw₁e₂,
          absurd hq' hw₁eb]
      · refine ⟨w₂, by simp, altLE_iff.2 fun q hq hq' ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hw, absurd hq' hw₂s₁, h1, absurd hq' hw₂sb, h2, absurd hq' hw₂e₁, h3,
          absurd hq' hw₂eb]
      · refine ⟨w₃, by simp, altLE_iff.2 fun q hq hq' ↦ ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hw, absurd hq' hw₃s₁, absurd hq' hw₃s₂, absurd hq' hw₃sb, h1, h2, h3,
          absurd hq' hw₃eb]
    · intro v hv u hu huv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hu
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      · exact huv
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₂s₂) hw₁s₂
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₃e₂) hw₁e₂
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₁s₁) hw₂s₁
      · exact huv
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₃e₁) hw₂e₁
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₁s₁) hw₃s₁
      · exact absurd (altLE_iff.1 huv _ (by simp) hw₂s₂) hw₃s₂
      · exact huv
  rw [hM.exhII_eq ⟨w₀, hw₀, ?_⟩]
  · ext w
    simp [hw₁, hw₁s₁, hw₁e, hw₁e₁, hw₁s₂, hw₁sb, hw₁e₂, hw₁eb, hw₂, hw₂s₂, hw₂e, hw₂e₂, hw₂s₁,
      hw₂sb, hw₂e₁, hw₂eb, hw₃, hw₃e, hw₃e₁, hw₃e₂, hw₃s₁, hw₃s₂, hw₃sb, hw₃eb]
    tauto
  · simp [hw₁, hw₁s₁, hw₁e, hw₁e₁, hw₁s₂, hw₁sb, hw₁e₂, hw₁eb, hw₂, hw₂s₂, hw₂e, hw₂e₂, hw₂s₁,
      hw₂sb, hw₂e₁, hw₂eb, hw₃, hw₃e, hw₃e₁, hw₃e₂, hw₃s₁, hw₃s₂, hw₃sb, hw₃eb, hw₀, hw₀s₁, hw₀s₂,
      hw₀e, hw₀e₁, hw₀e₂, hw₀sb, hw₀eb]

end Quantified

/-- Two alternatives whose union covers the prejacent, neither entailed by it, are both
innocently includable when they are jointly consistent with it: exhaustification conjoins them.
Free choice is the case where the prejacent is their disjunction. -/
theorem exhII_eq_inter_of_subset_union {φ p q : Set World} (hcov : φ ⊆ p ∪ q)
    (hp : (φ \ p).Nonempty) (hq : (φ \ q).Nonempty) (hpq : (φ ∩ p ∩ q).Nonempty) :
    exhᴵᴱ⁺ᴵᴵ {φ, p, q} φ = φ ∩ p ∩ q := by
  have hfin : ({φ, p, q} : Set (Set World)).Finite := by simp
  have hIE (a : Set World) : ¬ a ∈ IE {φ, p, q} φ := fun ha ↦ by
    rcases ha.1 with rfl | rfl | rfl
    · exact notMem_IE_of_phi_subset hfin (hp.mono Set.sdiff_subset) subset_rfl ha
    · exact notMem_IE_of_subset_union _ _ hfin (by simp) (by simp) hcov hq ha
    · exact notMem_IE_of_subset_union _ _ hfin (by simp) (by simp) (Set.union_comm a p ▸ hcov) hp ha
  have hcell : cell {φ, p, q} φ = φ ∩ p ∩ q := by
    ext w
    simp only [mem_cell, hIE, not_false_eq_true, false_imp_iff, implies_true, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_inter_iff]
    tauto
  rw [exhII_eq_cell_of_cell_nonempty _ _ (hcell ▸ hpq), hcell]

/-- A prejacent that entails the disjunction of two alternatives, is entailed by their
conjunction and entails neither strengthens to their conjunction. -/
theorem exhII_eq_inter_of_inter_subset {φ p q : Set World} (hcov : φ ⊆ p ∪ q) (hsub : p ∩ q ⊆ φ)
    (hp : ¬ φ ⊆ p) (hq : ¬ φ ⊆ q) (hpq : (p ∩ q).Nonempty) : exhᴵᴱ⁺ᴵᴵ {φ, p, q} φ = p ∩ q := by
  rw [exhII_eq_inter_of_subset_union hcov (Set.sdiff_nonempty.2 hp) (Set.sdiff_nonempty.2 hq)
    (by rwa [Set.inter_assoc, Set.inter_eq_right.2 hsub]), Set.inter_assoc,
    Set.inter_eq_right.2 hsub]

end Exhaustification
