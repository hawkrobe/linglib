module

public import Linglib.Logic.Nonmonotonic.Rational
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Core.Order.Minimals
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Sum.Order

/-!
# The consequence relation of an ordering of worlds

A ranking of worlds by normality defines a consequence relation: `ψ` follows from `φ` when `ψ`
holds toward the bottom of the ranking on the `φ`-worlds, that is, when it is in the filter
`Filter.atBotOn`. This needs no Limit Assumption: following Burgess the relation is preferential
over every ranking, and it is rational over every total one. Under well-foundedness it is the
relation of the minimal worlds, which without well-foundedness can fail cautious monotonicity.
A rational relation given by a choice of worlds is the relation of the minimal worlds of a
well-founded total preorder within the worlds chosen for some proposition. On finitely many worlds
every rational relation preserving consistency is the relation of a total preorder.

## Main results

* `Nonmonotonic.isPreferential_atBotOn`: every ranking defines a preferential relation.
* `Nonmonotonic.isRational_atBotOn`: every total ranking defines a rational relation.
* `Nonmonotonic.isPreferential_minimals_iff`: the relation of the minimal worlds is preferential
  exactly when the strict order is well-founded.
* `Nonmonotonic.exists_minimals_inter_eq_iff`, `Nonmonotonic.exists_minimals_eq_iff`: rational
  choice is choice of the most normal worlds within a fixed set, every world when the choice
  preserves consistency.
* `Nonmonotonic.isRational_and_iff_exists_atBotOn_eq`: completeness on finite worlds.

## Implementation notes

The consequence relation is that of a ranking `f : W → β` into a preordered type, so that
ordering sources, ranking functions and epistemic states each determine their own order on the
same worlds; a preorder on the worlds is the ranking `id` under that order.

## References

* [burgess-1981]
* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Nonmonotonic

open Filter

variable {W : Type*} {r : Set W → Set W → Prop} {φ ψ χ : Set W}

/-! ### The consequence relation of a ranking -/

/-- The consequence relation of a ranking, under which `ψ` follows from `φ` when it holds toward
the bottom of the ranking on the `φ`-worlds, is preferential, with no Limit Assumption
([burgess-1981]). -/
theorem isPreferential_atBotOn {β : Type*} [Preorder β] (f : W → β) :
    IsPreferential fun φ ψ ↦ ψ ∈ atBotOn f φ where
  refl _ := self_mem_atBotOn
  rightWeakening := mem_of_superset
  and := inter_mem
  or h h' := atBotOn_union_le (mem_sup.2 ⟨h, h'⟩)
  cautiousMonotonicity h h' := (atBotOn_inter_of_mem h).le h'

/-- The consequence relation of a total ranking is rational. -/
theorem isRational_atBotOn {β : Type*} [Preorder β] [Std.Total (α := β) (· ≤ ·)] (f : W → β) :
    IsRational fun φ ψ ↦ ψ ∈ atBotOn f φ where
  toIsPreferential := isPreferential_atBotOn f
  rationalMonotonicity h h' := (atBotOn_inter_of_frequently h').le (mem_inf_of_left h)

/-- Totality cannot be dropped. Let `0` be more normal than `2` and `1` comparable to
neither. Then normally `0` or `1` holds and it is not normal that `0` holds, yet given `1` or
`2` it is not normal that `0` or `1` holds, since `2` is then minimal. -/
theorem exists_not_isRational_atBotOn :
    ∃ p : Preorder (Fin 3), ¬ IsRational fun φ ψ ↦ ψ ∈ atBotOn[p] φ := by
  let p : Preorder (Fin 3) :=
    Preorder.ofLE (fun w v ↦ w = v ∨ w = 0 ∧ v = 2) (fun _ ↦ Or.inl rfl) (by decide)
  have hle : ∀ w v, p.le w v ↔ w = v ∨ w = 0 ∧ v = 2 := fun _ _ ↦ Iff.rfl
  refine ⟨p, fun h ↦ ?_⟩
  let := p
  simp only [atBotOn_eq_principal_of_wellFoundedLT, mem_principal, minimalFor_id] at h
  have h₁ : p.minimals Set.univ ⊆ {0, 1} := fun w hw ↦ by
    have := hw.2 (Set.mem_univ 0)
    simp only [hle] at this
    clear hw
    revert w; decide
  have h1 : (1 : Fin 3) ∈ p.minimals Set.univ :=
    ⟨trivial, fun v _ hv ↦ by revert hv; simp only [hle]; revert v; decide⟩
  have h2 : (2 : Fin 3) ∈ p.minimals (Set.univ ∩ {1, 2}) :=
    ⟨⟨trivial, by simp⟩, fun v hv hv2 ↦ by
      rcases hv.2 with rfl | rfl
      · revert hv2; simp only [hle]; decide
      · exact Or.inl rfl⟩
  have h₃ := h.rationalMonotonicity h₁ (fun h' ↦ absurd (h' h1) (by simp)) h2
  simp at h₃

/-! ### The minimal worlds -/

/-- Under well-foundedness the relation of the minimal worlds is the necessity relation, and so
is preferential. -/
theorem isPreferential_minimals {p : Preorder W} (hp : WellFounded p.lt) :
    IsPreferential fun φ ψ ↦ p.minimals φ ⊆ ψ := by
  let := p
  have : WellFoundedLT W := hp
  have h := isPreferential_atBotOn (id : W → W)
  simp only [atBotOn_eq_principal_of_wellFoundedLT, mem_principal, minimalFor_id] at h
  exact h

theorem isRational_minimals {p : Preorder W} (hp : WellFounded p.lt) [Std.Total p.le] :
    IsRational fun φ ψ ↦ p.minimals φ ⊆ ψ := by
  let := p
  have : WellFoundedLT W := hp
  have h := isRational_atBotOn (id : W → W)
  simp only [atBotOn_eq_principal_of_wellFoundedLT, mem_principal, minimalFor_id] at h
  exact h

/-- The relation of the minimal worlds is preferential exactly when the strict order is
well-founded: a nonempty set without a minimal world violates cautious monotonicity. -/
theorem isPreferential_minimals_iff {p : Preorder W} :
    (IsPreferential fun φ ψ ↦ p.minimals φ ⊆ ψ) ↔ WellFounded p.lt := by
  refine ⟨fun h ↦ WellFounded.wellFounded_iff_has_min.2 ?_, isPreferential_minimals⟩
  intro D hne
  obtain ⟨u, hu⟩ := hne
  by_contra hD
  have hmin : p.minimals D = ∅ := Set.eq_empty_of_forall_notMem fun m hm ↦
    hD ⟨m, hm.1, fun x hx hlt ↦
      have h' := (@lt_iff_le_not_ge W p x m).1 hlt
      h'.2 (hm.2 hx h'.1)⟩
  have h₁ : p.minimals D ⊆ {u} := by rw [hmin]; exact Set.empty_subset _
  have hu' : u ∈ p.minimals (D ∩ {u}) :=
    ⟨⟨hu, rfl⟩, fun b hb _ ↦ (Set.mem_singleton_iff.1 hb.2) ▸ @le_refl W p u⟩
  exact h.cautiousMonotonicity h₁ hmin.subset hu'

/-- Well-foundedness cannot be dropped from the relation of the minimal worlds. Let the integers
descend without a least element beside a world comparable to no other, which is then the only
minimal world. Normally that world obtains, and so it or `0` does, yet given that it or `0`
obtains it is not normal that it does, since `0` is then minimal too. -/
theorem exists_not_isPreferential_minimals :
    ∃ p : Preorder (ℤ ⊕ Unit), ¬ IsPreferential fun φ ψ ↦ p.minimals φ ⊆ ψ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have h₁ : (inferInstance : Preorder (ℤ ⊕ Unit)).minimals Set.univ ⊆ {.inr ()} := by
    rintro (n | ⟨⟩) hn
    · have := hn.2 (Set.mem_univ (.inl (n - 1))) (Sum.inl_le_inl_iff.2 (by omega))
      exact absurd (Sum.inl_le_inl_iff.1 this) (by omega)
    · rfl
  have h₂ : (inferInstance : Preorder (ℤ ⊕ Unit)).minimals Set.univ ⊆ {.inr (), .inl 0} :=
    h₁.trans (by simp)
  have h₀ : (.inl 0 : ℤ ⊕ Unit) ∈
      (inferInstance : Preorder (ℤ ⊕ Unit)).minimals (Set.univ ∩ {.inr (), .inl 0}) := by
    refine ⟨⟨trivial, by simp⟩, fun b hb hb0 ↦ ?_⟩
    rcases hb.2 with rfl | rfl
    · exact absurd hb0 Sum.not_inr_le_inl
    · exact le_rfl
  exact absurd (h.cautiousMonotonicity h₂ h₁ h₀) (by simp)

/-! ### Completeness for rational relations -/

section Selection

variable {C : Set W → Set W}

namespace IsRational

/-- Under a rational relation of the form `C φ ⊆ ψ`, when the worlds selected for `φ` meet `ψ`,
the worlds selected for `φ ∩ ψ` are those selected for `φ` in `ψ`. Rational monotonicity gives one
inclusion and Or the other. -/
theorem inter_eq (h : IsRational fun φ ψ ↦ C φ ⊆ ψ) (hne : (C φ ∩ ψ).Nonempty) :
    C (φ ∩ ψ) = C φ ∩ ψ := by
  refine (Set.subset_inter (h.rationalMonotonicity (χ := C φ) subset_rfl ?_)
    ((h.refl _).trans Set.inter_subset_right)).antisymm ?_
  · obtain ⟨w, hw, hwψ⟩ := hne
    exact fun hsub ↦ hsub hw hwψ
  · have hor : C (φ ∩ ψ ∪ φ ∩ ψᶜ) ⊆ C (φ ∩ ψ) ∪ ψᶜ :=
      h.or Set.subset_union_left ((h.refl _).trans fun _ hw ↦ Or.inr hw.2)
    rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ] at hor
    exact fun w ⟨hw, hwψ⟩ ↦ (hor hw).resolve_right (not_not.2 hwψ)

/-- Arrow's form of `inter_eq`, for a part `t` of `s`. -/
theorem eq_inter_of_subset (h : IsRational fun φ ψ ↦ C φ ⊆ ψ) {s t : Set W} (hts : t ⊆ s)
    (hne : (C s ∩ t).Nonempty) : C t = C s ∩ t := by
  rw [← h.inter_eq hne, Set.inter_eq_right.2 hts]

variable (h : IsRational fun φ ψ ↦ C φ ⊆ ψ) {w v : W}
include h

theorem mem_of_mem_of_subset {s t : Set W} (hts : t ⊆ s) (hw : w ∈ C s) (hwt : w ∈ t) : w ∈ C t :=
  h.eq_inter_of_subset hts ⟨w, hw, hwt⟩ ▸ ⟨hw, hwt⟩

theorem mem_of_subset_of_mem {s t : Set W} (hts : t ⊆ s) (hne : (C s ∩ t).Nonempty)
    (hw : w ∈ C t) : w ∈ C s :=
  ((h.eq_inter_of_subset hts hne).subset hw).1

/-- A set containing a world selected for some set has a selected world. -/
theorem nonempty_of_mem (hw : w ∈ C ψ) (hwφ : w ∈ φ) : (C φ).Nonempty := by
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty] at he
  have := h.cautiousMonotonicity (φ := φ) (ψ := {w}) (χ := ∅) (he ▸ Set.empty_subset _) he.subset
  rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hwφ)] at this
  exact this (h.mem_of_mem_of_subset (Set.singleton_subset_iff.2 (h.refl ψ hw)) hw rfl)

/-- The ordering of a rational relation of the form `C φ ⊆ ψ`, under which `w` is at least as
normal as `v` when `w` is selected from `{w, v}` if `v` is. -/
@[reducible] def preorder : Preorder W :=
  Preorder.ofLE (fun w v ↦ v ∈ C {w, v} → w ∈ C {w, v}) (fun _ ↦ id) fun a b c hab hbc hc ↦ by
    have hab' : ({a, b} : Set W) ⊆ {a, b, c} := Set.pair_subset (by simp) (by simp)
    have hbc' : ({b, c} : Set W) ⊆ {a, b, c} := Set.pair_subset (by simp) (by simp)
    have hb : b ∈ C {a, b, c} → a ∈ C {a, b, c} := fun hb ↦
      h.mem_of_subset_of_mem hab' ⟨b, hb, by simp⟩
        (hab (h.mem_of_mem_of_subset hab' hb (by simp)))
    have hc' : c ∈ C {a, b, c} → b ∈ C {a, b, c} := fun hc ↦
      h.mem_of_subset_of_mem hbc' ⟨c, hc, by simp⟩
        (hbc (h.mem_of_mem_of_subset hbc' hc (by simp)))
    obtain ⟨u, hu⟩ := h.nonempty_of_mem (φ := {a, b, c}) hc (by simp)
    have ha : a ∈ C {a, b, c} := by
      rcases h.refl _ hu with rfl | rfl | rfl
      exacts [hu, hb hu, hb (hc' hu)]
    exact h.mem_of_mem_of_subset (Set.pair_subset (by simp) (by simp)) ha (by simp)

theorem le_preorder_iff : h.preorder.le w v ↔ (v ∈ C {w, v} → w ∈ C {w, v}) := Iff.rfl

theorem total_preorder : Std.Total h.preorder.le :=
  ⟨fun w v ↦ (em (v ∈ C {w, v})).symm.imp (fun hv hv' ↦ absurd hv' hv)
    fun hv _ ↦ Set.pair_comm w v ▸ hv⟩

/-- The ordering of the relation is its model: the worlds selected for `φ` are the most normal
`φ`-worlds among those selected for some set. -/
theorem minimals_preorder (φ : Set W) : h.preorder.minimals ((⋃ ψ, C ψ) ∩ φ) = C φ := by
  ext w
  have := h.total_preorder
  rw [Preorder.mem_minimals_iff_forall_le]
  refine ⟨fun ⟨⟨hw, hwφ⟩, hle⟩ ↦ ?_, fun hw ↦ ⟨⟨Set.mem_iUnion.2 ⟨φ, hw⟩, h.refl φ hw⟩,
    fun v hv _ ↦ h.mem_of_mem_of_subset (Set.pair_subset (h.refl φ hw) hv.2) hw (by simp)⟩⟩
  obtain ⟨ψ, hwψ⟩ := Set.mem_iUnion.1 hw
  obtain ⟨u, hu⟩ := h.nonempty_of_mem hwψ hwφ
  have hsub : ({w, u} : Set W) ⊆ φ := Set.pair_subset hwφ (h.refl φ hu)
  exact h.mem_of_subset_of_mem hsub ⟨u, hu, by simp⟩
    (hle u ⟨Set.mem_iUnion.2 ⟨φ, hu⟩, h.refl φ hu⟩ (h.mem_of_mem_of_subset hsub hu (by simp)))

theorem wellFounded_preorder_lt : WellFounded h.preorder.lt :=
  WellFounded.wellFounded_iff_has_min.2 fun φ hφ ↦ by
    have := h.total_preorder
    have key (m : W) (hm : ∀ x ∈ (⋃ ψ, C ψ) ∩ φ, h.preorder.le m x) :
        ∀ x ∈ φ, ¬ h.preorder.lt x m := fun x hx hlt ↦
      hlt.2 fun hx' ↦ hm x ⟨Set.mem_iUnion.2 ⟨_, hx'⟩, hx⟩ hx'
    rcases ((⋃ ψ, C ψ) ∩ φ).eq_empty_or_nonempty with he | ⟨x, hx, hxφ⟩
    · exact hφ.imp fun m hm ↦ ⟨hm, key m fun x hx ↦ absurd hx (he ▸ Set.notMem_empty x)⟩
    · obtain ⟨ψ, hxψ⟩ := Set.mem_iUnion.1 hx
      obtain ⟨m, hm⟩ := h.nonempty_of_mem hxψ hxφ
      exact ⟨m, h.refl φ hm, key m
        (Preorder.mem_minimals_iff_forall_le.1 (h.minimals_preorder φ ▸ hm)).2⟩

variable (hc : ∀ φ, C φ ⊆ ∅ → φ = ∅)
include hc

theorem iUnion_eq_univ : ⋃ ψ, C ψ = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ⟨{v},
    (Set.nonempty_iff_ne_empty.2 fun he ↦ Set.singleton_ne_empty v (hc _ he.subset)).elim
      fun _ hu ↦ h.refl {v} hu ▸ hu⟩

theorem minimals_preorder_of_consistent (φ : Set W) : h.preorder.minimals φ = C φ := by
  rw [← h.minimals_preorder φ, h.iUnion_eq_univ hc, Set.univ_inter]

end IsRational

/-- The relation of the minimal worlds within a fixed set is rational under a well-founded total
preorder. -/
theorem isRational_minimals_inter {p : Preorder W} (hp : WellFounded p.lt) [Std.Total p.le]
    (K : Set W) : IsRational fun φ ψ ↦ p.minimals (K ∩ φ) ⊆ ψ :=
  have h := isRational_minimals hp
  { refl := fun _ ↦ (h.refl _).trans Set.inter_subset_right
    rightWeakening := h.rightWeakening
    and := h.and
    or := fun h₁ h₂ ↦ Set.inter_union_distrib_left K _ _ ▸ h.or h₁ h₂
    cautiousMonotonicity := fun h₁ h₂ ↦ Set.inter_assoc K _ _ ▸ h.cautiousMonotonicity h₁ h₂
    rationalMonotonicity := fun h₁ h₂ ↦ Set.inter_assoc K _ _ ▸ h.rationalMonotonicity h₁ h₂ }

/-- A choice of worlds for each proposition is rational exactly when it is the choice of the most
normal worlds, under a well-founded total preorder, among the worlds of a fixed set. -/
theorem exists_minimals_inter_eq_iff :
    (∃ (p : Preorder W) (K : Set W), Std.Total p.le ∧ WellFounded p.lt ∧
      ∀ φ, p.minimals (K ∩ φ) = C φ) ↔ IsRational fun φ ψ ↦ C φ ⊆ ψ :=
  ⟨fun ⟨_, K, _, hwf, e⟩ ↦ by simpa only [e] using isRational_minimals_inter hwf K,
    fun h ↦ ⟨h.preorder, _, h.total_preorder, h.wellFounded_preorder_lt, h.minimals_preorder⟩⟩

/-- A choice of worlds for each proposition is the choice of the most normal worlds under a
well-founded total preorder exactly when the relation it defines is rational and preserves
consistency. -/
theorem exists_minimals_eq_iff :
    (∃ p : Preorder W, Std.Total p.le ∧ WellFounded p.lt ∧ p.minimals = C) ↔
      (IsRational fun φ ψ ↦ C φ ⊆ ψ) ∧ ∀ φ, C φ ⊆ ∅ → φ = ∅ :=
  ⟨fun ⟨_, _, hwf, e⟩ ↦ e ▸ ⟨isRational_minimals hwf, fun _ hφ ↦
      Set.not_nonempty_iff_eq_empty.1 fun ⟨_, hw⟩ ↦
        let ⟨_, hv, _⟩ := Preorder.exists_le_mem_minimals hwf hw; hφ hv⟩,
    fun ⟨h, hc⟩ ↦ ⟨h.preorder, h.total_preorder, h.wellFounded_preorder_lt,
      funext (h.minimals_preorder_of_consistent hc)⟩⟩

end Selection

/-- On finitely many worlds a consistency-preserving relation is rational exactly when it is the
consequence relation of a total preorder on the worlds. -/
theorem isRational_and_iff_exists_atBotOn_eq [Finite W] :
    (IsRational r ∧ ∀ φ, r φ ∅ → φ = ∅) ↔
      ∃ p : Preorder W, Std.Total p.le ∧ (fun φ ψ ↦ ψ ∈ atBotOn[p] φ) = r := by
  refine ⟨fun ⟨h, hc⟩ ↦ ?_, fun ⟨p, _, e⟩ ↦ e ▸ ⟨isRational_atBotOn id,
    fun φ hφ ↦ Set.not_nonempty_iff_eq_empty.1 fun hne ↦
      (atBotOn_neBot_iff.2 hne).ne (empty_mem_iff_bot.1 hφ)⟩⟩
  have hsInter : ∀ φ, r φ (⋂₀ {ψ | r φ ψ}) := fun φ ↦ by
    refine Set.Finite.induction_on_subset (motive := fun t _ ↦ r φ (⋂₀ t)) _ (Set.toFinite _)
      ?_ fun hψ _ _ ht ↦ ?_
    · simpa using h.of_subset (Set.subset_univ φ)
    · rw [Set.sInter_insert]
      exact h.and hψ ht
  have e : r = fun φ ψ ↦ ⋂₀ {ψ | r φ ψ} ⊆ ψ := funext₂ fun φ ψ ↦ propext
    ⟨fun hψ ↦ Set.sInter_subset_of_mem hψ, h.rightWeakening (hsInter φ)⟩
  obtain ⟨p, hp, -, hpC⟩ := (exists_minimals_eq_iff (C := fun φ ↦ ⋂₀ {ψ | r φ ψ})).2
    ⟨e ▸ h, fun φ hφ ↦ hc φ (h.rightWeakening (hsInter φ) hφ)⟩
  refine ⟨p, hp, ?_⟩
  rw [e]
  funext φ ψ
  let := p
  rw [atBotOn_eq_principal_of_wellFoundedLT, mem_principal]
  exact congrArg (· ⊆ ψ) (congrFun hpC φ)

end Nonmonotonic
