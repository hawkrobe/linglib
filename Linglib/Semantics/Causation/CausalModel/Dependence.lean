module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Linglib.Semantics.Causation.CausalModel.Development
public import Linglib.Core.Data.Part.Pi

/-!
# Causal sufficiency and causal necessity

This file defines the two relations of causal dependence that Nadathur and Lauer give for the
meanings of periphrastic causatives. Both are stated over the strict development of a background
situation `s`, written `s ⊨ e = y` below.

A fact `c = x` is causally sufficient for `e = y` relative to `s` when `s ⊭ e = y` and
`s + (c = x) ⊨ e = y`. It is causally necessary when `s ⊭ e = y`, some supersituation `s'` of
`s + (c = x)` leaving `e` open has `s' ⊨ e = y`, and every supersituation `s'` of `s` leaving `e`
open with `s' ⊨ e = y` has `s' ⊨ c = x`.

## Main definitions

* `CausalModel.CausallySufficient`: causal sufficiency of one fact for another
* `CausalModel.CausallyNecessary`: causal necessity of one fact for another, over a given
  relation of supersituation

## Main results

* `CausalModel.CausallySufficient.reflTransGen`, `CausalModel.CausallyNecessary.reflTransGen`:
  a cause sufficient or necessary for an effect is its ancestor
* `CausalModel.CausallySufficient.entails`: a background with a sufficient cause added entails
  the effect
* `CausalModel.CausallyNecessary.solve_eq`: when only the roots read the context, an effect
  occurs only with its necessary cause in every context where the background holds
* `CausalModel.CausallyNecessary.solve_intervene_ne`: when only the roots read the context,
  holding the background and a necessary cause at another value, the effect fails

## Implementation notes

Necessity takes the supersituations it quantifies over as a parameter. Nadathur and Lauer
quantify over every supersituation, `(· ≤ ·)`, and Nadathur over the consistent ones,
`CausalModel.IsConsistentSupersituation`. The result on contexts holds for any relation that
contains the consistent supersituations, so for both. Adding a fact is `Function.update`, which
overrides a value the background already settles; the sources add a fact only to a background
that leaves its variable open. In a finite model each relation is decided by iterating the strict
development.

## References

* [nadathur-lauer-2020]
* [nadathur-2023-implicatives]
-/

@[expose] public section

namespace CausalModel

variable {U V : Type*} {α : V → Type*} (M : CausalModel U V α) [M.IsAcyclic] [DecidableEq V]

/-- `M.CausallySufficient s c x e y` says that `c = x` is causally sufficient for `e = y` relative
to the background `s`. The background does not settle the effect, and the background together with
the cause does. -/
def CausallySufficient (s : ∀ v, Part (α v)) (c : V) (x : α c) (e : V) (y : α e) : Prop :=
  ¬ M.CausallyEntails s e y ∧ M.CausallyEntails (Function.update s c (Part.some x)) e y

/-- `M.CausallyNecessary r s c x e y` says that `c = x` is causally necessary for `e = y` relative
to the background `s`, where `r s s'` says that `s'` is a supersituation of `s`. The background
does not settle the effect; some supersituation of the background with the cause added, leaving the
effect open, settles the effect; and every supersituation of the background leaving the effect open
that settles the effect settles the cause. -/
def CausallyNecessary (r : (∀ v, Part (α v)) → (∀ v, Part (α v)) → Prop) (s : ∀ v, Part (α v))
    (c : V) (x : α c) (e : V) (y : α e) : Prop :=
  ¬ M.CausallyEntails s e y ∧
  (∃ s', r (Function.update s c (Part.some x)) s' ∧ s' e = ⊥ ∧ M.CausallyEntails s' e y) ∧
  ∀ s', r s s' → s' e = ⊥ → M.CausallyEntails s' e y → M.CausallyEntails s' c x

variable {M}

/-- A cause sufficient for an effect is an ancestor of it: without a path from the cause, adding
it leaves the effect as the background left it. -/
theorem CausallySufficient.reflTransGen {s : ∀ v, Part (α v)} {c : V} {x : α c} {e : V}
    {y : α e} (h : M.CausallySufficient s c x e y) : Relation.ReflTransGen M.graph.Adj c e :=
  Classical.byContradiction fun hce ↦ h.1 ((causallyEntails_update_of_not_reflTransGen hce _).1 h.2)

/-- A cause necessary for an effect over every supersituation is an ancestor of it, when the
background leaves the cause open and the cause has another value: without a path from the cause, a
supersituation reaching the effect reaches it with the cause at the other value. -/
theorem CausallyNecessary.reflTransGen {s : ∀ v, Part (α v)} {c : V} {x : α c} {e : V}
    {y : α e} (h : M.CausallyNecessary (· ≤ ·) s c x e y) (hc : s c = ⊥) (hx : ∃ x', x' ≠ x) :
    Relation.ReflTransGen M.graph.Adj c e := by
  by_contra hce
  obtain ⟨-, ⟨s', hs', hs'e, hent⟩, hall⟩ := h
  obtain ⟨x', hx'⟩ := hx
  have hec : e ≠ c := fun hec ↦ hce (hec ▸ .refl)
  have hle : s ≤ Function.update s' c (Part.some x') := fun v ↦ by
    by_cases hv : v = c
    · subst hv; rw [hc]; exact bot_le
    · rw [Function.update_of_ne hv]
      exact (Function.update_of_ne hv (Part.some x) s) ▸ hs' v
  rcases causallyEntails_iff.1 (hall _ hle (by rwa [Function.update_of_ne hec])
    ((causallyEntails_update_of_not_reflTransGen hce _).2 hent)) with h | ⟨h, -⟩
  · rw [Function.update_self] at h
    exact hx' (Part.some_injective h)
  · rw [Function.update_self] at h
    exact Part.some_ne_bot h

section Contexts

/-! ### Truth in the contexts of a background

A relation of causal dependence relative to a background constrains the actual world of every
context where the background holds. -/

variable [∀ v, Nonempty (α v)] {s : ∀ v, Part (α v)} {c : V} {x : α c} {e : V} {y : α e}
  {u : U}

/-- A background with a cause sufficient for an effect added entails the effect: the effect
occurs in every context where the background and the cause hold. -/
theorem CausallySufficient.entails (h : M.CausallySufficient s c x e y) :
    M.Entails (Function.update s c (Part.some x)) e y :=
  h.2.entails

/-- When the context reaches the model only at its roots, a cause necessary for an effect, over
supersituations that include the consistent ones, holds in every context where the background and
the effect hold. Settling every open and unsettled root at its value in the context develops to the
context's actual world, so it settles the effect, and necessity makes it settle the cause. -/
theorem CausallyNecessary.solve_eq [M.ContextAtRoots]
    {r : (∀ v, Part (α v)) → (∀ v, Part (α v)) → Prop}
    (hr : ∀ t, M.IsConsistentSupersituation s t → r s t) (h : M.CausallyNecessary r s c x e y)
    (hu : u ∈ M.contexts s) (he : M.solve u e = y) : M.solve u c = x := by
  classical
  obtain ⟨hne, ⟨s', -, hs'e, hent'⟩, hall⟩ := h
  -- settle every open and unsettled root at its value in `u`
  set t : ∀ v, Part (α v) := fun v ↦
    if s v = ⊥ ∧ (∀ w, ¬ M.graph.Adj w v) ∧ ∀ z, ¬ M.CausallyEntails s v z then
      Part.some (M.solve u v) else s v with ht
  have hset : M.IsConsistentSupersituation s t := by
    refine ⟨fun v ↦ ?_, fun v z hz ↦ ?_⟩
    · simp only [ht]; split_ifs with hcond
      · rw [hcond.1]; exact bot_le
      · exact le_rfl
    · simp only [ht]; split_ifs with hcond
      · exact absurd hz (hcond.2.2 z)
      · rcases causallyEntails_iff.1 hz with hz | ⟨hz, -⟩
        · exact hz.le
        · rw [hz]; exact bot_le
  have hut : u ∈ M.contexts t := fun v ↦ by
    simp only [ht]; split_ifs
    · exact le_rfl
    · exact hu v
  have hte : t e = ⊥ := by
    simp only [ht]; split_ifs with hcond
    · exact absurd ((causallyEntails_root_iff hcond.2.1 hcond.1).2
        ((causallyEntails_root_iff hcond.2.1 hs'e).1 hent')) hne
    · by_contra hse
      obtain ⟨z, hz⟩ := Part.ne_bot_iff_exists.1 hse
      have hzy : z = y := (Part.some_le_some.1 (hz ▸ hu e)).trans he
      exact hne (causallyEntails_iff.2 (.inl (by rw [hz, hzy])))
  have hroot : ∀ v, (∀ w, ¬ M.graph.Adj w v) → ∃ z, M.CausallyEntails t v z := by
    intro v hv
    by_cases hcond : s v = ⊥ ∧ (∀ w, ¬ M.graph.Adj w v) ∧ ∀ z, ¬ M.CausallyEntails s v z
    · refine ⟨M.solve u v, causallyEntails_iff.2 (.inl ?_)⟩
      simp only [ht]; split_ifs
      · rfl
    · rcases eq_or_ne (s v) ⊥ with hsv | hsv
      · obtain ⟨z, hz⟩ : ∃ z, M.CausallyEntails s v z := by
          by_contra hz; exact hcond ⟨hsv, hv, not_exists.1 hz⟩
        exact ⟨z, hz.mono hset⟩
      · obtain ⟨z, hz⟩ := Part.ne_bot_iff_exists.1 hsv
        exact ⟨z, (causallyEntails_iff.2 (.inl hz)).mono hset⟩
  exact (hall t (hr t hset) hte (he ▸ causallyEntails_solve hroot hut e)).solve_eq hut

/-- When the context reaches the model only at its roots, an effect does not occur without a
cause necessary for it over every supersituation: holding the background, and the cause at another
value, the effect fails in every context. -/
theorem CausallyNecessary.solve_intervene_ne [M.ContextAtRoots] [∀ v, Decidable (s v).Dom]
    (h : M.CausallyNecessary (· ≤ ·) s c x e y) (hc : s c = ⊥) {x' : α c} (hx' : x' ≠ x) (u : U) :
    (M.intervene (Function.update s c (Part.some x'))).solve u e ≠ y := by
  classical
  intro he
  obtain ⟨hne, ⟨s', hs', hs'e, hent'⟩, hall⟩ := h
  have hec : e ≠ c := fun hec ↦ by
    subst hec
    exact Part.some_ne_bot (le_bot_iff.1 (hs'e ▸ (Function.update_self e (Part.some x) s ▸ hs' e)))
  have hse : s e = ⊥ :=
    le_bot_iff.1 (hs'e ▸ (Function.update_of_ne hec (Part.some x) s ▸ hs' e))
  have hpar : ∃ w, M.graph.Adj w e := by
    by_contra hroot
    exact hne ((causallyEntails_root_iff (not_exists.1 hroot) hse).2
      ((causallyEntails_root_iff (not_exists.1 hroot) hs'e).1 hent'))
  set s₁ : ∀ v, Part (α v) := Function.update s c (Part.some x') with hs₁
  -- settle every root the intervention leaves open at its value in the intervened world
  set t : ∀ v, Part (α v) := fun v ↦
    if s₁ v = ⊥ ∧ ∀ w, ¬ M.graph.Adj w v then Part.some ((M.intervene s₁).solve u v) else s₁ v
    with ht
  have hs₁e : s₁ e = ⊥ := by rw [hs₁, Function.update_of_ne hec]; exact hse
  have hs₁c : s₁ c = Part.some x' := by rw [hs₁, Function.update_self]
  have hss : s ≤ s₁ := fun v ↦ by
    by_cases hv : v = c
    · subst hv; rw [hc]; exact bot_le
    · rw [hs₁, Function.update_of_ne hv]
  have hte : t e = ⊥ := by
    simp only [ht]; split_ifs with hcond
    · exact (hpar.elim fun w hw ↦ hcond.2 w hw).elim
    · exact hs₁e
  have htc : t c = Part.some x' := by
    simp only [ht]; split_ifs with hcond
    · exact absurd (hs₁c.symm.trans hcond.1) Part.some_ne_bot
    · exact hs₁c
  have hle : s ≤ t := fun v ↦ by
    simp only [ht]; split_ifs with hcond
    · exact (hss v).trans (hcond.1.le.trans bot_le)
    · exact hss v
  have hdev := causallyEntails_solve_intervene (M := M) (t := t) (s' := s₁) (u := u)
    (fun v ↦ by
      simp only [ht]; split_ifs
      · exact le_rfl
      · rcases Part.eq_none_or_eq_some (s₁ v) with h0 | ⟨a, ha⟩
        · rw [h0]; exact bot_le
        · rw [ha, solve_intervene_of_eq_some ha])
    (fun v hv ↦ by
      have htv : t v ≠ ⊥ := by
        simp only [ht]; split_ifs with hcond
        · exact Part.some_ne_bot
        · exact fun h0 ↦ hcond ⟨h0, hv⟩
      obtain ⟨a, ha⟩ := Part.ne_bot_iff_exists.1 htv
      exact ⟨a, causallyEntails_iff.2 (.inl ha)⟩)
    (fun v hv ↦ by
      simp only [ht] at hv; split_ifs at hv with hcond
      · exact absurd hv Part.some_ne_bot
      · exact hv) e
  rcases causallyEntails_iff.1 (hall t hle hte (he ▸ hdev)) with h | ⟨h, -⟩
  · exact hx' (Part.some_injective (htc.symm.trans h))
  · exact Part.some_ne_bot (htc.symm.trans h)

end Contexts

section Decidable

variable [Fintype U] [Inhabited U] [∀ v, Inhabited (α v)] [∀ v, DecidableEq (α v)] [Fintype V]
  [DecidableRel M.graph.Adj] [∀ v, Fintype (α v)]

instance (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] (c : V) (x : α c) (e : V) (y : α e) :
    Decidable (M.CausallySufficient s c x e y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Necessity quantifies over supersituations, which are decided through the families of options
(`Part.decidableForallPi`). -/
instance (r : (∀ v, Part (α v)) → (∀ v, Part (α v)) → Prop) (s : ∀ v, Part (α v))
    [∀ v, Decidable (s v).Dom] (c : V) (x : α c) (e : V) (y : α e)
    [∀ g : ∀ v, Option (α v), Decidable (r (Function.update s c (Part.some x)) fun v ↦ ↑(g v))]
    [∀ g : ∀ v, Option (α v), Decidable (r s fun v ↦ ↑(g v))] :
    Decidable (M.CausallyNecessary r s c x e y) :=
  @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

end Decidable

end CausalModel
