module

public import Linglib.Semantics.Causation.CausalModel.Observation
public import Mathlib.Order.Closure

/-!
# Developing an observation through a causal model

An observation `s : ∀ v, Part (α v)` settles some variables and leaves the context unknown. Two
local procedures propagate what it settles through the equations, each deciding a variable from
what has been decided about its parents alone.

* In the strict development of Schulz and of Nadathur, a variable is settled once all its parents
  are, and its equation then gives the same value in every context (`CausalModel.CausallyEntails`).
* In the Kleene development used by Baglini and Bar-Asher Siegal, a variable is forced to a value
  when every completion of what is known about its parents gives that value in every context
  (`CausalModel.ForcedBy`), so a turned handle on an unlocked door forces the door open while
  other inputs are unknown (`CausalModel.Forced`).

Both are fixed points of maps that compute each variable from its parents
(`WellFounded.fixedPoint`). The strict development settles less than the Kleene one
(`CausalModel.Forced.of_causallyEntails`), and the Kleene one is sound: what it forces holds in
every context where the observation holds (`CausalModel.Forced.solve_eq`), and, from the situation
an intervention settles, in every context under that intervention
(`CausalModel.Forced.solve_intervene_eq`).

## Main definitions

* `CausalModel.ForcedBy`: the value of an equation in Kleene's strong three-valued reading
* `CausalModel.Forced`: the Kleene development of an observation
* `CausalModel.CausallyEntails`: the strict development of an observation
* `CausalModel.IsConsistentSupersituation`: an extension of an observation that settles no
  variable against its strict development
* `CausalModel.development`: the Kleene development as a map on situations
* `CausalModel.IsConsistent`: an observation that does not contradict its own development
* `CausalModel.developmentClosure`: the Kleene development as a closure operator on the
  consistent observations

## Main results

* `CausalModel.forced_iff`, `CausalModel.causallyEntails_iff`: the defining equations
* `CausalModel.Forced.of_causallyEntails`: the strict development settles less
* `CausalModel.Forced.solve_eq`, `CausalModel.Forced.solve_intervene_eq`: soundness for the
  observation holding and for an intervention, from the situation it settles
* `CausalModel.Forced.unique`: the Kleene development forces at most one value
* `CausalModel.le_development`, `CausalModel.development_development`: an observation is part of
  its development, and developing twice settles nothing more
* `CausalModel.Forced.entails`: the Kleene development is sound for entailment over contexts
* `CausalModel.isConsistent_of_nonempty_contexts`: an observation that holds in some context is
  consistent
* `CausalModel.development_mono`: the Kleene development is monotone into a consistent
  observation
* `CausalModel.IsConsistent.development`: the development of a consistent observation is
  consistent
* `CausalModel.causallyEntails_congr`: the strict development of a variable reads the
  observation only at its ancestors
* `CausalModel.CausallyEntails.mono`, `CausalModel.isConsistentSupersituation_iff`: the
  consistent supersituations are the extensions along which the strict development is monotone
* `CausalModel.CausallyEntails.parent_eq`: a settled variable settles each parent to the value
  its equation needs
* `CausalModel.causallyEntails_solve_intervene`, `CausalModel.causallyEntails_solve`: when only
  the roots read the context, a situation whose development settles every root develops to the
  world an intervention it includes brings about, and so to the actual world of its contexts
* `CausalModel.forced_iff_iterate_card`, `CausalModel.causallyEntails_iff_iterate_card`: in a
  finite model each development is its round iterated once per variable, so that `decide`
  evaluates it

## Implementation notes

Uncertainty about exogenous variables is uncertainty about the context, so a variable whose
equation reads the context is settled only when the equation gives the same value in every
context. A model whose root variables read the context therefore leaves them unsettled unless the
observation settles them, as the strict development of Schulz leaves undetermined background
variables. Both developments are families of predicates `∀ v, α v → Prop`, which spares choosing
the value a variable is settled to. The Kleene development is also given as a map on situations,
which is extensive and idempotent but monotone only into a consistent observation, one that
settles no variable against the value its own development forces, since an observation may
otherwise contradict what a smaller one forces. It is therefore a `ClosureOperator` on the
subtype of consistent observations and not on all situations.

The strict development is not monotone either, and Nadathur's consistent supersituations are the
extensions along which it is. Her condition is asked of the inner variables, the background
variables of her dynamics having no equation to settle them; here a variable without parents may
have a constant equation, and the condition is asked of every variable.

Soundness has no converse. With `b := ¬ a` and `v := a ∧ b`, `v` is false in every context, but
neither development settles it while `a` is unknown, since each looks only at what is settled
about `v`'s parents.

## References

* [schulz-2011]
* [nadathur-2023-implicatives]
* [baglini-bar-asher-siegal-2025]
* [bar-asher-siegal-2026]
-/

@[expose] public section

namespace CausalModel

variable {U V : Type*} {α : V → Type*} (M : CausalModel U V α)

/-- `M.ForcedBy P v x` says that what `P` settles about the parents of `v` forces `v` to `x`: the
equation of `v` gives `x` in every context and on every assignment agreeing with it. This is the
three-valued value of the equation that every completion agrees on, which for an equation reading
each parent once is its value in Kleene's strong logic. -/
def ForcedBy (P : ∀ v, α v → Prop) (v : V) (x : α v) : Prop :=
  ∀ u y, (∀ w, M.graph.Adj w v → ∀ z, P w z → y w = z) → M.eqn v u y = x

/-- `M.forcedStep s P` is one round of Kleene development from the observation `s`, given what
`P` has settled. A variable is settled to `x` when `s` settles it so, or when `s` leaves it open
and `P` forces it to `x`. -/
def forcedStep (s : ∀ v, Part (α v)) (P : ∀ v, α v → Prop) : ∀ v, α v → Prop := fun v x ↦
  s v = Part.some x ∨ s v = ⊥ ∧ M.ForcedBy P v x

/-- `M.entailsStep s P` is one round of strict development from the observation `s`. It is
`forcedStep`, except that a variable `s` leaves open is settled only once all its parents are. -/
def entailsStep (s : ∀ v, Part (α v)) (P : ∀ v, α v → Prop) : ∀ v, α v → Prop := fun v x ↦
  s v = Part.some x ∨ s v = ⊥ ∧ (∀ w, M.graph.Adj w v → ∃ z, P w z) ∧ M.ForcedBy P v x

variable {M}

/-- Settling more about the parents forces no less. -/
theorem ForcedBy.mono {P Q : ∀ v, α v → Prop} {v : V} {x : α v}
    (hPQ : ∀ w, M.graph.Adj w v → ∀ z, P w z → Q w z) (h : M.ForcedBy P v x) :
    M.ForcedBy Q v x :=
  fun u y hy ↦ h u y fun w hw z hz ↦ hy w hw z (hPQ w hw z hz)

theorem forcedBy_congr {P Q : ∀ v, α v → Prop} {v : V} {x : α v}
    (h : ∀ w, M.graph.Adj w v → P w = Q w) : M.ForcedBy P v x ↔ M.ForcedBy Q v x :=
  ⟨.mono fun w hw _ ↦ (h w hw ▸ ·), .mono fun w hw _ ↦ ((h w hw).symm ▸ ·)⟩

section Parents

variable [DecidableRel M.graph.Adj] [∀ v, Inhabited (α v)]

/-- Being forced reads only the parents: it is enough to complete what is settled about them,
the other variables taking their default values. -/
theorem forcedBy_iff_parents {P : ∀ v, α v → Prop} {v : V} {x : α v} :
    M.ForcedBy P v x ↔ ∀ u (p : ∀ w : {w // M.graph.Adj w v}, α w),
      (∀ (w : {w // M.graph.Adj w v}) z, P w z → p w = z) →
        M.eqn v u (fun w ↦ if h : M.graph.Adj w v then p ⟨w, h⟩ else default) = x := by
  refine ⟨fun h u p hp ↦ h u _ fun w hw z hz ↦ ?_, fun h u y hy ↦ ?_⟩
  · simpa [hw] using hp ⟨w, hw⟩ z hz
  · have heq : M.eqn v u y = M.eqn v u fun w ↦ if h : M.graph.Adj w v then y w else default :=
      M.dependsOn_eqn v u fun w (hw : M.graph.Adj w v) ↦ by simp [hw]
    exact heq.trans (h u (fun w ↦ y w) fun w z hz ↦ hy w w.2 z hz)

/-- In a finite model, being forced is decided over the assignments to the parents alone. -/
instance [Fintype U] [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (P : ∀ v, α v → Prop) [∀ w z, Decidable (P w z)] (v : V) (x : α v) :
    Decidable (M.ForcedBy P v x) :=
  decidable_of_iff _ forcedBy_iff_parents.symm

end Parents

theorem dependsOn_forcedStep (s : ∀ v, Part (α v)) (v : V) :
    DependsOn (M.forcedStep s · v) {w | M.graph.Adj w v} := fun _ _ h ↦
  funext fun _ ↦ propext <| or_congr_right <| and_congr_right fun _ ↦ forcedBy_congr h

theorem dependsOn_entailsStep (s : ∀ v, Part (α v)) (v : V) :
    DependsOn (M.entailsStep s · v) {w | M.graph.Adj w v} := fun _ _ h ↦
  funext fun _ ↦ propext <| or_congr_right <| and_congr_right fun _ ↦
    and_congr (forall₂_congr fun w hw ↦ by rw [h w hw]) (forcedBy_congr h)

theorem entailsStep_le_forcedStep (s : ∀ v, Part (α v)) {P Q : ∀ v, α v → Prop} (h : P ≤ Q) :
    M.entailsStep s P ≤ M.forcedStep s Q := by
  rintro v x (hx | ⟨hs, -, hx⟩)
  · exact .inl hx
  · exact .inr ⟨hs, hx.mono fun w _ z ↦ h w z⟩

variable (M) [hM : M.IsAcyclic]

/-- `M.Forced s v x` says that the Kleene development of the observation `s` forces `v` to `x`. -/
def Forced (s : ∀ v, Part (α v)) (v : V) (x : α v) : Prop :=
  hM.fixedPoint (M.forcedStep s) v x

/-- `M.CausallyEntails s v x` says that the strict development of `s` settles `v` to `x`. -/
def CausallyEntails (s : ∀ v, Part (α v)) (v : V) (x : α v) : Prop :=
  hM.fixedPoint (M.entailsStep s) v x

variable {M} {s : ∀ v, Part (α v)} {v : V} {x : α v}

theorem forced_iff : M.Forced s v x ↔ s v = Part.some x ∨ s v = ⊥ ∧ M.ForcedBy (M.Forced s) v x :=
  Iff.of_eq (congrFun (WellFounded.fixedPoint_apply (dependsOn_forcedStep s) v) x)

theorem causallyEntails_iff : M.CausallyEntails s v x ↔ s v = Part.some x ∨ s v = ⊥ ∧
    (∀ w, M.graph.Adj w v → ∃ z, M.CausallyEntails s w z) ∧
      M.ForcedBy (M.CausallyEntails s) v x :=
  Iff.of_eq (congrFun (WellFounded.fixedPoint_apply (dependsOn_entailsStep s) v) x)

theorem causallyEntails_root_iff {t : ∀ v, Part (α v)} {v : V} {x : α v}
    (hroot : ∀ w, ¬ M.graph.Adj w v) (hv : t v = ⊥) :
    M.CausallyEntails t v x ↔ ∀ u y, M.eqn v u y = x := by
  rw [causallyEntails_iff, hv]
  refine ⟨?_, fun h ↦ .inr ⟨rfl, fun w hw ↦ absurd hw (hroot w), fun u y _ ↦ h u y⟩⟩
  rintro (h | ⟨-, -, h⟩)
  · exact absurd h Part.bot_ne_some
  · exact fun u y ↦ h u y fun w hw ↦ absurd hw (hroot w)

/-- The strict development settles less than the Kleene one. -/
theorem Forced.of_causallyEntails (h : M.CausallyEntails s v x) : M.Forced s v x :=
  WellFounded.fixedPoint_le_fixedPoint (dependsOn_entailsStep s) (dependsOn_forcedStep s)
    (fun _ _ ↦ entailsStep_le_forcedStep s) v x h

theorem CausallyEntails.parent_settled (h : M.CausallyEntails s v x) (hv : s v = ⊥) {w : V}
    (hw : M.graph.Adj w v) : ∃ z, M.CausallyEntails s w z := by
  rcases causallyEntails_iff.1 h with h | ⟨-, hpar, -⟩
  · rw [hv] at h; exact absurd h Part.bot_ne_some
  · exact hpar w hw

/-- Observations that agree on a variable and all its ancestors settle it alike. -/
theorem causallyEntails_congr {t : ∀ v, Part (α v)}
    (h : ∀ w, Relation.ReflTransGen M.graph.Adj w v → s w = t w) :
    M.CausallyEntails s v x ↔ M.CausallyEntails t v x :=
  Iff.of_eq <| congrFun (WellFounded.fixedPoint_congr (dependsOn_entailsStep s)
    (dependsOn_entailsStep t) fun w hw _ ↦ by unfold entailsStep; rw [h w hw]) x

theorem causallyEntails_update_of_not_reflTransGen [DecidableEq V] {c : V}
    (h : ¬ Relation.ReflTransGen M.graph.Adj c v) (y : Part (α c)) :
    M.CausallyEntails (Function.update s c y) v x ↔ M.CausallyEntails s v x :=
  causallyEntails_congr fun w hw ↦ Function.update_of_ne (fun hwc : w = c ↦ h (hwc ▸ hw)) y s

variable (M) in
/-- `M.IsConsistentSupersituation s s'` says that `s'` is a consistent supersituation of `s` in
the sense of Nadathur: it extends `s`, and it settles no variable against the value that the
strict development of `s` settles it to. -/
def IsConsistentSupersituation (s s' : ∀ v, Part (α v)) : Prop :=
  s ≤ s' ∧ ∀ v x, M.CausallyEntails s v x → s' v ≤ Part.some x

/-- The strict development is monotone along consistent supersituations. -/
theorem CausallyEntails.mono {t : ∀ v, Part (α v)} (hst : M.IsConsistentSupersituation s t)
    (h : M.CausallyEntails s v x) : M.CausallyEntails t v x := by
  induction v using hM.induction with
  | _ v ih =>
    rcases causallyEntails_iff.1 h with hs | ⟨-, hpar, hf⟩
    · exact causallyEntails_iff.2 (.inl (Part.eq_some_of_pi_le hst.1 hs))
    · rcases Part.eq_none_or_eq_some (t v) with h0 | ⟨z, hz⟩
      · exact causallyEntails_iff.2 (.inr ⟨h0, fun w hw ↦ (hpar w hw).imp fun _ ↦ ih w hw,
          hf.mono fun w hw _ ↦ ih w hw⟩)
      · obtain rfl := Part.some_le_some.1 (hz ▸ hst.2 v x h)
        exact causallyEntails_iff.2 (.inl hz)

/-- The consistent supersituations of an observation are its extensions whose strict development
settles everything that its own does. -/
theorem isConsistentSupersituation_iff {t : ∀ v, Part (α v)} :
    M.IsConsistentSupersituation s t ↔
      s ≤ t ∧ ∀ v x, M.CausallyEntails s v x → M.CausallyEntails t v x :=
  ⟨fun h ↦ ⟨h.1, fun _ _ hx ↦ hx.mono h⟩, fun h ↦ ⟨h.1, fun v x hx ↦ by
    rcases causallyEntails_iff.1 (h.2 v x hx) with ht | ⟨ht, -⟩
    · exact ht.le
    · rw [ht]; exact bot_le⟩⟩

theorem forced_iff_iterate_card [Fintype V] :
    M.Forced s v x ↔ (M.forcedStep s)^[Fintype.card V] ⊥ v x :=
  Iff.of_eq (congrFun (congrFun (WellFounded.fixedPoint_eq_iterate_card
    (dependsOn_forcedStep s) ⊥) v) x)

theorem causallyEntails_iff_iterate_card [Fintype V] :
    M.CausallyEntails s v x ↔ (M.entailsStep s)^[Fintype.card V] ⊥ v x :=
  Iff.of_eq (congrFun (congrFun (WellFounded.fixedPoint_eq_iterate_card
    (dependsOn_entailsStep s) ⊥) v) x)

variable [∀ v, Nonempty (α v)]

/-- The Kleene development is sound for the observational reading. What it forces from `s` holds
in every context where `s` holds. -/
theorem Forced.solve_eq (h : M.Forced s v x) {u : U} (hu : u ∈ M.contexts s) :
    M.solve u v = x := by
  induction v using hM.induction with
  | _ v ih =>
    rcases forced_iff.1 h with hs | ⟨-, h⟩
    · exact (Part.some_le_some.1 (hs ▸ hu v)).symm
    · rw [solve_apply]
      exact h u _ fun w hw _ hz ↦ ih w hw hz

/-- What the Kleene development forces from an observation, the observation entails. -/
theorem Forced.entails (h : M.Forced s v x) : M.Entails s v x := fun _ hu ↦ h.solve_eq hu

/-- The strict development is sound for the observational reading. -/
theorem CausallyEntails.solve_eq (h : M.CausallyEntails s v x) {u : U}
    (hu : u ∈ M.contexts s) : M.solve u v = x :=
  (Forced.of_causallyEntails h).solve_eq hu

theorem CausallyEntails.entails (h : M.CausallyEntails s v x) : M.Entails s v x :=
  fun _ hu ↦ h.solve_eq hu

section Intervention

variable [∀ v, Decidable (s v).Dom]

/-- The Kleene development is sound for the interventional reading. What it forces from a
situation holds in every context under the intervention that holds the situation. -/
theorem Forced.solve_intervene_eq (h : M.Forced s v x) (u : U) :
    (M.intervene s).solve u v = x := by
  induction v using hM.induction with
  | _ v ih =>
    rcases forced_iff.1 h with hs | ⟨hs, h⟩
    · exact solve_intervene_of_eq_some hs
    · rw [solve_intervene_of_eq_bot hs]
      exact h u _ fun w hw _ hz ↦ ih w hw hz

/-- The strict development is sound for the interventional reading. -/
theorem CausallyEntails.solve_intervene_eq (h : M.CausallyEntails s v x) (u : U) :
    (M.intervene s).solve u v = x :=
  (Forced.of_causallyEntails h).solve_intervene_eq u

end Intervention

/-- When the context reaches the model only at its roots, a situation that settles what an
intervention holds, and whose development settles every root, develops to the world the
intervention brings about in a context whose world it is part of. -/
theorem causallyEntails_solve_intervene [M.ContextAtRoots] {t s' : ∀ v, Part (α v)}
    [∀ v, Decidable (s' v).Dom] {u : U}
    (ht : t ≤ fun v ↦ Part.some ((M.intervene s').solve u v))
    (hroot : ∀ v, (∀ w, ¬ M.graph.Adj w v) → ∃ z, M.CausallyEntails t v z)
    (hs : ∀ v, t v = ⊥ → s' v = ⊥) (v : V) :
    M.CausallyEntails t v ((M.intervene s').solve u v) := by
  induction v using hM.induction with
  | _ v ih =>
    rcases eq_or_ne (t v) ⊥ with htv | htv
    · by_cases hpar : ∃ w, M.graph.Adj w v
      · refine causallyEntails_iff.2 (.inr ⟨htv, fun w hw ↦ ⟨_, ih w hw⟩, fun u' y hy ↦ ?_⟩)
        obtain ⟨w, hw⟩ := hpar
        rw [M.dependsOn_eqn v u' fun w (hw : M.graph.Adj w v) ↦ hy w hw _ (ih w hw),
          ContextAtRoots.eqn_eq_of_adj hw u' u]
        exact (solve_intervene_of_eq_bot (hs v htv)).symm
      · obtain ⟨z, hz⟩ := hroot v (not_exists.1 hpar)
        rw [solve_intervene_of_eq_bot (hs v htv),
          (causallyEntails_root_iff (not_exists.1 hpar) htv).1 hz]
        exact hz
    · obtain ⟨a, ha⟩ := Part.ne_bot_iff_exists.1 htv
      exact Part.some_le_some.1 (ha ▸ ht v) ▸ causallyEntails_iff.2 (.inl ha)

/-- When the context reaches the model only at its roots, an observation whose development settles
every root develops, in a context where it holds, to that context's actual world. -/
theorem causallyEntails_solve [M.ContextAtRoots] {u : U}
    (hs : ∀ v, (∀ w, ¬ M.graph.Adj w v) → ∃ z, M.CausallyEntails s v z)
    (hu : u ∈ M.contexts s) (v : V) : M.CausallyEntails s v (M.solve u v) := by
  classical
  have hb : (M.intervene ⊥).solve u = M.solve u := solve_intervene_eq_iff.2 bot_le
  have h := causallyEntails_solve_intervene (s' := ⊥) (u := u) (by rw [hb]; exact hu) hs
    (fun _ _ ↦ rfl) v
  rwa [hb] at h

theorem Forced.unique [Nonempty U] {y : α v} (hx : M.Forced s v x) (hy : M.Forced s v y) :
    x = y := by
  classical
  induction v using hM.induction with
  | _ v ih =>
    rcases forced_iff.1 hx with hx | ⟨hv, hx⟩
    · rcases forced_iff.1 hy with hy | ⟨hv, -⟩
      · exact Part.some_injective (hx.symm.trans hy)
      · rw [hv] at hx; exact absurd hx Part.bot_ne_some
    · rcases forced_iff.1 hy with hy | ⟨-, hy⟩
      · rw [hv] at hy; exact absurd hy Part.bot_ne_some
      · let z : ∀ w, α w := fun w ↦
          if h : ∃ z', M.Forced s w z' then h.choose else Classical.arbitrary _
        have hz : ∀ w, M.graph.Adj w v → ∀ z', M.Forced s w z' → z w = z' := fun w hw z' hz' ↦ by
          have h : ∃ z', M.Forced s w z' := ⟨z', hz'⟩
          simp only [z, h, ↓reduceDIte]; exact ih w hw h.choose_spec hz'
        exact (hx (Classical.arbitrary U) z hz).symm.trans (hy _ z hz)

theorem CausallyEntails.unique [Nonempty U] {y : α v} (hx : M.CausallyEntails s v x)
    (hy : M.CausallyEntails s v y) : x = y :=
  (Forced.of_causallyEntails hx).unique (.of_causallyEntails hy)

theorem CausallyEntails.eqn_eq [Nonempty U] (h : M.CausallyEntails s v x) (hv : s v = ⊥)
    {y : ∀ w, α w} (hy : ∀ w, M.graph.Adj w v → M.CausallyEntails s w (y w)) (u : U) :
    M.eqn v u y = x := by
  rcases causallyEntails_iff.1 h with h | ⟨-, -, h⟩
  · rw [hv] at h; exact absurd h Part.bot_ne_some
  · exact h u y fun w hw _ hz ↦ (hy w hw).unique hz

/-- A variable the strict development settles, unobserved, settles each parent to the value its
equation needs for the result. -/
theorem CausallyEntails.parent_eq [Nonempty U] (h : M.CausallyEntails s v x) (hv : s v = ⊥)
    {w : V} (hw : M.graph.Adj w v) {z : α w}
    (hz : ∀ u (y : ∀ w, α w), M.eqn v u y = x → y w = z) : M.CausallyEntails s w z := by
  classical
  choose y₀ hy₀ using fun w (hw : M.graph.Adj w v) ↦ h.parent_settled hv hw
  let y : ∀ w, α w := fun w ↦ if h : M.graph.Adj w v then y₀ w h else Classical.arbitrary _
  have hy : ∀ w (hw : M.graph.Adj w v), M.CausallyEntails s w (y w) := fun w hw ↦ by
    simp only [y, hw, ↓reduceDIte]; exact hy₀ w hw
  rw [← hz (Classical.arbitrary U) y (h.eqn_eq hv hy _)]
  exact hy w hw

section Development

/-! ### The Kleene development as a situation -/

variable (M) in
/-- `M.development s` is the Kleene development of the observation `s` as a situation: it settles
a variable to the value `s` forces it to, and leaves open the variables `s` forces to no value. -/
noncomputable def development (s : ∀ v, Part (α v)) : ∀ v, Part (α v) := fun v ↦
  ⟨∃ x, M.Forced s v x, fun h ↦ h.choose⟩

variable [Nonempty U] {t : ∀ v, Part (α v)}

theorem development_eq_some_iff : M.development s v = Part.some x ↔ M.Forced s v x := by
  rw [Part.eq_some_iff]
  exact ⟨fun ⟨h, hx⟩ ↦ hx ▸ h.choose_spec, fun h ↦ ⟨⟨x, h⟩, (Exists.choose_spec ⟨x, h⟩).unique h⟩⟩

omit [∀ v, Nonempty (α v)] [Nonempty U] in
theorem development_eq_bot_iff : M.development s v = ⊥ ↔ ∀ x, ¬ M.Forced s v x :=
  Part.eq_bot_iff_not_dom.trans not_exists

theorem le_development_iff : t ≤ M.development s ↔ ∀ v x, t v = Part.some x → M.Forced s v x :=
  forall_congr' fun v ↦ forall_congr' fun x ↦ by
    rw [Part.eq_some_iff, ← development_eq_some_iff, Part.eq_some_iff]

theorem development_eq_iff :
    M.development s = t ↔ ∀ v x, t v = Part.some x ↔ M.Forced s v x := by
  refine funext_iff.trans (forall_congr' fun v ↦ Part.ext_iff.trans (forall_congr' fun x ↦ ?_))
  rw [← Part.eq_some_iff, ← Part.eq_some_iff, development_eq_some_iff]
  exact iff_comm

/-- An observation is part of its development. -/
theorem le_development (s : ∀ v, Part (α v)) : s ≤ M.development s :=
  le_development_iff.2 fun _ _ h ↦ forced_iff.2 (.inl h)

theorem forced_development : M.Forced (M.development s) v x ↔ M.Forced s v x := by
  induction v using hM.induction with
  | _ v ih =>
    rw [forced_iff, development_eq_some_iff]
    refine ⟨?_, .inl⟩
    rintro (h | ⟨hbot, h⟩)
    · exact h
    · exact forced_iff.2 (.inr ⟨le_bot_iff.1 (hbot ▸ le_development s v),
        h.mono fun w hw _ ↦ (ih w hw).1⟩)

/-- Developing a development settles nothing more. -/
@[simp]
theorem development_development (s : ∀ v, Part (α v)) :
    M.development (M.development s) = M.development s :=
  development_eq_iff.2 fun _ _ ↦ development_eq_some_iff.trans forced_development.symm

variable (M) in
/-- An observation is consistent when it settles no variable against the value that its own
development forces from the variable's parents. -/
def IsConsistent (s : ∀ v, Part (α v)) : Prop :=
  ∀ v y, s v = Part.some y → ∀ x, M.ForcedBy (M.Forced s) v x → x = y

omit [∀ v, Nonempty (α v)] [Nonempty U] in
theorem isConsistent_bot : M.IsConsistent ⊥ := fun _ _ h ↦ absurd h.symm (Part.some_ne_none _)

omit [Nonempty U] in
/-- An observation that holds in some context is consistent. -/
theorem isConsistent_of_nonempty_contexts (h : (M.contexts s).Nonempty) : M.IsConsistent s :=
  let ⟨u, hu⟩ := h
  fun v y hy x hx ↦ by
    rw [← mem_contexts_iff.1 hu v y hy, solve_apply]
    exact (hx u _ fun w _ _ hz ↦ hz.solve_eq hu).symm

/-- The development of a consistent observation is consistent. -/
theorem IsConsistent.development (hs : M.IsConsistent s) : M.IsConsistent (M.development s) :=
  fun v _ hy x hx ↦
    have hx' : M.ForcedBy (M.Forced s) v x := hx.mono fun _ _ _ ↦ forced_development.1
    (forced_iff.1 (development_eq_some_iff.1 hy)).elim (hs v _ · x hx')
      fun h ↦ (forced_iff.2 (.inr ⟨h.1, hx'⟩)).unique (development_eq_some_iff.1 hy)

omit [∀ v, Nonempty (α v)] [Nonempty U] in
/-- The Kleene development is monotone into a consistent observation. -/
theorem Forced.mono (hst : s ≤ t) (ht : M.IsConsistent t) (h : M.Forced s v x) :
    M.Forced t v x := by
  induction v using hM.induction with
  | _ v ih =>
    rcases forced_iff.1 h with hs | ⟨-, hf⟩
    · exact forced_iff.2 (.inl (Part.eq_some_of_pi_le hst hs))
    · have hf' : M.ForcedBy (M.Forced t) v x := hf.mono fun w hw _ ↦ ih w hw
      rcases Part.eq_none_or_eq_some (t v) with h0 | ⟨y, hy⟩
      · exact forced_iff.2 (.inr ⟨h0, hf'⟩)
      · obtain rfl := ht v y hy x hf'
        exact forced_iff.2 (.inl hy)

theorem development_mono (hst : s ≤ t) (ht : M.IsConsistent t) :
    M.development s ≤ M.development t :=
  le_development_iff.2 fun _ _ hx ↦ (development_eq_some_iff.1 hx).mono hst ht

variable (M) in
/-- The Kleene development as a closure operator on the consistent observations, whose closed
elements are the observations that settle everything they force. -/
noncomputable def developmentClosure : ClosureOperator {s : ∀ v, Part (α v) // M.IsConsistent s} :=
  .mk' (fun s ↦ ⟨M.development s, s.2.development⟩) (fun _ t h ↦ development_mono h t.2)
    (fun s ↦ le_development s.1) fun s ↦ (development_development s.1).le

@[simp]
theorem coe_developmentClosure (s : {s : ∀ v, Part (α v) // M.IsConsistent s}) :
    (M.developmentClosure s : ∀ v, Part (α v)) = M.development s :=
  rfl

end Development

section Decidable

/-! ### Deciding the developments

In a finite model each development is its round iterated once per variable, and a round is decided
from the round before it. -/

variable [Fintype U] [∀ v, Inhabited (α v)] [∀ v, DecidableEq (α v)] [∀ v, Fintype (α v)]
  [Fintype V] [DecidableEq V] [DecidableRel M.graph.Adj]
  (s t : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] [∀ v, Decidable (t v).Dom]

omit hM [∀ v, Nonempty (α v)] in
/-- A round of the Kleene development is decided from the round before it. -/
@[instance_reducible]
def decidableIterateForcedStep :
    ∀ (n : ℕ) (v : V) (x : α v), Decidable ((M.forcedStep s)^[n] ⊥ v x)
  | 0, _, _ => isFalse id
  | n + 1, v, x =>
    haveI : ∀ w z, Decidable ((M.forcedStep s)^[n] ⊥ w z) := decidableIterateForcedStep n
    decidable_of_iff (s v = Part.some x ∨ s v = ⊥ ∧ M.ForcedBy ((M.forcedStep s)^[n] ⊥) v x)
      (by rw [Function.iterate_succ_apply']; rfl)

omit hM [∀ v, Nonempty (α v)] in
/-- A round of the strict development is decided from the round before it. -/
@[instance_reducible]
def decidableIterateEntailsStep :
    ∀ (n : ℕ) (v : V) (x : α v), Decidable ((M.entailsStep s)^[n] ⊥ v x)
  | 0, _, _ => isFalse id
  | n + 1, v, x =>
    haveI : ∀ w z, Decidable ((M.entailsStep s)^[n] ⊥ w z) := decidableIterateEntailsStep n
    decidable_of_iff (s v = Part.some x ∨ s v = ⊥ ∧
        (∀ w, M.graph.Adj w v → ∃ z, (M.entailsStep s)^[n] ⊥ w z) ∧
          M.ForcedBy ((M.entailsStep s)^[n] ⊥) v x)
      (by rw [Function.iterate_succ_apply']; rfl)

/-- In a finite model, being forced from a situation with decidable domains is decided by
iterating the Kleene development once per variable. -/
instance (v : V) (x : α v) : Decidable (M.Forced s v x) :=
  haveI := decidableIterateForcedStep (M := M) s (Fintype.card V) v x
  decidable_of_iff _ forced_iff_iterate_card.symm

/-- In a finite model, causal entailment from a situation with decidable domains is decided by
iterating the strict development once per variable. -/
instance (v : V) (x : α v) : Decidable (M.CausallyEntails s v x) :=
  haveI := decidableIterateEntailsStep (M := M) s (Fintype.card V) v x
  decidable_of_iff _ causallyEntails_iff_iterate_card.symm

variable [Inhabited U]

/-- In a finite model, whether a situation is part of a development is decided through what the
development forces. -/
instance : Decidable (t ≤ M.development s) :=
  decidable_of_iff _ le_development_iff.symm

instance : Decidable (M.development s = t) :=
  decidable_of_iff _ development_eq_iff.symm

instance : Decidable (M.IsConsistent s) := by unfold IsConsistent; infer_instance

end Decidable

end CausalModel
