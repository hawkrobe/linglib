module

public import Linglib.Core.Relation.ReflTransGen
public import Linglib.Core.Order.BoundedComplete
public import Linglib.Semantics.Causation.CausalModel.Basic

/-!
# Interventions in a causal model

An intervention, a partial assignment of values to variables, replaces the equations of the
variables it settles by constants, which gives the submodel `CausalModel.intervene`, Pearl's
`M_x`. The solution of a submodel is the world the intervention brings about, and read as a
counterfactual, the value a variable would have had, had the intervened variables been held at
their values. Galles and Pearl show that these counterfactuals satisfy composition, effectiveness
and reversibility; all three hold here. A submodel is itself an acyclic model, so each law is
stated once, for an arbitrary model.

## Main definitions

* `CausalModel.intervene`: the submodel of an intervention, written `M[c ← x, d ← y]` for the
  partial assignment `[c ← x, d ← y]`, scoped in `CausalModel`

## Main results

* `CausalModel.intervene_intervene_of_isLUB`: two compatible interventions in turn are the
  intervention of their join
* `CausalModel.solve_intervene_of_eq_some`: effectiveness
* `CausalModel.solve_intervene_eq_iff`: consistency, which in a submodel is composition
* `CausalModel.solve_intervene_of_not_reflTransGen`: an intervention leaves every variable that
  no intervened variable is an ancestor of as it was
* `CausalModel.solve_eq_of_solve_intervene_of_solve_intervene`: reversibility

## Implementation notes

An intervention is a partial assignment, the type of an observation, so that holding a fact and
observing it are two uses of one object, and it carries a decision of where it is defined so that
the solution of a submodel computes. A submodel keeps the graph, since a constant equation reads
nothing.

Galles and Pearl state composition as the claim that holding a variable at the value it takes
under an intervention changes nothing. In the submodel of that intervention this is consistency,
and it needs no statement of its own.

## References

* [galles-pearl-1998]
* [halpern-2000]
* [pearl-2000]
-/

@[expose] public section

namespace CausalModel

open Relation

variable {U V : Type*} {α : V → Type*} {M : CausalModel U V α}

section Intervene

variable (M) in
/-- The submodel `M.intervene s` holds every variable the partial assignment `s` settles at its
value there: their equations become constants, and every other equation is kept (Pearl's submodel
`M_x`). -/
def intervene (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] : CausalModel U V α where
  graph := M.graph
  eqn v u y := if h : (s v).Dom then (s v).get h else M.eqn v u y
  dependsOn_eqn v u _ _ h := by
    split
    · rfl
    · exact M.dependsOn_eqn v u h

instance [hM : M.IsAcyclic] (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] :
    (M.intervene s).IsAcyclic :=
  hM

variable {s : ∀ v, Part (α v)} [∀ v, Decidable (s v).Dom] {v : V}

theorem intervene_eqn_of_dom (h : (s v).Dom) (u : U) (y : ∀ v, α v) :
    (M.intervene s).eqn v u y = (s v).get h := by
  simp [intervene, h]

theorem intervene_eqn_of_eq_some {x : α v} (h : s v = Part.some x) (u : U) (y : ∀ v, α v) :
    (M.intervene s).eqn v u y = x := by
  have hd : (s v).Dom := h ▸ Part.some_dom x
  rw [intervene_eqn_of_dom hd]
  exact Part.get_eq_of_mem (h ▸ Part.mem_some x) hd

theorem intervene_eqn_of_eq_bot (h : s v = ⊥) (u : U) (y : ∀ v, α v) :
    (M.intervene s).eqn v u y = M.eqn v u y := by
  have hd : ¬(s v).Dom := h ▸ Part.not_none_dom
  simp [intervene, hd]

/-- Intervening on no variables leaves the model as it is. -/
@[simp] theorem intervene_bot : M.intervene ⊥ = M := by
  obtain ⟨g, eqn, h⟩ := M
  simp only [intervene, mk.injEq, true_and]
  funext v u y
  simp

/-- Intervening with `s₁` and then with `s₂` is intervening with a partial assignment that
extends `s₂` and is `s₁` wherever `s₂` settles nothing. -/
theorem intervene_intervene {s₁ s₂ r : ∀ v, Part (α v)} [∀ v, Decidable (s₁ v).Dom]
    [∀ v, Decidable (s₂ v).Dom] [∀ v, Decidable (r v).Dom] (h₂ : s₂ ≤ r)
    (h₁ : ∀ v, ¬(s₂ v).Dom → r v = s₁ v) : (M.intervene s₁).intervene s₂ = M.intervene r := by
  have key (v : V) (u : U) (y : ∀ v, α v) :
      ((M.intervene s₁).intervene s₂).eqn v u y = (M.intervene r).eqn v u y := by
    by_cases hd₂ : (s₂ v).Dom
    · rw [intervene_eqn_of_dom hd₂, intervene_eqn_of_dom (Part.Dom.mono (h₂ v) hd₂)]
      exact (Part.get_eq_of_mem (h₂ v _ (Part.get_mem hd₂)) _).symm
    · rw [intervene_eqn_of_eq_bot (Part.eq_bot_iff_not_dom.mpr hd₂)]
      have e := h₁ v hd₂
      by_cases hd₁ : (s₁ v).Dom
      · have hm : (s₁ v).get hd₁ ∈ r v := by rw [e]; exact Part.get_mem hd₁
        rw [intervene_eqn_of_dom hd₁, intervene_eqn_of_dom (Part.dom_iff_mem.mpr ⟨_, hm⟩)]
        exact (Part.get_eq_of_mem hm _).symm
      · rw [intervene_eqn_of_eq_bot (Part.eq_bot_iff_not_dom.mpr hd₁),
          intervene_eqn_of_eq_bot (e.trans (Part.eq_bot_iff_not_dom.mpr hd₁))]
  obtain ⟨g, eqn, hdep⟩ := M
  simp only [intervene, mk.injEq, true_and]
  funext v u y
  exact key v u y

/-- Intervening with one partial assignment and then with a second that agrees with it wherever
both settle a variable is intervening with their join. -/
theorem intervene_intervene_of_isLUB {s₁ s₂ r : ∀ v, Part (α v)} [∀ v, Decidable (s₁ v).Dom]
    [∀ v, Decidable (s₂ v).Dom] [∀ v, Decidable (r v).Dom] (h : IsLUB {s₁, s₂} r) :
    (M.intervene s₁).intervene s₂ = M.intervene r :=
  intervene_intervene (mem_upperBounds_pair.mp h.1).2 fun v hd ↦ by
    have hv := isLUB_pair_pi_iff.mp h v
    rw [Part.eq_bot_iff_not_dom.mpr hd] at hv
    exact le_antisymm (hv.2 (mem_upperBounds_pair.mpr ⟨le_rfl, bot_le⟩))
      (mem_upperBounds_pair.mp hv.1).1

/-- `M[c ← x]` is the submodel holding `c` at `x`, and `M[c ← x, d ← y]` the one holding `c` at
`x` and `d` at `y`: the submodel of the partial assignment `[c ← x, d ← y]`. -/
scoped syntax:max (name := interveneNotation) term noWs "[" (term " ← " term),+ "]" : term

macro_rules (kind := interveneNotation)
  | `($M[$[$cs ← $xs],*]) => `(CausalModel.intervene $M [$[$cs ← $xs],*])

end Intervene

section Intervention

variable [∀ v, Nonempty (α v)] [hM : M.IsAcyclic] {s : ∀ v, Part (α v)}
  [∀ v, Decidable (s v).Dom] {u : U} {v : V}

/-- Effectiveness: an intervention holds in the world it brings about. -/
theorem solve_intervene_of_eq_some {x : α v} (h : s v = Part.some x) :
    (M.intervene s).solve u v = x := by
  rw [solve_apply, intervene_eqn_of_eq_some h]

theorem solve_intervene_of_eq_bot (h : s v = ⊥) :
    (M.intervene s).solve u v = M.eqn v u ((M.intervene s).solve u) := by
  rw [solve_apply, intervene_eqn_of_eq_bot h]

@[simp] theorem solve_intervene_singleton_self [DecidableEq V] (c : V) (a : α c) :
    M[c ← a].solve u c = a :=
  solve_intervene_of_eq_some (Function.update_self ..)

/-- Consistency: an intervention changes nothing exactly when the actual world already gives its
variables their values. In the submodel of another intervention this is composition. -/
theorem solve_intervene_eq_iff :
    (M.intervene s).solve u = M.solve u ↔ s ≤ fun v ↦ Part.some (M.solve u v) := by
  refine ⟨fun h ↦ Part.pi_le_iff.2 fun v hv ↦ ?_,
    fun h ↦ (eq_solve_of_isFixedPt (funext fun v ↦ ?_)).symm⟩
  · have hs : s v = Part.some ((s v).get hv) := (Part.some_get hv).symm
    rw [hs, ← h, solve_intervene_of_eq_some hs]
  · by_cases hv : (s v).Dom
    · have hs : s v = Part.some (M.solve u v) := Part.pi_le_iff.1 h v hv
      rw [step_apply, intervene_eqn_of_eq_some hs]
    · rw [step_apply, intervene_eqn_of_eq_bot (Part.eq_none_iff'.2 hv), ← solve_apply]

theorem solve_intervene_singleton_eq_iff [DecidableEq V] {c : V} {a : α c} :
    M[c ← a].solve u = M.solve u ↔ M.solve u c = a := by
  rw [solve_intervene_eq_iff, update_le_iff]
  exact ⟨fun h ↦ (Part.some_le_some.1 h.1).symm,
    fun h ↦ ⟨Part.some_le_some.2 h.symm, fun _ _ ↦ bot_le⟩⟩

/-- Intervening only on variables that are not ancestors of `v` leaves `v` as it was, so every
ordering of the variables along the graph is a causal ordering in the sense of Galles and
Pearl. -/
theorem solve_intervene_of_not_reflTransGen
    (h : ∀ c, (s c).Dom → ¬ ReflTransGen M.graph.Adj c v) :
    (M.intervene s).solve u v = M.solve u v :=
  WellFounded.fixedPoint_congr (hr := hM) (dependsOn_step (M := M.intervene s) u)
    (dependsOn_step u) fun w hw _ ↦
      intervene_eqn_of_eq_bot (Part.eq_none_iff'.2 fun hd ↦ h w hd hw) _ _

theorem solve_intervene_singleton_of_not_reflTransGen [DecidableEq V] {c : V}
    (h : ¬ ReflTransGen M.graph.Adj c v) (a : α c) : M[c ← a].solve u v = M.solve u v :=
  solve_intervene_of_not_reflTransGen fun w hw hwv ↦ by
    obtain rfl | hne := eq_or_ne w c
    · exact h hwv
    · simp [Function.update_of_ne hne] at hw

/-- Reversibility: if holding `w` at `b` gives `y` the value `a` and holding `y` at `a` gives `w`
the value `b`, then `y` has the value `a` without either intervention. One of the two variables is
not an ancestor of the other, so one intervention leaves the other variable as it was. -/
theorem solve_eq_of_solve_intervene_of_solve_intervene [DecidableEq V] {y w : V} (hyw : y ≠ w)
    {a : α y} {b : α w} (hy : M[w ← b].solve u y = a) (hw : M[y ← a].solve u w = b) :
    M.solve u y = a := by
  by_cases hwy : ReflTransGen M.graph.Adj w y
  · have hyw' : ¬ ReflTransGen M.graph.Adj y w := fun h ↦
      hyw (h.antisymm (fun _ h ↦ _root_.asymm h h) hwy)
    rw [solve_intervene_singleton_of_not_reflTransGen hyw'] at hw
    rwa [solve_intervene_singleton_eq_iff.2 hw] at hy
  · rwa [solve_intervene_singleton_of_not_reflTransGen hwy] at hy

end Intervention

end CausalModel
