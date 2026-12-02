module

public import Mathlib.Order.Concept
public import Linglib.Semantics.Causation.CausalModel.Intervention

/-!
# Observations in a causal model

An observation is a situation, a partial assignment of values, and picks out the contexts whose
actual world agrees with it; conditioning a counterfactual on evidence restricts it to them. An
observation entails a fact when the fact holds in every one of its contexts. The contexts of an
observation and the facts that hold throughout a set of contexts are the two polars of the
relation between a context and the facts of its actual world, so entailment is monotone and an
observation that holds in no context entails every fact.

## Main definitions

* `CausalModel.contexts`: the contexts in which an observation holds
* `CausalModel.Entails`: what holds in every context in which an observation holds

## Main results

* `CausalModel.mem_contexts_iff_solve_intervene`: an observation holds in a context exactly when
  holding it there changes nothing
* `CausalModel.contexts_eq_lowerPolar`: the contexts of an observation are the lower polar of its
  facts

## Implementation notes

An observation is a situation in the sense of Schulz and Nadathur, a function to values or the
undetermined value, mathlib's partial values `∀ v, Part (α v)`, and one situation extends another
(a supersituation) in the pointwise order of `Part`, `Part.pi_le_iff`. An intervention is a
situation too, the facts it holds. The contexts of an observation are the subteam of Barbero and
Sandu: conditioning on it filters contexts, where an intervention changes the model.

Entailment is stated over sets of facts `Σ v, α v` and not as a map between situations, since the
situations have no greatest element for the empty set of contexts to be sent to.

## References

* [schulz-2011]
* [nadathur-2023-implicatives]
* [barbero-sandu-2021]
-/

@[expose] public section

namespace CausalModel

variable {U V : Type*} {α : V → Type*} {M : CausalModel U V α}

section Observation

variable [∀ v, Nonempty (α v)] [M.IsAcyclic] {s : ∀ v, Part (α v)} {u : U}

variable (M) in
/-- `M.contexts s` is the set of contexts in which the observation `s` holds, those whose actual
world gives every variable `s` settles the value `s` settles it to. A counterfactual conditioned
on `s` is evaluated over these contexts. -/
def contexts (s : ∀ v, Part (α v)) : Set U := {u | s ≤ fun v ↦ Part.some (M.solve u v)}

@[simp] theorem contexts_bot : M.contexts ⊥ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ ↦ bot_le

theorem contexts_anti : Antitone M.contexts := fun _ _ h _ hu ↦ h.trans hu

theorem mem_contexts_iff : u ∈ M.contexts s ↔ ∀ v x, s v = Part.some x → M.solve u v = x :=
  ⟨fun h v _ hx ↦ (Part.some_le_some.1 (hx ▸ h v)).symm,
    fun h v x hx ↦ Part.mem_some_iff.2 (h v x (Part.eq_some_iff.2 hx)).symm⟩

/-- Holding and observing: an observation holds in a context exactly when holding it there changes
nothing. -/
theorem mem_contexts_iff_solve_intervene [∀ v, Decidable (s v).Dom] :
    u ∈ M.contexts s ↔ (M.intervene s).solve u = M.solve u :=
  solve_intervene_eq_iff.symm

theorem mem_contexts_update [DecidableEq V] (hu : u ∈ M.contexts s) {c : V} {x : α c}
    (hx : M.solve u c = x) : u ∈ M.contexts (Function.update s c (Part.some x)) :=
  update_le_iff.2 ⟨by rw [hx], fun v _ ↦ hu v⟩

/-- Settling a variable the observation leaves open keeps the contexts whose actual world gives it
that value. -/
theorem contexts_update [DecidableEq V] {c : V} (hc : s c = ⊥) (x : α c) :
    M.contexts (Function.update s c (Part.some x)) =
      (fun u ↦ M.solve u c) ⁻¹' {x} ∩ M.contexts s := by
  ext u
  refine ⟨fun h ↦ ?_, fun h ↦ mem_contexts_update h.2 h.1⟩
  obtain ⟨h₁, h₂⟩ := update_le_iff.1 h
  exact ⟨(Part.some_le_some.1 h₁).symm, fun v ↦
    if hv : v = c then by subst hv; exact hc ▸ bot_le else h₂ v hv⟩

/-! ### Entailment over contexts -/

variable (M) in
/-- `M.Holds u p` says that the fact `p`, a variable with a value, holds in the actual world of the
context `u`. -/
def Holds (u : U) (p : Σ v, α v) : Prop := M.solve u p.1 = p.2

omit [∀ v, Nonempty (α v)] [M.IsAcyclic] in
variable (α) in
/-- The facts that a situation settles. -/
def facts (s : ∀ v, Part (α v)) : Set (Σ v, α v) := {p | p.2 ∈ s p.1}

omit [∀ v, Nonempty (α v)] [M.IsAcyclic] in
theorem facts_subset_facts {t : ∀ v, Part (α v)} : facts α s ⊆ facts α t ↔ s ≤ t :=
  ⟨fun h v x hx ↦ @h ⟨v, x⟩ hx, fun h p hp ↦ h p.1 p.2 hp⟩

/-- The contexts of an observation are the lower polar of its facts: the contexts in which each
of them holds. -/
theorem contexts_eq_lowerPolar : M.contexts s = lowerPolar M.Holds (facts α s) :=
  Set.ext fun _ ↦ mem_contexts_iff.trans
    ⟨fun h p hp ↦ h p.1 p.2 (Part.eq_some_iff.2 hp),
      fun h v x hx ↦ @h ⟨v, x⟩ (Part.eq_some_iff.1 hx)⟩

variable (M) in
/-- `M.Entails s v x` says that the observation `s` entails `v = x`: the fact holds in every
context in which `s` holds. The entailed facts are the upper polar of the contexts of `s`. -/
def Entails (s : ∀ v, Part (α v)) (v : V) (x : α v) : Prop :=
  (⟨v, x⟩ : Σ v, α v) ∈ upperPolar M.Holds (M.contexts s)

variable {v : V} {x : α v}

theorem entails_iff : M.Entails s v x ↔ ∀ u ∈ M.contexts s, M.solve u v = x := .rfl

/-- An observation entails what it settles. -/
theorem entails_of_eq_some (h : s v = Part.some x) : M.Entails s v x :=
  fun _ hu ↦ mem_contexts_iff.1 hu v x h

/-- A larger observation entails no less. -/
theorem Entails.mono {t : ∀ v, Part (α v)} (hst : s ≤ t) (h : M.Entails s v x) :
    M.Entails t v x :=
  upperPolar_anti _ (contexts_anti hst) h

/-- Adding what an observation entails leaves its contexts unchanged. -/
theorem contexts_eq_of_entails {t : ∀ v, Part (α v)} (hst : s ≤ t)
    (ht : ∀ v x, t v = Part.some x → M.Entails s v x) : M.contexts t = M.contexts s :=
  (contexts_anti hst).antisymm fun _ hu ↦ mem_contexts_iff.2 fun v x hx ↦ ht v x hx hu

instance [Fintype V] [∀ v, Inhabited (α v)] [∀ v, DecidableEq (α v)] [∀ v, Fintype (α v)]
    [∀ v, Decidable (s v).Dom] : Decidable (u ∈ M.contexts s) :=
  haveI (v : V) (x : α v) : Decidable (M.solve u v = x) := M.decidableEqSolve u v x
  decidable_of_iff _ mem_contexts_iff.symm

instance [Fintype U] [Fintype V] [∀ v, Inhabited (α v)] [∀ v, DecidableEq (α v)]
    [∀ v, Fintype (α v)] [∀ v, Decidable (s v).Dom] : Decidable (M.Entails s v x) :=
  haveI (u : U) : Decidable (M.solve u v = x) := M.decidableEqSolve u v x
  decidable_of_iff _ entails_iff.symm

end Observation

end CausalModel
