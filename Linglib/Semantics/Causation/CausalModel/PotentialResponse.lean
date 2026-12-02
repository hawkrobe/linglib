module

public import Linglib.Semantics.Causation.CausalModel.Intervention

/-!
# Potential responses

A potential response gives the values of the variables under each intervention in each context.
Galles and Pearl show that in a recursive model effectiveness and composition are complete: a
potential response that satisfies them, and in which a variable held against all the others reads
only its parents in a well-founded graph, is the solution of the submodels of exactly one model
on that graph.

## Main definitions

* `CausalModel.IsPotentialResponse`: effectiveness, composition and dependence on the parents
* `CausalModel.ofPotentialResponse`: the model of a potential response
* `CausalModel.potentialResponse`: the potential response of a model
* `CausalModel.potentialResponseEquiv`: potential responses on a well-founded graph are the
  models on it

## References

* [galles-pearl-1998]
* [halpern-2000]
-/

@[expose] public section

namespace CausalModel

variable {U V : Type*} {α : V → Type*} {M : CausalModel U V α}

section PotentialResponse

variable [DecidableEq V]

/-- A potential response on the graph `G` gives the values of the variables when a partial
assignment is held in a context. What is held obtains (effectiveness), holding in addition
values that obtain anyway changes nothing (composition), and the value of a variable when every
other variable is held depends only on its parents in `G`. -/
structure IsPotentialResponse (G : Digraph V) (f : (∀ v, Part (α v)) → U → ∀ v, α v) :
    Prop where
  effective (s : ∀ v, Part (α v)) (u : U) : s ≤ fun v ↦ Part.some (f s u v)
  composition {s t r : ∀ v, Part (α v)} (u : U) : (t ≤ fun v ↦ Part.some (f s u v)) →
    IsLUB {s, t} r → f r u = f s u
  dependsOn (v : V) (u : U) :
    DependsOn (fun y ↦ f (Function.update (fun w ↦ Part.some (y w)) v ⊥) u v) {w | G.Adj w v}

/-- The model of a potential response: the equation of a variable gives its value when every
other variable is held. -/
def ofPotentialResponse (G : Digraph V) (f : (∀ v, Part (α v)) → U → ∀ v, α v)
    (h : IsPotentialResponse G f) : CausalModel U V α where
  graph := G
  eqn v u y := f (Function.update (fun w ↦ Part.some (y w)) v ⊥) u v
  dependsOn_eqn := h.dependsOn

variable [∀ v, Nonempty (α v)]

/-- Completeness of composition and effectiveness: a potential response on a well-founded graph
is the solution of the submodels of its model. -/
theorem solve_intervene_ofPotentialResponse {G : Digraph V}
    {f : (∀ v, Part (α v)) → U → ∀ v, α v} (h : IsPotentialResponse G f)
    (hG : WellFounded G.Adj) (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] (u : U) :
    have : (ofPotentialResponse G f h).IsAcyclic := hG
    ((ofPotentialResponse G f h).intervene s).solve u = f s u := by
  have : (ofPotentialResponse G f h).IsAcyclic := hG
  refine (eq_solve_of_isFixedPt (funext fun v ↦ ?_)).symm
  by_cases hv : (s v).Dom
  · rw [step_apply, intervene_eqn_of_dom hv]
    have e := Part.pi_le_iff.mp (h.effective s u) v hv
    exact Part.get_eq_of_mem (by rw [e]; exact Part.mem_some _) hv
  · rw [step_apply, intervene_eqn_of_eq_bot (Part.eq_bot_iff_not_dom.mpr hv)]
    change f (Function.update (fun w ↦ Part.some (f s u w)) v ⊥) u v = f s u v
    have hs : s ≤ Function.update (fun w ↦ Part.some (f s u w)) v ⊥ :=
      le_update_iff.mpr ⟨(Part.eq_bot_iff_not_dom.mpr hv).le, fun w _ ↦ h.effective s u w⟩
    rw [h.composition u (update_le_iff.mpr ⟨bot_le, fun _ _ ↦ le_rfl⟩)
      (isLUB_pair_iff_forall_le.mpr ⟨hs, le_rfl, fun _ _ h ↦ h⟩)]

open Classical in
/-- The potential response of an acyclic model: the solution of the submodel holding `s`. -/
noncomputable def potentialResponse (M : CausalModel U V α) [hM : M.IsAcyclic]
    (s : ∀ v, Part (α v)) (u : U) : ∀ v, α v :=
  (M.intervene s).solve u

omit [DecidableEq V] in
theorem potentialResponse_eq (M : CausalModel U V α) [M.IsAcyclic] (s : ∀ v, Part (α v))
    [inst : ∀ v, Decidable (s v).Dom] (u : U) :
    M.potentialResponse s u = (M.intervene s).solve u := by
  have : (fun v ↦ Classical.propDecidable (s v).Dom) = inst := Subsingleton.elim _ _
  subst this
  rfl

/-- Holding every variable but `v` gives `v` the value of its equation. -/
theorem potentialResponse_update_bot (M : CausalModel U V α) [hM : M.IsAcyclic] (v : V) (u : U)
    (y : ∀ w, α w) :
    M.potentialResponse (Function.update (fun w ↦ Part.some (y w)) v ⊥) u v = M.eqn v u y := by
  rw [potentialResponse_eq, solve_apply, intervene_eqn_of_eq_bot (Function.update_self ..)]
  exact M.dependsOn_eqn v u fun w hw ↦ solve_intervene_of_eq_some (Function.update_of_ne
    (fun e ↦ by subst e; exact WellFounded.asymmetric (h := hM) _ _ hw hw) ..)

open Classical in
/-- Soundness: the solutions of the submodels of an acyclic model are a potential response on
its graph. -/
theorem isPotentialResponse_potentialResponse (M : CausalModel U V α) [hM : M.IsAcyclic] :
    IsPotentialResponse M.graph M.potentialResponse where
  effective s u := Part.pi_le_iff.mpr fun v hv ↦
    have hs : s v = Part.some ((s v).get hv) := (Part.some_get hv).symm
    hs.trans (congrArg Part.some (solve_intervene_of_eq_some hs).symm)
  composition {s t r} u ht hr := by
    rw [potentialResponse_eq, potentialResponse_eq, ← solve_intervene_eq_iff.mpr ht]
    congr 1
    exact (intervene_intervene_of_isLUB hr).symm
  dependsOn v u x y h := by
    simp only [potentialResponse_update_bot]
    exact M.dependsOn_eqn v u h

theorem ofPotentialResponse_potentialResponse (M : CausalModel U V α) [hM : M.IsAcyclic] :
    ofPotentialResponse M.graph M.potentialResponse (isPotentialResponse_potentialResponse M) =
      M := by
  obtain ⟨g, eqn, hdep⟩ := M
  simp only [ofPotentialResponse, mk.injEq, true_and]
  funext v u y
  exact potentialResponse_update_bot _ v u y

/-- The acyclic causal models on a well-founded graph are the potential responses on it. -/
noncomputable def potentialResponseEquiv (G : Digraph V) (hG : WellFounded G.Adj) :
    {M : CausalModel U V α // M.graph = G} ≃
      {f : (∀ v, Part (α v)) → U → ∀ v, α v // IsPotentialResponse G f} where
  toFun M := ⟨potentialResponse (hM := show WellFounded M.1.graph.Adj from M.2.symm ▸ hG) M.1, by
    obtain ⟨M, rfl⟩ := M
    exact isPotentialResponse_potentialResponse (hM := hG) M⟩
  invFun f := ⟨ofPotentialResponse G f.1 f.2, rfl⟩
  left_inv := by
    rintro ⟨M, rfl⟩
    exact Subtype.ext (ofPotentialResponse_potentialResponse (hM := hG) M)
  right_inv f := Subtype.ext (funext fun s ↦ funext fun u ↦ by
    classical exact solve_intervene_ofPotentialResponse f.2 hG s u)

end PotentialResponse

end CausalModel
