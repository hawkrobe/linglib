module

public import Linglib.Core.ModelTheory.ManySorted.LogicalRelation
import Mathlib.Tactic.Choose

/-!
# Simulation between many-sorted structures

One structure simulates another over the same domains when each function of the second is the
value of a term of the first over the argument places, a term operation. Then every term of the
second has a term of the first with its value: the clone of term operations of the second is
included in that of the first. A structure simulates each structure it expands, and a relation
that the functions of a structure respect is respected by the functions of every structure it
simulates, so that a relation which the functions of one structure respect and a function of
another does not shows that the first does not simulate the second.

## Main definitions

* `ManySorted.Language.Structure.Simulates`: every function of one structure is a term operation
  of another.

## Main results

* `ManySorted.Language.Structure.Simulates.exists_term`: every term of a simulated structure has
  a term of the simulating one with its value.
* `ManySorted.Language.Structure.simulates_iff`: a structure simulates another exactly when
  every term operation of the second is one of the first.
* `ManySorted.Language.Structure.Simulates.isLogicalRel`: a logical relation on a structure is
  one on every structure it simulates.
* `ManySorted.Language.LHom.IsExpansionOn.simulates`: a structure simulates each structure it
  expands.
-/

@[expose] public section

universe u v w x

namespace ManySorted.Language.Structure

variable {S : Type u} {L L' L'' : Language.{u, v} S} {α : S → Type w} {D : S → Type x}

/-- `M'` simulates `M` when every function of `M` is the value in `M'` of a term over its
argument places. -/
structure Simulates (M' : L'.Structure D) (M : L.Structure D) : Prop where
  /-- Each function is a term operation. -/
  funMap {σ : Signature S} {t : S} (f : L.Functions σ t) :
    ∃ u : L'.Term σ.Place (.of t), ∀ args, u.realize M' (fun p ↦ p.val args) = M.funMap f args

namespace Simulates

variable {M : L.Structure D} {M' : L'.Structure D}

/-- A structure simulates itself. -/
protected theorem refl (M : L.Structure D) : Simulates M M where
  funMap f := ⟨f.term, Term.realize_function_term M f⟩

/-- Whatever term the simulated language has, the simulating one has a term with its value,
whatever the values of the variables. -/
theorem exists_term (h : Simulates M' M) {σ : Signature S} (t : L.Term α σ) :
    ∃ t' : L'.Term α σ, ∀ ρ : ∀ {s : S}, α s → D s, t'.realize M' ρ = t.realize M ρ := by
  choose c hc using @h.funMap
  exact ⟨t.substFunc c, fun ρ ↦ Term.realize_substFunc hc ρ t⟩

/-- Simulation is transitive. -/
protected theorem trans {M'' : L''.Structure D} (h' : Simulates M'' M') (h : Simulates M' M) :
    Simulates M'' M where
  funMap f := by
    obtain ⟨t, ht⟩ := h.funMap f
    obtain ⟨t', ht'⟩ := h'.exists_term t
    exact ⟨t', fun args ↦ (ht' _).trans (ht args)⟩

/-- The functions of a simulated structure respect every relation that the functions of the
simulating structure respect. -/
theorem isLogicalRel (h : Simulates M' M) {R : ∀ s, D s → D s → Prop}
    (hR : M'.IsLogicalRel M' R) : M.IsLogicalRel M R where
  funMap f a b hab := by
    obtain ⟨u, hu⟩ := h.funMap f
    rw [← hu a, ← hu b]
    exact hR.realize (fun p ↦ Signature.liftRel_iff.1 hab p) u

end Simulates

/-- A structure simulates another exactly when every term operation of the second is a term
operation of the first. -/
theorem simulates_iff {M : L.Structure D} {M' : L'.Structure D} :
    Simulates M' M ↔ ∀ {σ τ : Signature S} (t : L.Term σ.Place τ), ∃ t' : L'.Term σ.Place τ,
      ∀ args : σ.Interpret D,
        t'.realize M' (fun p ↦ p.val args) = t.realize M fun p ↦ p.val args :=
  ⟨fun h _ _ t ↦ (h.exists_term t).imp fun _ ht _ ↦ ht _, fun h ↦ ⟨fun f ↦
    (h f.term).imp fun _ ht args ↦ (ht args).trans (Term.realize_function_term M f args)⟩⟩

end ManySorted.Language.Structure

namespace ManySorted.Language.LHom

variable {S : Type u} {L L' : Language.{u, v} S} {D : S → Type x} {φ : L →ᴸ L'}
  {M : L.Structure D} {M' : L'.Structure D}

/-- A structure simulates each structure it expands. -/
theorem IsExpansionOn.simulates (h : φ.IsExpansionOn M M') : M'.Simulates M where
  funMap f := ⟨(φ.onFunction f).term, fun args ↦
    (Term.realize_function_term M' _ args).trans (h.map_onFunction f args)⟩

end ManySorted.Language.LHom
