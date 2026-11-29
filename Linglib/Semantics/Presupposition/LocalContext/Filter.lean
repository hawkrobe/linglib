module

public import Linglib.Semantics.Presupposition.LocalContext.Defs
public import Mathlib.Order.Filter.Basic

/-!
# The filter of transparent restrictions

Where the gap denotes a set of indices, its transparent restrictions in a context form a filter.
The local context exists exactly when the filter is principal, and is then its generator. The
filter in a context is the supremum of the filters at its worlds.

## Main definitions

* `Presupposition.transparentFilter`: the filter of transparent restrictions.

## Main results

* `Presupposition.isLocalContext_iff_transparentFilter_eq`: the local context exists iff the
  filter of transparent restrictions is principal, and then generates it.
* `Presupposition.transparentFilter_eq_iSup`: the filter in a context is the supremum of the
  filters at its worlds.

## References

* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W : Type*}

section Filter

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {x : Set ι}

/-- The transparent restrictions of a gap that denotes a set of indices form a filter, which is
principal exactly when the local context exists. -/
def transparentFilter (C : Set W) (env : Set (Set ι → Set W)) : Filter ι where
  sets := {x | Transparent C env x}
  univ_sets := by simp [Transparent]
  sets_of_superset := fun hx hxy ↦ hx.mono hxy
  inter_sets := fun hx hy ↦ hx.inf hy

@[simp] theorem mem_transparentFilter : x ∈ transparentFilter C env ↔ Transparent C env x := .rfl

theorem isLocalContext_iff_transparentFilter_eq :
    IsLocalContext C env x ↔ transparentFilter C env = Filter.principal x :=
  ⟨fun h ↦ Filter.ext fun _ ↦ ⟨fun hy ↦ h.2 hy, fun hy ↦ h.1.mono hy⟩,
    fun h ↦ ⟨mem_transparentFilter.1 (h ▸ Filter.mem_principal_self x),
      fun _ hy ↦ Filter.mem_principal.1 (h ▸ mem_transparentFilter.2 hy)⟩⟩

/-- The transparent restrictions in a context are those transparent at each of its worlds. -/
theorem transparentFilter_eq_iSup :
    transparentFilter C env = ⨆ w ∈ C, transparentFilter {w} env :=
  Filter.ext fun _ ↦ by simpa [Filter.mem_iSup] using transparent_iff_forall_singleton

end Filter

end Presupposition
