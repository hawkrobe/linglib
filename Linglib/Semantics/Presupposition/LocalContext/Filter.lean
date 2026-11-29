module

public import Linglib.Semantics.Presupposition.LocalContext.Defs
public import Mathlib.Order.Filter.Basic

/-!
# The filter of transparent restrictions

Where the gap denotes a set of indices, the restrictions that are transparent in a context form a
filter. The local context exists iff the filter is principal, and is then its generator. The
filter in a context is the supremum of the filters at its worlds.

## Main definitions

* `transparentFilter C env`: the filter of the restrictions `x` with `Transparent C env x`.

## Main results

* `isLocalContext_iff_transparentFilter_eq`: `x` is the local context iff
  `transparentFilter C env = Filter.principal x`.
* `transparentFilter_eq_iSup`: `transparentFilter C env = ⨆ w ∈ C, transparentFilter {w} env`.

## References

* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W : Type*}

section Filter

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {x : Set ι}

/-- The **filter of transparent restrictions** of a gap that denotes a set of indices: the set of
all indices is transparent, and transparent restrictions are closed upwards and under
intersection. -/
def transparentFilter (C : Set W) (env : Set (Set ι → Set W)) : Filter ι where
  sets := {x | Transparent C env x}
  univ_sets := by simp [Transparent]
  sets_of_superset := fun hx hxy ↦ hx.mono hxy
  inter_sets := fun hx hy ↦ hx.inf hy

@[simp] theorem mem_transparentFilter : x ∈ transparentFilter C env ↔ Transparent C env x := .rfl

/-- A set is the local context iff it generates the filter of transparent restrictions, so the
local context exists exactly when that filter is principal. -/
theorem isLocalContext_iff_transparentFilter_eq :
    IsLocalContext C env x ↔ transparentFilter C env = Filter.principal x :=
  ⟨fun h ↦ Filter.ext fun _ ↦ ⟨fun hy ↦ h.2 hy, fun hy ↦ h.1.mono hy⟩,
    fun h ↦ ⟨mem_transparentFilter.1 (h ▸ Filter.mem_principal_self x),
      fun _ hy ↦ Filter.mem_principal.1 (h ▸ mem_transparentFilter.2 hy)⟩⟩

/-- The filter of transparent restrictions in a context is the supremum of the filters at its
worlds: a restriction is transparent in the context iff it is transparent at each world. -/
theorem transparentFilter_eq_iSup :
    transparentFilter C env = ⨆ w ∈ C, transparentFilter {w} env :=
  Filter.ext fun _ ↦ by simpa [Filter.mem_iSup] using transparent_iff_forall_singleton

end Filter

end Presupposition
