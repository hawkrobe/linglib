module

public import Linglib.Semantics.Space.Path

/-!
# The paths a locative describes

A locative describes paths relative to a ground. Its configuration gives a region from the region
of the ground, by a place function, and its mode says how a path passes through that region. In
the static mode the path stays in the region, and in a directional mode it has the shape of the
mode.

## Main definitions

* `Locative.Mode.paths`: the paths of a mode relative to a region.
* `Locative.paths`: the paths a locative describes relative to the region of a ground.

## Main results

* `Locative.Mode.paths_static`: the static mode and the prolative shape have the same paths.
* `Locative.paths_static_mono`: for a monotone place function, the paths a static locative
  describes grow with the region of the ground.

## Implementation notes

The paths of a locative take the place function of each configuration as an argument, since the
place functions of the configurations are not defined yet.

## TODO

* The measure of distance should depend on the region.

## References

* [kracht-2002]
* [zwarts-2005]
-/

@[expose] public section

namespace Locative

open Order

variable {ι P β : Type*} [LinearOrder ι] [BoundedOrder ι] [Preorder β]

/-- The paths of a mode relative to a region: the paths that stay in the region if the mode is
static, and the paths of its shape otherwise. -/
def Mode.paths (R : Set P) (d : P → β) : Mode → Set (ι → P)
  | .static => {γ | ∀ i, γ i ∈ R}
  | .directional s => s.paths R d

/-- The static mode and the prolative shape have the same paths. -/
theorem Mode.paths_static {R : Set P} {d : P → β} :
    Mode.static.paths (ι := ι) R d = Shape.prolative.paths R d :=
  rfl

/-- The paths a locative describes relative to the region `G` of a ground, given the place
function of each configuration. -/
def paths (place : Option Configuration → Set P → Set P) (d : P → β) (l : Locative)
    (G : Set P) : Set (ι → P) :=
  l.mode.paths (place l.configuration G) d

theorem paths_static_mono {place : Option Configuration → Set P → Set P} {d : P → β}
    {c : Option Configuration} (hf : Monotone (place c)) :
    Monotone (paths (ι := ι) place d ⟨c, .static⟩) :=
  fun _ _ h _ hγ i ↦ hf h (hγ i)

end Locative
