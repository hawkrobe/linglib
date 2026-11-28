module

public import Linglib.Semantics.Space.Path

/-!
# The paths a locative describes

A locative describes paths relative to a ground. Its configuration gives, from the region of the
ground, a distance of each location from the region it names, zero inside it, and its mode says how
the distances run along a path. In the static mode the path stays in the region, and in a
directional mode the distances along it have the shape of the mode.

## Main definitions

* `Locative.Mode.Holds`: the distances along a path have a mode.
* `Locative.paths`: the paths a locative describes relative to the region of a ground.

## Main results

* `Locative.Mode.holds_static_iff`: the static mode and the prolative shape hold of the same
  paths.
* `Locative.paths_static_mono`: where a larger ground is nearer to every location, the paths a
  static locative describes grow with the region of the ground.

## Implementation notes

`Locative.paths` takes the distance function of each configuration as an argument, since the
place functions of the configurations are not defined yet.

## References

* [kracht-2002]
* [zwarts-2005]
-/

@[expose] public section

namespace Locative

open Order

variable {ι P β : Type*} [LinearOrder ι] [BoundedOrder ι] [PartialOrder β] [OrderBot β]

/-- The distances along a path have a mode: they are `⊥` throughout if the mode is static, and
have the shape of the mode otherwise. -/
def Mode.Holds (f : ι → β) : Mode → Prop
  | .static => StaysIn f {⊥}
  | .directional s => HasShape f s

/-- The static mode and the prolative shape hold of the same paths. -/
theorem Mode.holds_static_iff {f : ι → β} : Mode.static.Holds f ↔ HasShape f .prolative :=
  Iff.rfl

/-- The paths a locative describes relative to the region `G` of a ground, given the distance
function of each configuration. -/
def paths (dist : Option Configuration → Set P → P → β) (l : Locative) (G : Set P) :
    Set (ι → P) :=
  {γ | l.mode.Holds (dist l.configuration G ∘ γ)}

theorem paths_static_mono {dist : Option Configuration → Set P → P → β}
    {c : Option Configuration} (hf : Antitone (dist c)) :
    Monotone (paths (ι := ι) dist ⟨c, .static⟩) :=
  fun _ _ h _ hγ i ↦ le_bot_iff.1 ((hf h _).trans (hγ i).le)

end Locative
