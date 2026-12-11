module

public import Linglib.Morphology.DistributedMorphology.Basic
public import Linglib.Syntax.Minimalist.Probe.Agree

/-!
# The last cycle of a complex head

The category-defining heads of a complex head are cyclic: merging one spells out the cyclic
domain below it. A probe merged above a word therefore finds only the heads of its last cycle,
which are the highest cyclic head and the noncyclic heads above it.

## Main definitions

* `DistributedMorphology.ComplexHead.lastCycle`: the heads of the last cycle, outermost first.

## Main results

* `DistributedMorphology.ComplexHead.lastCycle_prefix`: the last cycle is an initial stretch of
  the heads read from the top.
* `DistributedMorphology.ComplexHead.lastCycle_concat_of_cyclic`,
  `DistributedMorphology.ComplexHead.lastCycle_concat_of_not_cyclic`: merging a cyclic head starts
  a new cycle, and a noncyclic head joins the cycle of the word it merges with.

## Implementation notes

* Which heads are cyclic is a parameter; a study whose heads have categories takes the
  categorizers, `Minimalist.Cat.IsCategorizer`.
* The last cycle is defined from the side of the search, as what a probe satisfied by the cyclic
  heads inspects from the top of the word, `Probe.inspected`. A search confined to it is then a
  search of the whole word that the cyclic heads halt.

## References

* [embick-2010]
* [embick-2015]
* [chomsky-2001]
-/

@[expose] public section

namespace DistributedMorphology

namespace ComplexHead

variable {R H : Type*} (s : ComplexHead R H)

variable (cyclic : H → Prop) [DecidablePred cyclic]

/-! ### The last cycle

Merging a cyclic head spells out the cyclic domains below it, so a probe merged above a word
finds only the heads of its last cycle: the highest cyclic head and the noncyclic heads above
it. -/

/-- The heads of the last cycle, outermost first, which are the noncyclic heads above the highest
cyclic head and that head. -/
def lastCycle : List H :=
  (Minimalist.Probe.relativized cyclic).inspected s.heads.reverse

/-- The last cycle is an initial stretch of the heads read from the top. -/
theorem lastCycle_prefix : s.lastCycle cyclic <+: s.heads.reverse :=
  Minimalist.Probe.inspected_prefix _ _

variable {cyclic}

/-- Merging a cyclic head closes the cycles below it and starts a new one. -/
@[simp]
theorem lastCycle_concat_of_cyclic {r : R} {hs : List H} {h : H} (hc : cyclic h) :
    (⟨r, hs ++ [h]⟩ : ComplexHead R H).lastCycle cyclic = [h] := by
  simp [lastCycle, Minimalist.Probe.inspected_cons, hc]

/-- A noncyclic head joins the cycle of the word it merges with. -/
@[simp]
theorem lastCycle_concat_of_not_cyclic {r : R} {hs : List H} {h : H} (hc : ¬ cyclic h) :
    (⟨r, hs ++ [h]⟩ : ComplexHead R H).lastCycle cyclic =
      h :: (⟨r, hs⟩ : ComplexHead R H).lastCycle cyclic := by
  simp [lastCycle, Minimalist.Probe.inspected_cons, hc]

end ComplexHead

end DistributedMorphology
