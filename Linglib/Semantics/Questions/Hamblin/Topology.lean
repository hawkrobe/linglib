module

public import Linglib.Semantics.Questions.Hamblin.StrongestAnswer
public import Linglib.Core.Order.OfLowerSets.Topology

/-!
# Hamblin sets as bases of a topology

A Hamblin set `H` orders the worlds, and the lower sets of that order are the open sets of a
topology in which every member of `H` is open. [dayal-1996]'s presupposition holds at every world
just in case `H` is a basis of this topology, the strongest true answer at `w` being the smallest
open set containing `w`. Among finitely many worlds this is to say that the members of `H` cover
the worlds and the conjunction of two members is a union of members.

The negated members induce the reverse order. The presupposition holds everywhere of `H` and of
its negated members just in case the unions of members of `H` are the intersections of members.

## References

* [dayal-1996]
-/

@[expose] public section

open scoped PremiseOrdering
open TopologicalSpace

namespace Question

variable {W : Type*} (H : Set (Set W))

/-- Dayal's presupposition holds at every world just in case `H` is a basis of the lower-set
topology of the order it induces. -/
theorem forall_hasStrongestTrueAnswer_iff_isTopologicalBasis :
    (∀ w, HasStrongestTrueAnswer H w) ↔
      @IsTopologicalBasis W (@Topology.lowerSet W (≤[H])) H :=
  (forall_hasStrongestTrueAnswer_iff_setOf_le_mem H).trans
    Preorder.isTopologicalBasis_lowerSet_ofLowerSets_iff.symm

/-- Among finitely many worlds, Dayal's presupposition holds at every world just in case `H` is a
basis of some topology. -/
theorem forall_hasStrongestTrueAnswer_iff_exists_isTopologicalBasis [Finite W] :
    (∀ w, HasStrongestTrueAnswer H w) ↔ ∃ t : TopologicalSpace W, @IsTopologicalBasis W t H :=
  (forall_hasStrongestTrueAnswer_iff_setOf_le_mem H).trans
    Preorder.forall_setOf_ofLowerSets_le_mem_iff_exists_isTopologicalBasis

/-- Dayal's presupposition holds everywhere of a Hamblin set and of its negated members just in
case the unions of members are the intersections of members. -/
theorem forall_hasStrongestTrueAnswer_and_image_compl_iff :
    ((∀ w, HasStrongestTrueAnswer H w) ∧ ∀ w, HasStrongestTrueAnswer (compl '' H) w) ↔
      Set.sUnion '' 𝒫 H = Set.sInter '' 𝒫 H :=
  (and_congr (forall_hasStrongestTrueAnswer_iff_setOf_le_mem H)
    (forall_hasStrongestTrueAnswer_image_compl_iff H)).trans
    Preorder.image_sUnion_powerset_eq_image_sInter_powerset_iff.symm

end Question
