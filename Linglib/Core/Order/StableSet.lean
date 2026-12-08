module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WellFoundedSet
import Linglib.Core.Logic.Function.DependsOn
import Linglib.Core.Order.WellFoundedFixedPoint
import Linglib.Core.Order.WellFoundedSet

/-!
# Stable sets of a relation

Let `r` be a relation on a type, read as domination, and `G` a set. A set `S` dominates an element
`p` when `r q p` for some `q ∈ S`. The core of `G` is the set of its elements that `G` does not
dominate. A subset `V` of `G` is a stable set when no member of `V` dominates another and every
element of `G` outside `V` is dominated by a member, that is, when `V` is the set of elements of
`G` that `V` does not dominate.

The core is contained in every stable set, no stable set is properly contained in another, and
when the core is a stable set it is the only one. A stable set need not exist, and there may be
several. When `r` is well-founded on `G` there is exactly one: whether `V` dominates an element is
settled by the elements below it, so membership is determined from the bottom up. When `r` is
also transitive, that stable set is the core.

## Main definitions

* `Relation.Dominates`: a member of a set is related to the given element.
* `Relation.undominated`: the elements of `G` that a set does not dominate.
* `Relation.core`: the elements of `G` that `G` does not dominate.
* `Relation.IsStableSet`: a set is the set of elements of `G` that it does not dominate.

## Main results

* `Relation.isStableSet_iff`: a stable set is a subset of `G` no member of which dominates
  another and whose members dominate every other element of `G`.
* `Relation.IsStableSet.eq_core`: when the core is a stable set it is the only one.
* `Relation.eq_of_undominated_undominated_eq`: on a set where `r ⊔ s` is well-founded, taking the
  elements not `r`-dominated by the elements not `s`-dominated by a set has at most one fixed
  point.
* `Relation.isStableSet_gfp`, `Relation.IsStableSet.eq_gfp`: on a set where the relation is
  well-founded there is exactly one stable set.
* `Relation.isStableSet_core`: on a set where the relation is transitive and well-founded, the core
  is a stable set.

## Implementation notes

The stable set of a well-founded relation is given as the greatest fixed point of the square of
`Relation.undominated`, which is monotone and so has one for every relation. Uniqueness is stated
for the composite of the steps of two relations, as the mutual recursion of two preferences needs
it. Restricted to `G`, each step reads at an element of `G` only the elements of `G` related to
it, so the composite reads only the elements below it in the transitive closure of `r ⊔ s`, and
it has a single fixed point when that relation is well-founded on `G`.
[von-neumann-morgenstern-1944] call a stable set a solution, state it for an arbitrary relation,
and prove existence and uniqueness for a finite set on which the relation has no infinite
descending sequence. The core and the name
of a stable set follow [osborne-rubinstein-1994], who state them for the imputations of a
coalitional game.

## References

* [von-neumann-morgenstern-1944]
* [osborne-rubinstein-1994]
-/

@[expose] public section

namespace Relation

open Function OrderDual
open OrderHom hiding id

variable {X : Type*} (r : X → X → Prop) (G : Set X) {S T V W : Set X} {p : X}

/-! ### Domination -/

/-- `Dominates r S p` holds when some member of `S` is `r`-related to `p`. -/
def Dominates (S : Set X) (p : X) : Prop := ∃ q ∈ S, r q p

variable {r} in
theorem Dominates.mono (hST : S ⊆ T) : Dominates r S p → Dominates r T p :=
  fun ⟨q, hq, h⟩ ↦ ⟨q, hST hq, h⟩

variable {r} in
/-- Whether `S` dominates `p` depends only on the elements related to `p`. -/
theorem dominates_congr (h : ∀ q, r q p → (q ∈ S ↔ q ∈ T)) :
    Dominates r S p ↔ Dominates r T p :=
  exists_congr fun q ↦ ⟨fun ⟨a, b⟩ ↦ ⟨(h q b).1 a, b⟩, fun ⟨a, b⟩ ↦ ⟨(h q b).2 a, b⟩⟩

variable {r} in
theorem dominates_union : Dominates r (S ∪ T) p ↔ Dominates r S p ∨ Dominates r T p := by
  simp only [Dominates, Set.mem_union, or_and_right, exists_or]

instance [DecidableRel r] (S : Finset X) : Decidable (Dominates r ↑S p) :=
  decidable_of_iff (∃ q ∈ S, r q p) Iff.rfl

/-- The elements of `G` that `S` does not dominate. -/
def undominated (S : Set X) : Set X := {p ∈ G | ¬ Dominates r S p}

@[simp] theorem mem_undominated : p ∈ undominated r G S ↔ p ∈ G ∧ ¬ Dominates r S p := Iff.rfl

theorem undominated_subset : undominated r G S ⊆ G := fun _ hp ↦ hp.1

theorem undominated_antitone : Antitone (undominated r G) :=
  fun _ _ hST _ hp ↦ ⟨hp.1, fun hb ↦ hp.2 (hb.mono hST)⟩

/-- `Relation.undominated` as a monotone map into the dual order. -/
def undominatedHom : Set X →o (Set X)ᵒᵈ :=
  ⟨toDual ∘ undominated r G, fun _ _ h ↦ undominated_antitone r G h⟩

@[simp] theorem undominatedHom_apply (S : Set X) :
    undominatedHom r G S = toDual (undominated r G S) := rfl

/-- The square of `Relation.undominated`, the composite of `Relation.undominatedHom` with its
dual. -/
def undominatedSq : Set X →o Set X := (undominatedHom r G).dual.comp (undominatedHom r G)

@[simp] theorem undominatedSq_apply (S : Set X) :
    undominatedSq r G S = undominated r G (undominated r G S) := rfl

/-! ### The core and the stable sets -/

/-- The core of `G`, its elements that `G` does not dominate. -/
def core : Set X := undominated r G G

/-- A stable set of `G` is the set of elements of `G` that it does not dominate. -/
def IsStableSet (V : Set X) : Prop := undominated r G V = V

variable {r G}

theorem IsStableSet.subset (h : IsStableSet r G V) : V ⊆ G := h ▸ undominated_subset r G

/-- A stable set is a subset of `G` no member of which dominates another, and whose members
dominate every other element of `G`. -/
theorem isStableSet_iff : IsStableSet r G V ↔
    V ⊆ G ∧ (∀ p ∈ V, ¬ Dominates r V p) ∧ ∀ p ∈ G, p ∉ V → Dominates r V p := by
  refine ⟨fun h ↦ ⟨h.subset, fun p hp ↦ ?_, fun p hp hpV ↦ ?_⟩, fun ⟨hV, hi, he⟩ ↦ ?_⟩
  · rw [← h] at hp; exact hp.2
  · exact not_not.1 fun hd ↦ hpV (h ▸ ⟨hp, hd⟩)
  · exact Set.ext fun p ↦ ⟨fun hp ↦ not_not.1 fun hpV ↦ hp.2 (he p hp.1 hpV),
      fun hp ↦ ⟨hV hp, hi p hp⟩⟩

/-- The core is contained in every stable set. -/
theorem IsStableSet.core_subset (h : IsStableSet r G V) : core r G ⊆ V :=
  h ▸ undominated_antitone r G h.subset

/-- No stable set is properly contained in another. -/
theorem IsStableSet.eq_of_subset (hV : IsStableSet r G V) (hW : IsStableSet r G W)
    (h : V ⊆ W) : V = W :=
  h.antisymm fun p hp ↦ not_not.1 fun hpV ↦
    (isStableSet_iff.1 hW).2.1 p hp
      (((isStableSet_iff.1 hV).2.2 p (hW.subset hp) hpV).mono h)

/-- When the core is a stable set it is the only one. -/
theorem IsStableSet.eq_core (hc : IsStableSet r G (core r G)) (hV : IsStableSet r G V) :
    V = core r G :=
  (hc.eq_of_subset hV hV.core_subset).symm

/-! ### Well-founded relations -/

private theorem dependsOn_undominated_inter (p : X) :
    Set.DependsOn (fun A ↦ p ∈ undominated r G (A ∩ G)) {q | r q p ∧ q ∈ G ∧ p ∈ G} :=
  Set.dependsOn_iff_forall_mem.2 fun A B h ↦ by
    by_cases hp : p ∈ G
    · refine propext (and_congr_right fun _ ↦ not_congr (dominates_congr fun q hq ↦ ?_))
      exact and_congr_left fun hqG ↦ h q ⟨hq, hqG, hp⟩
    · exact propext (iff_of_false (fun h ↦ hp h.1) fun h ↦ hp h.1)

/-- On a set where `r ⊔ s` is well-founded, taking the elements of `G` not `r`-dominated by the
elements not `s`-dominated by a set has at most one fixed point. -/
theorem eq_of_undominated_undominated_eq {s : X → X → Prop} (h : G.WellFoundedOn (r ⊔ s))
    (hS : undominated r G (undominated s G S) = S) (hT : undominated r G (undominated s G T) = T) :
    S = T := by
  let u (r : X → X → Prop) (A : X → Prop) : X → Prop := (undominated r G (.ofPred A ∩ G)).Mem
  have hF (p : X) : DependsOn ((u r ∘ u s) · p)
      {q | TransGen (fun a b ↦ (r ⊔ s) a b ∧ a ∈ G ∧ b ∈ G) q p} :=
    ((Set.dependsOn_iff_dependsOn_ofPred.1 (dependsOn_undominated_inter (r := r) (G := G) p)).comp
      fun q ↦ Set.dependsOn_iff_dependsOn_ofPred.1
        (dependsOn_undominated_inter (r := s) (G := G) q)).mono fun a ha ↦ by
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at ha
        obtain ⟨q, ⟨hrq, hqG, hpG⟩, hsa, haG, -⟩ := ha
        exact .tail (.single ⟨.inr hsa, haG, hqG⟩) ⟨.inl hrq, hqG, hpG⟩
  have hfix {S : Set X} (hS : undominated r G (undominated s G S) = S) :
      S.Mem = (Set.wellFoundedOn_iff.1 h).transGen.fixedPoint (u r ∘ u s) := by
    refine WellFounded.eq_fixedPoint_of_isFixedPt hF ?_
    have hSG : S ⊆ G := hS ▸ undominated_subset r G
    change (undominated r G (undominated s G (S ∩ G) ∩ G)).Mem = S.Mem
    rw [Set.inter_eq_left.2 hSG, Set.inter_eq_left.2 (undominated_subset s G), hS]
  exact Set.ext fun p ↦ iff_of_eq (congrFun ((hfix hS).trans (hfix hT).symm) p)

variable (r G) in
/-- On a set where the relation is well-founded, the greatest fixed point of the squared map is a
stable set. -/
theorem isStableSet_gfp (h : G.WellFoundedOn r) : IsStableSet r G (undominatedSq r G).gfp :=
  eq_of_undominated_undominated_eq (s := r) (by rwa [sup_idem])
    (congrArg (undominated r G) (undominatedSq r G).map_gfp) (undominatedSq r G).map_gfp

/-- When the relation is transitive and well-founded on `G`, the core of `G` is a stable set. -/
theorem isStableSet_core [IsTrans X r] (h : G.WellFoundedOn r) : IsStableSet r G (core r G) := by
  refine isStableSet_iff.2 ⟨undominated_subset r G,
    fun p hp hd ↦ hp.2 (hd.mono (undominated_subset r G)), fun p hp hpc ↦ ?_⟩
  obtain ⟨q, ⟨hq, hqp⟩, hmin⟩ := h.exists_forall_not (s := {q ∈ G | r q p}) (Set.sep_subset _ _)
    (not_not.1 fun hd ↦ hpc ⟨hp, hd⟩)
  exact ⟨q, ⟨hq, fun ⟨s, hs, hsq⟩ ↦ hmin s ⟨hs, _root_.trans hsq hqp⟩ hsq⟩, hqp⟩

/-- On a set where the relation is well-founded, a stable set is the greatest fixed point of the
squared map, so there is exactly one. -/
theorem IsStableSet.eq_gfp (h : G.WellFoundedOn r) (hV : IsStableSet r G V) :
    V = (undominatedSq r G).gfp :=
  eq_of_undominated_undominated_eq (s := r) (by rwa [sup_idem]) (by rw [hV, hV])
    (undominatedSq r G).map_gfp

end Relation
