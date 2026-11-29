module

public import Linglib.Semantics.Presupposition.LocalContext.Dependence

/-!
# Local contexts under modal operators

The gap of a necessity operator with accessibility relation `R` has the continuation `R.core`,
true at the worlds all of whose accessible worlds are in the gap, and that of a possibility
operator has `R.preimage`, true at the worlds with an accessible world in the gap. In both cases
the truth value at a world depends on the gap at the accessible worlds, so the dependence relation
is `R`, the local context of a context `C` is the image `R.image C`, the worlds accessible from
some world of `C`, and a presupposition `P` is satisfied iff `C ⊆ R.core P`.

For *Mary believes that _*, `R` relates a world to the worlds compatible with what Mary believes
there. The local context of the complement is the set of worlds compatible with her beliefs at
some world of the context, and a presupposition of the complement is satisfied iff the context
entails that she believes it.

Examples [heim-1992]: (19)

In the second conjunct *too* presupposes that someone other than Susan is here. The sentence does
not require that of the context: the first conjunct makes it something John believes.

## Main results

* `dependence_core`, `dependence_preimage`: the dependence relation of a necessity or a
  possibility operator is its accessibility relation.
* `isLocalContext_core`, `isLocalContext_preimage`: the local context of the gap is the image of
  the context under the accessibility relation.
* `satisfied_core_iff`: a presupposition of the gap of a necessity operator is satisfied iff the
  context entails that it is necessary.
* `isLocalContext_forall_rel`: with a restriction that may depend on the world of evaluation, the
  local context of the gap of a necessity operator is its accessibility relation restricted to
  the context.
* `satisfied_forall_rel_iff`: that local context satisfies the same presuppositions.

## Implementation notes

A restriction of the complement of a belief report may be taken to depend on the world of
evaluation, which gives the accessibility relation restricted to the context as the local
context. With a restriction that is a set of worlds the local context is the image of the context,
and a presupposition that does not depend on the world of evaluation is entailed by the one
exactly when it is entailed by the other.

## References

* [schlenker-2009]
* [heim-1992]
-/

@[expose] public section

namespace Presupposition

variable {W : Type*}

section Modal

variable {C x : Set W} {R : SetRel W W}

theorem transparent_core_iff : Transparent C {R.core} x ↔ R.image C ⊆ x := by
  simp only [Transparent, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h v ⟨w, hw, hwv⟩ ↦ ?_, fun h d w hw ↦ ?_⟩
  · exact ((h Set.univ w hw).2 (fun _ _ ↦ trivial) hwv).1
  · exact ⟨fun hd v hv ↦ (hd hv).2, fun hd v hv ↦ ⟨h ⟨w, hw, hv⟩, hd hv⟩⟩

theorem transparent_preimage_iff : Transparent C {R.preimage} x ↔ R.image C ⊆ x := by
  simp only [Transparent, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h v ⟨w, hw, hwv⟩ ↦ ?_, fun h d w hw ↦ ?_⟩
  · obtain ⟨_, ⟨hx, rfl⟩, _⟩ := (h {v} w hw).2 ⟨v, rfl, hwv⟩
    exact hx
  · exact ⟨fun ⟨v, hv, hwv⟩ ↦ ⟨v, hv.2, hwv⟩, fun ⟨v, hv, hwv⟩ ↦ ⟨v, ⟨h ⟨w, hw, hwv⟩, hv⟩, hwv⟩⟩

/-- The dependence relation of a necessity operator is its accessibility relation. -/
theorem dependence_core : dependence {R.core} = R := by
  ext ⟨w, v⟩
  simp only [dependence, Set.mem_singleton_iff, exists_eq_left, Set.dependsOn_compl_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hR ↦ h fun X ↦ propext ⟨fun hX u hu ↦ (hX hu).1, fun hX u hu ↦
    ⟨hX hu, fun huv ↦ hR (by obtain rfl : u = v := huv; exact hu)⟩⟩, fun hR h ↦ ?_⟩
  exact (((h Set.univ).symm ▸ fun _ _ ↦ trivial : w ∈ R.core (Set.univ \ {v})) hR).2 rfl

/-- The dependence relation of a possibility operator is its accessibility relation. -/
theorem dependence_preimage : dependence {R.preimage} = R := by
  ext ⟨w, v⟩
  simp only [dependence, Set.mem_singleton_iff, exists_eq_left, Set.dependsOn_compl_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hR ↦ h fun X ↦ propext ⟨fun ⟨u, hu, hwu⟩ ↦ ⟨u, hu.1, hwu⟩,
    fun ⟨u, hu, hwu⟩ ↦ ⟨u, ⟨hu, fun huv ↦ hR (by obtain rfl : u = v := huv; exact hwu)⟩, hwu⟩⟩,
    fun hR h ↦ ?_⟩
  obtain ⟨u, hu, _⟩ := ((h {v}).symm ▸ ⟨v, rfl, hR⟩ : w ∈ R.preimage ({v} \ {v}))
  exact hu.2 hu.1

/-- The local context of the gap of a necessity operator is the image of the context under its
accessibility relation, the worlds accessible from some world of the context. -/
theorem isLocalContext_core : IsLocalContext C {R.core} (R.image C) :=
  ⟨transparent_core_iff.2 subset_rfl, fun _ h ↦ transparent_core_iff.1 h⟩

/-- The local context of the gap of a possibility operator is the image of the context under its
accessibility relation. -/
theorem isLocalContext_preimage : IsLocalContext C {R.preimage} (R.image C) :=
  ⟨transparent_preimage_iff.2 subset_rfl, fun _ h ↦ transparent_preimage_iff.1 h⟩

/-- A presupposition of the gap of a necessity operator is satisfied iff the context entails that
it is necessary. -/
theorem satisfied_core_iff {P : Set W} : Satisfied C {R.core} P ↔ C ⊆ R.core P :=
  satisfied_iff_subset_core (fun _ _ ↦ isLocalContext_core) P

/-- A presupposition of the gap of a possibility operator is satisfied iff the context entails
that it is necessary, as under the necessity operator. -/
theorem satisfied_preimage_iff {P : Set W} : Satisfied C {R.preimage} P ↔ C ⊆ R.core P :=
  satisfied_iff_subset_core (fun _ _ ↦ isLocalContext_preimage) P

/-! ### Restrictions that depend on the world of evaluation

What a subject believes differs from world to world of the context. A restriction of the gap that
may depend on the world of evaluation is a set of pairs of that world and a world accessible from
it, and the gap denotes such a set. -/

theorem transparent_forall_rel_iff {y : SetRel W W} :
    Transparent C {fun d : SetRel W W ↦ {w | ∀ v, (w, v) ∈ R → (w, v) ∈ d}} y ↔
      R ∩ C ×ˢ Set.univ ⊆ y := by
  simp only [Transparent, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h ⟨w, v⟩ ⟨hwv, hw, _⟩ ↦ ?_, fun h d w hw ↦ ?_⟩
  · exact ((h Set.univ w hw).2 (fun _ _ ↦ trivial) v hwv).1
  · exact ⟨fun hd v hv ↦ (hd v hv).2, fun hd v hv ↦ ⟨h ⟨hv, hw, trivial⟩, hd v hv⟩⟩

/-- Where the restriction of the gap of a necessity operator may depend on the world of
evaluation, the local context is the accessibility relation restricted to the context. -/
theorem isLocalContext_forall_rel :
    IsLocalContext C {fun d : SetRel W W ↦ {w | ∀ v, (w, v) ∈ R → (w, v) ∈ d}}
      (R ∩ C ×ˢ Set.univ) :=
  ⟨transparent_forall_rel_iff.2 subset_rfl, fun _ h ↦ transparent_forall_rel_iff.1 h⟩

/-- A presupposition that does not depend on the world of evaluation is satisfied by the
world-dependent local context of a necessity operator iff the context entails that it is
necessary. -/
theorem satisfied_forall_rel_iff {P : Set W} :
    Satisfied C {fun d : SetRel W W ↦ {w | ∀ v, (w, v) ∈ R → (w, v) ∈ d}} (Prod.snd ⁻¹' P) ↔
      C ⊆ R.core P :=
  (IsLocalContext.satisfied_iff isLocalContext_forall_rel _).trans
    ⟨fun h w hw v hv ↦ h (a := (w, v)) ⟨hv, hw, trivial⟩, fun h ⟨_, _⟩ ⟨hv, hw, _⟩ ↦ h hw hv⟩

end Modal

end Presupposition
