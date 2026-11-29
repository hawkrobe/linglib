module

public import Linglib.Semantics.Presupposition.LocalContext.Defs
public import Linglib.Core.Logic.Function.DependsOn
public import Mathlib.Basic.Rel
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Local contexts as images of a relation

When the gap denotes a set of indices, worlds or pairs of a world and an individual, a restriction
is transparent exactly when the sentence's truth value never depends on what the gap contains
outside it. The **dependence relation** of an environment relates a world `w` to each index on
which the truth value at `w` depends under some continuation.

The local context is computed world by world. For a relation `R` that relates each world to the
members of its own local context, the local context of a context `C` is the image `R.image C`, the
indices related to some world of `C`, and a presupposition `P` is satisfied in `C` iff
`C ⊆ R.core P`, where `R.core P` is the set of worlds all of whose related indices are in `P`. The
core of `P` is thus the weakest context that satisfies it, the presupposition that projects from
the gap. Where each truth value depends on finitely many indices, `R` is the dependence relation.

For the second conjunct of `A and _`, the truth value at a world `w` depends on the gap at `w`
alone, and only when `w ∈ A`. The local context in `C` is `C ∩ A`, the context together with the
first conjunct.

## Main definitions

* `dependence env`: the relation of a world `w` to the indices `i` such that, for some `f ∈ env`,
  whether `w ∈ f d` depends on whether `i ∈ d`.
* `dependenceHom`: `dependence` as a map that preserves unions of environments.
* `IsTruthFunctional f`: whether `w ∈ f d` depends only on whether `w ∈ d`.

## Main results

* `transparent_iff_dependsOn`: a restriction is transparent iff each truth value depends only on
  the gap's denotation within it.
* `isLocalContext_image`: the local context of a context is the image of the context under the
  relation of each world to its local context.
* `satisfied_iff_subset_core`: a presupposition is satisfied in the contexts included in its core
  along that relation, by the Galois connection `SetRel.image_core_gc`.
* `isLocalContext_of_dependsOn`: under finite dependence, the local context is the image of the
  context under the dependence relation.
* `isLocalContext_of_isTruthFunctional`: the local context of truth-functional continuations is
  the set of worlds of the context where the truth value depends on the gap.

## References

* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W : Type*}

/-! ### Transparency is dependence

The gap denotes a set of indices of a type `ι`. Restricting the gap to `x` is idle exactly when no
truth value depends on the indices outside `x`. -/

section Dependence

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {x : Set ι}

/-- A restriction is transparent iff, at each world of the context and under each continuation,
the truth value depends only on the part of the gap's denotation inside the restriction. -/
theorem transparent_iff_dependsOn :
    Transparent C env x ↔ ∀ f ∈ env, ∀ w ∈ C, Set.DependsOn (fun d ↦ w ∈ f d) x :=
  forall₂_congr fun _ _ ↦
    ⟨fun h w hw d ↦ propext (h d w hw), fun h d w hw ↦ Iff.of_eq (h w hw d)⟩

/-- The **dependence relation** of an environment relates a world `w` to an index `i` when, under
some continuation, the truth value at `w` depends on whether `i` is in the gap's denotation. -/
def dependence (env : Set (Set ι → Set W)) : SetRel W ι :=
  {(w, i) | ∃ f ∈ env, ¬ Set.DependsOn (fun d ↦ w ∈ f d) {i}ᶜ}

@[gcongr]
theorem dependence_mono {env' : Set (Set ι → Set W)} (h : env ⊆ env') :
    dependence env ⊆ dependence env' :=
  fun _ ⟨f, hf, hi⟩ ↦ ⟨f, h hf, hi⟩

theorem dependence_sUnion (S : Set (Set (Set ι → Set W))) :
    dependence (⋃₀ S) = ⋃ env ∈ S, dependence env := by
  ext ⟨w, i⟩
  simp only [dependence, Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨f, ⟨e, he, hf⟩, h⟩ ↦ ⟨e, he, f, hf, h⟩, fun ⟨e, he, f, hf, h⟩ ↦ ⟨f, ⟨e, he, hf⟩, h⟩⟩

/-- The dependence relation as a map from environments to relations that preserves unions: the
relation of a union of sets of continuations is the union of their relations. -/
def dependenceHom : sSupHom (Set (Set ι → Set W)) (SetRel W ι) where
  toFun := dependence
  map_sSup' S := by rw [Set.sSup_eq_sUnion, dependence_sUnion, sSup_image]; rfl

@[simp] theorem coe_dependenceHom :
    ⇑(dependenceHom : sSupHom (Set (Set ι → Set W)) (SetRel W ι)) = dependence := rfl

theorem mem_image_dependence {i : ι} : i ∈ (dependence env).image C ↔
    ∃ f ∈ env, ∃ w ∈ C, ¬ Set.DependsOn (fun d ↦ w ∈ f d) {i}ᶜ :=
  ⟨fun ⟨w, hw, f, hf, h⟩ ↦ ⟨f, hf, w, hw, h⟩, fun ⟨f, hf, w, hw, h⟩ ↦ ⟨w, hw, f, hf, h⟩⟩

/-- If each truth value at a world of the context depends on finitely many indices, the local
context is the image of the context under the dependence relation. -/
theorem isLocalContext_of_dependsOn
    (h : ∀ f ∈ env, ∀ w ∈ C, ∃ s : Set ι, s.Finite ∧ Set.DependsOn (fun d ↦ w ∈ f d) s) :
    IsLocalContext C env ((dependence env).image C) := by
  refine ⟨transparent_iff_dependsOn.2 fun f hf w hw ↦ ?_, fun y hy i ⟨w, hw, f, hf, hi⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hd⟩ := h f hf w hw
    exact (Set.isLeast_dependsOn hs hd).1.mono fun i hi ↦ ⟨w, hw, f, hf, hi⟩
  · exact by_contra fun hiy ↦ hi ((transparent_iff_dependsOn.1 hy f hf w hw).mono
      (Set.subset_compl_singleton_iff.2 hiy))

/-- If each truth value at a world of the context depends on finitely many indices, a
presupposition is satisfied in the context iff the context is included in its core along the
dependence relation. -/
theorem satisfied_iff_subset_core_dependence
    (h : ∀ f ∈ env, ∀ w ∈ C, ∃ s : Set ι, s.Finite ∧ Set.DependsOn (fun d ↦ w ∈ f d) s)
    (P : Set ι) : Satisfied C env P ↔ C ⊆ (dependence env).core P :=
  ((isLocalContext_of_dependsOn h).satisfied_iff P).trans (SetRel.image_core_gc _ _)

end Dependence

/-! ### Local contexts as images

Transparency in a context is transparency at each of its worlds, so the local context of a context
is assembled from the local contexts of its worlds. -/

section Image

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {R : SetRel W ι}

/-- The local context of a context is the union of the local contexts of its worlds: where `R`
relates each world of `C` to the members of its own local context, the local context of `C` is the
image of `C` under `R`. -/
theorem isLocalContext_image (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w})) :
    IsLocalContext C env (R.image C) := by
  refine ⟨transparent_iff_forall_singleton.2 fun w hw ↦ (h w hw).1.mono ?_, fun y hy ↦ ?_⟩
  · exact fun v ⟨u, hu, huv⟩ ↦ ⟨w, hw, hu ▸ huv⟩
  · rintro v ⟨w, hw, hwv⟩
    exact (h w hw).2 (transparent_iff_forall_singleton.1 hy w hw) ⟨w, rfl, hwv⟩

/-- A presupposition is satisfied in a context iff the context is included in the core of the
presupposition along the relation of each world to its local context. The core is the
presupposition that projects from the gap. -/
theorem satisfied_iff_subset_core (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w}))
    (P : Set ι) : Satisfied C env P ↔ C ⊆ R.core P :=
  (IsLocalContext.satisfied_iff (isLocalContext_image h) P).trans (SetRel.image_core_gc C P)

end Image

/-! ### Truth-functional environments

Under the connectives the gap denotes a proposition and the truth value at a world depends on the
gap at that world alone, so the dependence relation relates a world to itself or to nothing. -/

/-- A continuation is **truth-functional** when the sentence's truth value at a world depends
only on the gap's truth value at that world, as it does under the connectives. -/
def IsTruthFunctional (f : Set W → Set W) : Prop :=
  ∀ w d d', (w ∈ d ↔ w ∈ d') → (w ∈ f d ↔ w ∈ f d')

/-- The truth value at `w` **depends on the gap** of the continuation `f` when a gap that is true
everywhere and a gap that is false everywhere give the sentence different truth values at `w`. -/
def DependsAt (f : Set W → Set W) (w : W) : Prop := ¬ (w ∈ f Set.univ ↔ w ∈ f ∅)

section TruthFunctional

variable {C x : Set W} {env : Set (Set W → Set W)}

theorem IsTruthFunctional.mem_iff_of_mem {f : Set W → Set W} (hf : IsTruthFunctional f)
    {w : W} {d : Set W} (h : w ∈ d) : w ∈ f d ↔ w ∈ f Set.univ :=
  hf w _ _ (by simp [h])

theorem IsTruthFunctional.mem_iff_of_notMem {f : Set W → Set W} (hf : IsTruthFunctional f)
    {w : W} {d : Set W} (h : w ∉ d) : w ∈ f d ↔ w ∈ f ∅ :=
  hf w _ _ (by simp [h])

/-- A restriction is transparent for truth-functional continuations iff it contains every world of
the context at which the truth value depends on the gap for some continuation. -/
theorem transparent_iff_subset (henv : ∀ f ∈ env, IsTruthFunctional f) :
    Transparent C env x ↔ C ∩ {w | ∃ f ∈ env, DependsAt f w} ⊆ x := by
  refine ⟨fun h w ⟨hw, f, hf, hdep⟩ ↦ by_contra fun hx ↦ hdep ?_, fun h f hf d w hw ↦ ?_⟩
  · exact ((h f hf Set.univ w hw).symm.trans
      ((henv f hf).mem_iff_of_notMem (by simpa using hx)))
  · by_cases hx : w ∈ x
    · exact henv f hf w _ _ (by simp [hx])
    · have hind : w ∈ f Set.univ ↔ w ∈ f ∅ := by
        by_contra hdep; exact hx (h ⟨hw, f, hf, hdep⟩)
      rw [(henv f hf).mem_iff_of_notMem (by simp [hx] : w ∉ x ⊓ d)]
      by_cases hd : w ∈ d
      · rw [(henv f hf).mem_iff_of_mem hd, hind]
      · rw [(henv f hf).mem_iff_of_notMem hd]

/-- The local context of truth-functional continuations exists and is the set of worlds of the
context at which the truth value depends on the gap for some continuation. -/
theorem isLocalContext_of_isTruthFunctional (henv : ∀ f ∈ env, IsTruthFunctional f) :
    IsLocalContext C env (C ∩ {w | ∃ f ∈ env, DependsAt f w}) :=
  ⟨(transparent_iff_subset henv).2 le_rfl, fun _ hy ↦ (transparent_iff_subset henv).1 hy⟩

/-- Where the truth value depends on the gap at every world of the context, the local context is
the context. -/
theorem isLocalContext_self (henv : ∀ f ∈ env, IsTruthFunctional f)
    (h : ∀ w ∈ C, ∃ f ∈ env, DependsAt f w) : IsLocalContext C env C := by
  simpa [Set.inter_eq_left.2 (show C ⊆ {w | ∃ f ∈ env, DependsAt f w} from h)] using
    isLocalContext_of_isTruthFunctional (C := C) henv

theorem satisfied_iff_transparent_of_isTruthFunctional (henv : ∀ f ∈ env, IsTruthFunctional f)
    (P : Set W) :
    Satisfied C env P ↔ Transparent C env P :=
  (isLocalContext_of_isTruthFunctional henv).satisfied_iff_transparent P

end TruthFunctional

end Presupposition
