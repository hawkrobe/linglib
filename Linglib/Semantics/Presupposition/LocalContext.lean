module

public import Linglib.Semantics.Presupposition.Context
public import Linglib.Core.Logic.Function.DependsOn
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Transparency and local contexts

A syntactic environment is represented by a set of functions, one for each continuation of the
string, from a denotation of the gap to the set of worlds where the sentence is true. A restriction
of the gap is *transparent* in a context set if conjoining it to any denotation of the gap changes
the truth value at no world of the context. The *local context* is the least transparent
restriction, and a presupposition is *satisfied* when the local context entails it.

Transparency in a context is transparency at each of its worlds, so the local context of a context
is the union of the local contexts of its worlds. For a relation `R` that relates each world `w`
to the members of the local context of `{w}`, the local context of `C` is the image `R.image C`,
and a presupposition `P` is satisfied in `C` iff `C ⊆ R.core P`. The core of the presupposition
is thus the weakest context that satisfies it, what the sentence inherits from the gap. Where each
truth value depends on finitely many indices the relation is the *dependence relation*, of a world
to the indices on which the truth value at the world depends, and under a modal operator it is the
operator's accessibility.

## Main definitions

* `Presupposition.Transparent`: a transparent restriction of the gap.
* `Presupposition.IsLocalContext`: the least transparent restriction.
* `Presupposition.Satisfied`: satisfaction of a presupposition in the local context.
* `Presupposition.dependence`: the relation of a world to the indices its truth value depends on.
* `Presupposition.dependenceHom`: the dependence relation as a map preserving unions of
  environments.
* `Presupposition.transparentFilter`: the filter of transparent restrictions of a gap that denotes
  a set of indices.
* `Presupposition.TransparentAt`: transparency for the resolutions of a trigger.
* `Presupposition.StablyTransparent`: transparency for the truth values all continuations share.

## Main results

* `Presupposition.transparent_iff_forall_transparentAt`, `Presupposition.transparentAt_iff`:
  transparency is definedness by supervaluation at every assertion.
* `Presupposition.transparent_iff_dependsOn`: transparency is dependence.
* `Presupposition.isLocalContext_of_dependsOn`: under finite dependence, the local context is the
  image of the context under the dependence relation.
* `Presupposition.isLocalContext_of_isTruthFunctional`: the local context in the propositional
  case, where every environment is truth-functional.
* `Presupposition.IsLocalContext.satisfied_iff_transparent`: where the local context exists,
  satisfaction is transparency.
* `Presupposition.transparent_iff_forall_stablyTransparent_singleton`: transparency is stable
  transparency for each continuation alone; stable transparency is weaker.
* `Presupposition.transparent_image_compl_iff`: transparency, unlike stable transparency, is
  invariant under negating the gap.
* `Presupposition.isLocalContext_image`: the local context of a context is the image of the
  context under the relation of each world to its local context.
* `Presupposition.satisfied_iff_subset_core`: a presupposition is satisfied in the contexts
  included in its core along that relation, by the Galois connection `SetRel.image_core_gc`.
* `Presupposition.isLocalContext_iff_transparentFilter_eq`: the local context exists iff the
  filter of transparent restrictions is principal, and then generates it.
* `Presupposition.transparentFilter_eq_iSup`: the filter in a context is the supremum of the
  filters at its worlds.
* `Presupposition.dependence_core`, `Presupposition.dependence_preimage`: the dependence relation
  of a necessity or a possibility operator is its accessibility relation.
* `Presupposition.isLocalContext_forall_rel`, `Presupposition.satisfied_forall_rel_iff`: with a
  restriction that depends on the world of evaluation, the local context of the gap of a necessity
  operator is its accessibility relation restricted to the context, which satisfies the same
  presuppositions.
* `Presupposition.isLocalContext_core`, `Presupposition.isLocalContext_preimage`: the local
  context of the gap of a necessity or a possibility operator is the image of the context under
  the operator's accessibility relation.

## Implementation notes

The paper states transparency for strings, quantifying over the expressions that may fill the
gap; here the gap's denotation ranges over the whole type, which is the paper's Expressivity
assumption and the reading that its existence proofs require. The local context is restricted to
the context set, so a world outside it constrains nothing.

Under a modal operator the gap is restricted by a set of worlds. The paper lets the restriction of
the complement of a belief report depend on the world of evaluation, which gives the accessibility
relation restricted to the context; a presupposition that does not depend on that world is
entailed by the one exactly when it is entailed by the other.

## References

* [schlenker-2009]
* [kalomoiros-2023]
-/

@[expose] public section

namespace Presupposition

variable {W α : Type*} [SemilatticeInf α]

/-- A restriction `x` of the gap is transparent in the context `C` if, for every continuation in
`env` and every denotation `d` of the gap, replacing `d` by `x ⊓ d` changes the truth value at no
world of `C`. -/
def Transparent (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  ∀ f ∈ env, ∀ d : α, ∀ w ∈ C, w ∈ f (x ⊓ d) ↔ w ∈ f d

/-- The local context of the gap in `C` is its least transparent restriction. -/
def IsLocalContext (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  IsLeast {x | Transparent C env x} x

theorem Transparent.anti {C : Set W} {env env' : Set (α → Set W)} {x : α} (h : env' ⊆ env)
    (hx : Transparent C env x) : Transparent C env' x :=
  fun f hf ↦ hx f (h hf)

theorem transparent_iff_forall_singleton {C : Set W} {env : Set (α → Set W)} {x : α} :
    Transparent C env x ↔ ∀ w ∈ C, Transparent {w} env x :=
  ⟨fun h w hw f hf d _ hv ↦ hv ▸ h f hf d w hw, fun h f hf d w hw ↦ h w hw f hf d w rfl⟩

theorem IsLocalContext.unique {C : Set W} {env : Set (α → Set W)} {x y : α}
    (hx : IsLocalContext C env x) (hy : IsLocalContext C env y) : x = y :=
  IsLeast.unique hx hy

/-- A presupposition `P` on the gap of `env` is satisfied in `C` when the local context exists
and entails it. -/
def Satisfied (C : Set W) (env : Set (α → Set W)) (P : α) : Prop :=
  ∃ x, IsLocalContext C env x ∧ x ≤ P

theorem satisfied_iff {C : Set W} {env : Set (α → Set W)} {x : α} (h : IsLocalContext C env x)
    (P : α) : Satisfied C env P ↔ x ≤ P :=
  ⟨fun ⟨_, hy, hP⟩ ↦ h.unique hy ▸ hP, fun hP ↦ ⟨x, h, hP⟩⟩

section Lattice

variable {C : Set W} {env : Set (α → Set W)} {x y : α}

theorem transparent_iff_factorsThrough : Transparent C env x ↔
    ∀ f ∈ env, ∀ w ∈ C, Function.FactorsThrough (fun d ↦ w ∈ f d) (x ⊓ ·) := by
  refine ⟨fun h f hf w hw d d' hd ↦ ?_, fun h f hf d w hw ↦ Iff.of_eq (h f hf w hw ?_)⟩
  · change x ⊓ d = x ⊓ d' at hd
    exact propext ((h f hf d w hw).symm.trans (by rw [hd]; exact h f hf d' w hw))
  · exact (inf_assoc x x d).symm.trans (congrArg (· ⊓ d) (inf_idem x))

theorem Transparent.mono (hx : Transparent C env x) (hxy : x ≤ y) : Transparent C env y :=
  fun f hf d w hw ↦ by
    rw [← hx f hf (y ⊓ d) w hw, ← inf_assoc, inf_eq_left.2 hxy]
    exact hx f hf d w hw

/-- Transparent restrictions are closed under conjunction (C.13). -/
theorem Transparent.inf (hx : Transparent C env x) (hy : Transparent C env y) :
    Transparent C env (x ⊓ y) := fun f hf d w hw ↦ by
  rw [inf_assoc, hx f hf (y ⊓ d) w hw]
  exact hy f hf d w hw

/-- Where the local context exists, a presupposition is satisfied iff it is transparent. -/
theorem IsLocalContext.satisfied_iff_transparent (h : IsLocalContext C env x) (P : α) :
    Satisfied C env P ↔ Transparent C env P := by
  rw [satisfied_iff h]
  exact ⟨h.1.mono, fun hP ↦ h.2 hP⟩

theorem Satisfied.transparent (h : Satisfied C env x) : Transparent C env x :=
  let ⟨_, hy, hyx⟩ := h
  hy.1.mono hyx

end Lattice

/-! ### Transparency at an assertion -/

/-- A restriction `x` is transparent in `C` at the assertion `a` if it is transparent for the
denotations of the gap that agree with `a` on `x`. These are the resolutions of a trigger that
presupposes `x` and asserts `a`, so transparency at `a` is definedness by supervaluation, that is,
every resolution gives the sentence the same truth value at each world of `C` (`transparentAt_iff`).
-/
def TransparentAt (C : Set W) (env : Set (α → Set W)) (x a : α) : Prop :=
  ∀ f ∈ env, ∀ d, x ⊓ d = x ⊓ a → ∀ w ∈ C, w ∈ f (x ⊓ d) ↔ w ∈ f d

section At

variable {C : Set W} {env : Set (α → Set W)} {x a : α}

theorem Transparent.transparentAt (h : Transparent C env x) (a : α) : TransparentAt C env x a :=
  fun f hf d _ ↦ h f hf d

theorem transparent_iff_forall_transparentAt : Transparent C env x ↔ ∀ a, TransparentAt C env x a :=
  ⟨Transparent.transparentAt, fun h f hf d ↦ h d f hf d rfl⟩

theorem transparentAt_iff : TransparentAt C env x a ↔
    ∀ f ∈ env, ∀ d d', x ⊓ d = x ⊓ a → x ⊓ d' = x ⊓ a → ∀ w ∈ C, (w ∈ f d ↔ w ∈ f d') := by
  refine ⟨fun h f hf d d' hd hd' w hw ↦ ?_, fun h f hf d hd w hw ↦ h f hf _ _ ?_ hd w hw⟩
  · rw [← h f hf d hd w hw, ← h f hf d' hd' w hw, hd, hd']
  · rw [← inf_assoc, inf_idem, hd]

end At

/-! ### Transparency is dependence -/

section Dependence

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {x : Set ι}

/-- For a gap denoting a set of indices, a restriction is transparent iff, at each world of the
context and under each continuation, the truth value depends only on the gap's denotation within
the restriction. -/
theorem transparent_iff_dependsOn :
    Transparent C env x ↔ ∀ f ∈ env, ∀ w ∈ C, Set.DependsOn (fun d ↦ w ∈ f d) x :=
  forall₂_congr fun _ _ ↦
    ⟨fun h w hw d ↦ propext (h d w hw), fun h d w hw ↦ Iff.of_eq (h w hw d)⟩

/-- The dependence relation of an environment relates a world to the indices on which the truth
value at the world depends under some continuation. -/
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

/-- The dependence relation as a map that preserves unions of environments. -/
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

end Dependence

/-! ### The filter of transparent restrictions -/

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

/-! ### Negating the gap -/

section Compl

variable {β : Type*} [BooleanAlgebra β]

private theorem forall_inf_compl_iff {P : β → Prop} {x : β} :
    (∀ d, P (x ⊓ d)ᶜ ↔ P dᶜ) ↔ ∀ d, P (x ⊓ d) ↔ P d := by
  have hY : (∀ d, P (x ⊓ d)ᶜ ↔ P dᶜ) ↔ ∀ y, P (xᶜ ⊔ y) ↔ P y :=
    ⟨fun h y ↦ by simpa [compl_inf] using h yᶜ, fun h d ↦ by simpa [compl_inf] using h dᶜ⟩
  rw [hY]
  refine ⟨fun h d ↦ ?_, fun h y ↦ ?_⟩
  · rw [← h (x ⊓ d), sup_inf_left, compl_sup_eq_top, top_inf_eq, h d]
  · rw [← h (xᶜ ⊔ y), inf_sup_left, inf_compl_eq_bot, bot_sup_eq, h y]

/-- Transparency is invariant under negating the gap. -/
theorem transparent_image_compl_iff {C : Set W} {env : Set (β → Set W)} {x : β} :
    Transparent C ((fun f d ↦ f dᶜ) '' env) x ↔ Transparent C env x := by
  simp only [Transparent, Set.forall_mem_image]
  refine forall₂_congr fun f _ ↦ ⟨fun h d w hw ↦ ?_, fun h d w hw ↦ ?_⟩
  · exact (forall_inf_compl_iff (P := (w ∈ f ·))).1 (fun d ↦ h d w hw) d
  · exact (forall_inf_compl_iff (P := (w ∈ f ·))).2 (fun d ↦ h d w hw) d

end Compl

/-! ### Stable transparency -/

/-- A restriction `x` is stably transparent in `C` if, at each world of `C`, whenever every
continuation in `env` makes the sentence true (false) with `x ⊓ d`, every continuation makes it
true (false) with `d`. This is the condition of Kalomoiros's Limited Symmetry at each parsing point
after a trigger. -/
def StablyTransparent (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  ∀ d, ∀ w ∈ C, ((∀ f ∈ env, w ∈ f (x ⊓ d)) → ∀ f ∈ env, w ∈ f d) ∧
    ((∀ f ∈ env, w ∉ f (x ⊓ d)) → ∀ f ∈ env, w ∉ f d)

section Stable

variable {C : Set W} {env : Set (α → Set W)} {x : α}

theorem Transparent.stablyTransparent (h : Transparent C env x) : StablyTransparent C env x :=
  fun d w hw ↦ ⟨fun ht f hf ↦ (h f hf d w hw).1 (ht f hf),
    fun hn f hf hd ↦ hn f hf ((h f hf d w hw).2 hd)⟩

theorem stablyTransparent_singleton_iff {f : α → Set W} :
    StablyTransparent C {f} x ↔ Transparent C {f} x := by
  refine ⟨fun h g hg d w hw ↦ ?_, Transparent.stablyTransparent⟩
  obtain rfl := Set.mem_singleton_iff.1 hg
  have h' := h d w hw
  simp only [Set.mem_singleton_iff, forall_eq] at h'
  exact ⟨h'.1, fun hd ↦ by_contra fun hn ↦ h'.2 hn hd⟩

theorem transparent_iff_forall_stablyTransparent_singleton :
    Transparent C env x ↔ ∀ f ∈ env, StablyTransparent C {f} x := by
  simp only [stablyTransparent_singleton_iff, Transparent, Set.mem_singleton_iff, forall_eq]

end Stable

/-! ### Truth-functional environments -/

/-- A continuation is truth-functional when the sentence's truth value at a world depends only on
the gap's truth value there. -/
def IsTruthFunctional (f : Set W → Set W) : Prop :=
  ∀ w d d', (w ∈ d ↔ w ∈ d') → (w ∈ f d ↔ w ∈ f d')

/-- The sentence's truth value at `w` depends on the gap of a continuation. -/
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

theorem satisfied_iff_transparent (henv : ∀ f ∈ env, IsTruthFunctional f) (P : Set W) :
    Satisfied C env P ↔ Transparent C env P :=
  (isLocalContext_of_isTruthFunctional henv).satisfied_iff_transparent P

/-- For truth-functional continuations, `x` is stably transparent iff at each world of the
context outside `x`, if every continuation makes the sentence true (false) with a false gap, every
continuation makes it true (false) with a true gap. -/
theorem stablyTransparent_iff (henv : ∀ f ∈ env, IsTruthFunctional f) :
    StablyTransparent C env x ↔ ∀ w ∈ C, w ∉ x →
      ((∀ f ∈ env, w ∈ f ∅) → ∀ f ∈ env, w ∈ f Set.univ) ∧
        ((∀ f ∈ env, w ∉ f ∅) → ∀ f ∈ env, w ∉ f Set.univ) := by
  refine ⟨fun h w hw hx ↦ ?_, fun h d w hw ↦ ?_⟩
  · have e {f} (hf : f ∈ env) : w ∈ f (x ⊓ Set.univ) ↔ w ∈ f ∅ :=
      (henv f hf).mem_iff_of_notMem (by simpa using hx)
    exact ⟨fun h₀ f hf ↦ (h Set.univ w hw).1 (fun g hg ↦ (e hg).2 (h₀ g hg)) f hf,
      fun h₀ f hf ↦ (h Set.univ w hw).2 (fun g hg hm ↦ h₀ g hg ((e hg).1 hm)) f hf⟩
  by_cases hx : w ∈ x
  · have e {f} (hf : f ∈ env) : w ∈ f (x ⊓ d) ↔ w ∈ f d := henv f hf w _ _ (by simp [hx])
    exact ⟨fun h' f hf ↦ (e hf).1 (h' f hf), fun h' f hf hd ↦ h' f hf ((e hf).2 hd)⟩
  have e {f} (hf : f ∈ env) : w ∈ f (x ⊓ d) ↔ w ∈ f ∅ :=
    (henv f hf).mem_iff_of_notMem (by simp [hx])
  by_cases hd : w ∈ d
  · have e' {f} (hf : f ∈ env) : w ∈ f d ↔ w ∈ f Set.univ := (henv f hf).mem_iff_of_mem hd
    exact ⟨fun h' f hf ↦ (e' hf).2 ((h w hw hx).1 (fun g hg ↦ (e hg).1 (h' g hg)) f hf),
      fun h' f hf hm ↦ (h w hw hx).2 (fun g hg hm' ↦ h' g hg ((e hg).2 hm')) f hf ((e' hf).1 hm)⟩
  · have e' {f} (hf : f ∈ env) : w ∈ f d ↔ w ∈ f ∅ := (henv f hf).mem_iff_of_notMem hd
    exact ⟨fun h' f hf ↦ (e' hf).2 ((e hf).1 (h' f hf)),
      fun h' f hf hm ↦ h' f hf ((e hf).2 ((e' hf).1 hm))⟩

end TruthFunctional

/-! ### Local contexts as images -/

section Image

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {R : SetRel W ι}

/-- The local context of a context is the union of the local contexts of its worlds: where `R`
relates each world of `C` to the members of its local context, the local context of `C` is the
image of `C` under `R`. -/
theorem isLocalContext_image (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w})) :
    IsLocalContext C env (R.image C) := by
  refine ⟨transparent_iff_forall_singleton.2 fun w hw ↦ (h w hw).1.mono ?_, fun y hy ↦ ?_⟩
  · exact fun v ⟨u, hu, huv⟩ ↦ ⟨w, hw, hu ▸ huv⟩
  · rintro v ⟨w, hw, hwv⟩
    exact (h w hw).2 (transparent_iff_forall_singleton.1 hy w hw) ⟨w, rfl, hwv⟩

/-- A presupposition is satisfied in a context iff the context is included in the core of the
presupposition along the relation of each world to its local context. -/
theorem satisfied_iff_subset_core (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w}))
    (P : Set ι) : Satisfied C env P ↔ C ⊆ R.core P :=
  (satisfied_iff (isLocalContext_image h) P).trans (SetRel.image_core_gc C P)

end Image

/-! ### Modal environments -/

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

/-- A presupposition of the gap of a possibility operator is satisfied iff the context entails that
it is necessary. -/
theorem satisfied_preimage_iff {P : Set W} : Satisfied C {R.preimage} P ↔ C ⊆ R.core P :=
  satisfied_iff_subset_core (fun _ _ ↦ isLocalContext_preimage) P

/-! A restriction that depends on the world of evaluation is a set of pairs of that world and an
accessible one. -/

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
  (satisfied_iff isLocalContext_forall_rel _).trans
    ⟨fun h w hw v hv ↦ h (a := (w, v)) ⟨hv, hw, trivial⟩, fun h ⟨_, _⟩ ⟨hv, hw, _⟩ ↦ h hw hv⟩

end Modal

end Presupposition
