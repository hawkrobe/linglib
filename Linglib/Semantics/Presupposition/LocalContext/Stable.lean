module

public import Linglib.Semantics.Presupposition.LocalContext.Dependence

/-!
# Stable transparency

A sentence heard up to some point may go on in several ways, and its continuations may disagree
about its truth value. A restriction of the gap is *stably transparent* in a context if, at each
world of the context, whenever every continuation makes the sentence true with the restricted
gap, every continuation makes it true with the gap itself, and likewise for falsity. It looks only
at the truth values the continuations share, where transparency looks at each continuation, so it
is the weaker condition, and the two agree for a single continuation. Stable transparency is the
condition of Limited Symmetry at each parsing point after a trigger.

## Main definitions

* `StablyTransparent C env x`: at each `w ∈ C` and for each `d`, if `w ∈ f (x ⊓ d)` for every
  `f ∈ env` then `w ∈ f d` for every `f ∈ env`, and likewise with `∉`.

## Main results

* `Transparent.stablyTransparent`: a transparent restriction is stably transparent.
* `transparent_iff_forall_stablyTransparent_singleton`: transparency is stable transparency for
  each continuation alone.
* `stablyTransparent_iff`: stable transparency for truth-functional continuations.

## References

* [kalomoiros-2023]
* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W α : Type*} [SemilatticeInf α]

/-- A restriction `x` is **stably transparent** in `C` if, at each world of `C`, whenever every
continuation in `env` makes the sentence true (false) with `x ⊓ d`, every continuation makes it
true (false) with `d`. This is the condition of Limited Symmetry at each parsing point after a
trigger. -/
def StablyTransparent (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  ∀ d, ∀ w ∈ C, ((∀ f ∈ env, w ∈ f (x ⊓ d)) → ∀ f ∈ env, w ∈ f d) ∧
    ((∀ f ∈ env, w ∉ f (x ⊓ d)) → ∀ f ∈ env, w ∉ f d)

section Stable

variable {C : Set W} {env : Set (α → Set W)} {x : α}

/-- A transparent restriction is stably transparent. -/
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

/-- A restriction is transparent iff it is stably transparent for each continuation taken alone. -/
theorem transparent_iff_forall_stablyTransparent_singleton :
    Transparent C env x ↔ ∀ f ∈ env, StablyTransparent C {f} x := by
  simp only [stablyTransparent_singleton_iff, Transparent, Set.mem_singleton_iff, forall_eq]

end Stable

/-! ### Truth-functional continuations -/

section TruthFunctional

variable {C x : Set W} {env : Set (Set W → Set W)}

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

end Presupposition
