/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Logic.Function.DependsOn`.
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Piecewise

/-!
# Dependence on a set of variables

Mathlib's `DependsOn f s` says that a function `f` of a family `x : Π i, α i` takes the same value
at two families that agree on `s`. If `f` depends on `s` and on `t`, it depends on `s ∩ t`. If `f`
depends on `s`, then `fun x ↦ f (update x i y)` depends on `s \ {i}`. If each coordinate `g · j`
of a map between families depends on `S j` and `f` depends on `T`, then `f ∘ g` depends on
`⋃ j ∈ T, S j`.

A function of a set depends on `s`, `Set.DependsOn f s`, when its value at a set `X` is its value
at `s ∩ X`. This is dependence on `s` of the function of the set's predicate, stated without taking
a set for a predicate. A function that depends on a finite set depends on the elements it does not
ignore, and that is the least set it depends on.

## Main definitions

* `Set.DependsOn`: a function of a set depends on `s`.

## Main results

* `DependsOn.inter`: a function that depends on `s` and on `t` depends on `s ∩ t`.
* `DependsOn.comp_update`: `fun x ↦ f (update x i y)` depends on `s \ {i}` when `f` depends on
  `s`.
* `DependsOn.comp`: `f ∘ g` depends on the variables that the coordinates of `g` read at the
  variables `f` reads.
* `Set.dependsOn_iff_dependsOn_ofPred`: `Set.DependsOn` is `DependsOn` of the function of the
  set's predicate.
* `Set.isLeast_dependsOn`: the least set a function of a set depends on, when it depends on a
  finite set.
-/

public section

open Function Set

section Inter

variable {ι β : Type*} {α : ι → Type*} {f : (Π i, α i) → β} {s t : Set ι}

open Classical in
/-- A function that depends on `s` and on `t` depends on `s ∩ t`. -/
theorem DependsOn.inter (hs : DependsOn f s) (ht : DependsOn f t) : DependsOn f (s ∩ t) :=
  fun x y h ↦ (hs (y := s.piecewise x y) fun _ hi ↦ (piecewise_eq_of_mem _ _ _ hi).symm).trans <|
    ht fun i hi ↦ by
      by_cases his : i ∈ s
      · rw [piecewise_eq_of_mem _ _ _ his, h i ⟨his, hi⟩]
      · rw [piecewise_eq_of_notMem _ _ _ his]

end Inter

section Comp

variable {ι κ γ : Type*} {α : ι → Type*} {β : κ → Type*} {g : (Π i, α i) → Π j, β j}
  {S : κ → Set ι} {f : (Π j, β j) → γ} {T : Set κ}

/-- If each coordinate `g · j` depends on `S j` and `f` depends on `T`, then `f ∘ g` depends on
the union of the `S j` over `j ∈ T`. -/
theorem DependsOn.comp (hf : DependsOn f T) (hg : ∀ j, DependsOn (g · j) (S j)) :
    DependsOn (f ∘ g) (⋃ j ∈ T, S j) :=
  fun _ _ h ↦ hf fun j hj ↦ hg j fun i hi ↦ h i (mem_biUnion hj hi)

end Comp

section Update

variable {ι β : Type*} {α : ι → Type*} [DecidableEq ι] {f : (Π i, α i) → β} {s : Set ι}

/-- If one replaces the variable indexed by `i`, then `f` no longer depends on this variable.
Mathlib's `DependsOn.update` is the case of a finite `s`. -/
theorem DependsOn.comp_update (hf : DependsOn f s) (i : ι) (y : α i) :
    DependsOn (fun x ↦ f (update x i y)) (s \ {i}) := fun _ _ h ↦ hf fun k hk ↦ by
  obtain rfl | hki := eq_or_ne k i
  · simp
  · simp [hki, h k ⟨hk, hki⟩]

end Update

section Set

variable {ι κ β : Type*} {f : Set ι → β} {s t : Set ι}

/-- A function of a set depends on `s` if its value at `X` is its value at `s ∩ X`, the part of
`X` in `s`. -/
@[expose] protected def Set.DependsOn (f : Set ι → β) (s : Set ι) : Prop :=
  ∀ X, f (s ∩ X) = f X

namespace Set.DependsOn

theorem congr (hf : Set.DependsOn f s) {X Y : Set ι} (h : s ∩ X = s ∩ Y) : f X = f Y := by
  rw [← hf X, h, hf Y]

theorem mono (hst : s ⊆ t) (hf : Set.DependsOn f s) : Set.DependsOn f t := fun X ↦ by
  rw [← hf (t ∩ X), ← inter_assoc, inter_eq_left.2 hst, hf X]

/-- A function of a set that depends on `s` and on `t` depends on `s ∩ t`. -/
theorem inter (hs : Set.DependsOn f s) (ht : Set.DependsOn f t) : Set.DependsOn f (s ∩ t) :=
  fun X ↦ by rw [inter_assoc, hs, ht]

/-- A function of the preimage of a set depends on the image of what the function depends on. -/
theorem comp_preimage {g : Set κ → β} {u : Set κ} (hg : Set.DependsOn g u) (φ : κ → ι) :
    Set.DependsOn (fun d ↦ g (φ ⁻¹' d)) (φ '' u) :=
  fun d ↦ hg.congr (by ext k; simp only [mem_inter_iff, mem_preimage, mem_image]; grind)

end Set.DependsOn

theorem Set.dependsOn_univ (f : Set ι → β) : Set.DependsOn f univ := fun X ↦ by rw [univ_inter]

/-- A function of a set depends on `s` iff it agrees on two sets with the same members in `s`. -/
theorem Set.dependsOn_iff_forall_mem :
    Set.DependsOn f s ↔ ∀ ⦃X Y : Set ι⦄, (∀ i ∈ s, i ∈ X ↔ i ∈ Y) → f X = f Y :=
  ⟨fun h X Y hXY ↦ h.congr (by ext i; simpa using fun hi ↦ hXY i hi),
    fun h X ↦ h fun i hi ↦ by simp [hi]⟩

/-- A function of a set depends on `s` iff, as a function of the predicate of the set, it depends
on `s`. -/
theorem Set.dependsOn_iff_dependsOn_ofPred :
    Set.DependsOn f s ↔ _root_.DependsOn (fun p : ι → Prop ↦ f {i | p i}) s := by
  rw [Set.dependsOn_iff_forall_mem]
  refine ⟨fun h p q hpq ↦ h fun i hi ↦ by simp [hpq i hi], fun h X Y hXY ↦ ?_⟩
  simpa using h (x := (· ∈ X)) (y := (· ∈ Y)) fun i hi ↦ propext (hXY i hi)

/-- A function of a set ignores `i` when removing it never changes the value. -/
theorem Set.dependsOn_compl_singleton_iff {i : ι} :
    Set.DependsOn f {i}ᶜ ↔ ∀ X, f (X \ {i}) = f X := by
  simp only [Set.DependsOn, inter_comm _ᶜ, sdiff_eq]

/-- A function of a set that depends on a finite set depends on the elements it does not ignore,
and every set it depends on contains them. -/
theorem Set.isLeast_dependsOn (hs : s.Finite) (hf : Set.DependsOn f s) :
    IsLeast {t | Set.DependsOn f t} {i | ¬ Set.DependsOn f {i}ᶜ} := by
  refine ⟨fun X ↦ ?_, fun t ht i hi ↦ by_contra fun hit ↦
    hi (ht.mono (subset_compl_singleton_iff.2 hit))⟩
  have key {D : Set ι} (hD : D.Finite) (h : ∀ i ∈ D, Set.DependsOn f {i}ᶜ) (X : Set ι) :
      f (X \ D) = f X := by
    induction D, hD using Set.Finite.induction_on generalizing X with
    | empty => simp
    | insert _ _ ih =>
      rw [← union_singleton, ← sdiff_sdiff,
        Set.dependsOn_compl_singleton_iff.1 (h _ (mem_insert ..)),
        ih fun i hi ↦ h i (mem_insert_of_mem _ hi)]
  rw [← hf X, ← hf (_ ∩ X), ← key (hs.sdiff (t := {i | ¬ Set.DependsOn f {i}ᶜ}))
    (fun i hi ↦ not_not.1 hi.2) (s ∩ X)]
  congr 1
  ext i
  simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
  tauto

end Set
