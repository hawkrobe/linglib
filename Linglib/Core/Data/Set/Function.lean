/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Data.Set.Piecewise`.
-/
module

public import Mathlib.Data.Set.Piecewise

/-!
# Functions agreeing on a set

For functions `f g : α → β` and a set `s`, mathlib's `Set.EqOn f g s` says that `f` and `g` agree
on `s`. Agreeing on `s` with a function that agrees with `g` on `t` is agreeing with `g` on
`s ∩ t`: the relations of agreement on `s` and on `t` compose to agreement on `s ∩ t`. The
functions that agree with `g` on `t` are the functions `t.piecewise g y`, and those that agree
with `g` off a point `a` are the updates `Function.update g a b`, so quantifying over them is
quantifying over the values off `t`, or at `a`.

## Main results

* `Set.exists_eqOn_and_eqOn_iff`: `f` agrees on `s` with some function agreeing with `g` on `t`
  iff `f` agrees with `g` on `s ∩ t`.
* `Set.exists_eqOn_iff_exists_piecewise`: an existential over the functions agreeing with `g` on
  `t` as an existential over the functions `t.piecewise g y`.
* `Set.eqOn_compl_singleton_iff`: `f` agrees with `g` off `a` iff `f = update g a (f a)`.
* `Set.forall_eqOn_compl_singleton_iff`, `Set.exists_eqOn_compl_singleton_iff`: quantifiers over
  the functions agreeing with `g` off `a` as quantifiers over the values at `a`.
-/

public section

open Function

namespace Set

variable {α β : Type*} {f g : α → β} {s t : Set α} {a : α} {p : (α → β) → Prop}

theorem exists_eqOn_and_eqOn_iff : (∃ h, EqOn f h s ∧ EqOn h g t) ↔ EqOn f g (s ∩ t) := by
  classical
  exact ⟨fun ⟨_, hf, hg⟩ _ hx ↦ (hf hx.1).trans (hg hx.2), fun h ↦
    ⟨s.piecewise f g, (piecewise_eqOn ..).symm,
      (eqOn_piecewise s).2 ⟨inter_comm s t ▸ h, eqOn_refl ..⟩⟩⟩

theorem exists_eqOn_iff_exists_piecewise [DecidablePred (· ∈ t)] :
    (∃ f, EqOn f g t ∧ p f) ↔ ∃ y, p (t.piecewise g y) :=
  ⟨fun ⟨f, hf, hpf⟩ ↦ ⟨f, by rwa [show t.piecewise g f = f from
      funext fun i ↦ by by_cases hi : i ∈ t <;> simp [hi, fun hi ↦ (hf hi).symm]]⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, piecewise_eqOn .., hy⟩⟩

variable [DecidableEq α]

theorem eqOn_update_compl_singleton (g : α → β) (a : α) (b : β) : EqOn (update g a b) g {a}ᶜ :=
  fun _ hx ↦ update_of_ne hx _ _

theorem eqOn_compl_singleton_iff : EqOn f g {a}ᶜ ↔ f = update g a (f a) :=
  (eq_update_iff.trans <| and_iff_right rfl).symm

theorem forall_eqOn_compl_singleton_iff :
    (∀ f, EqOn f g {a}ᶜ → p f) ↔ ∀ b, p (update g a b) :=
  ⟨fun h _ ↦ h _ (eqOn_update_compl_singleton ..),
    fun h _ hf ↦ eqOn_compl_singleton_iff.1 hf ▸ h _⟩

theorem exists_eqOn_compl_singleton_iff :
    (∃ f, EqOn f g {a}ᶜ ∧ p f) ↔ ∃ b, p (update g a b) :=
  ⟨fun ⟨_, hf, hp⟩ ↦ ⟨_, eqOn_compl_singleton_iff.1 hf ▸ hp⟩,
    fun ⟨_, hp⟩ ↦ ⟨_, eqOn_update_compl_singleton .., hp⟩⟩

end Set
