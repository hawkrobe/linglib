/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Closure
public import Linglib.Core.Computability.Language
public import Linglib.Core.Computability.SyntacticMonoid
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Tier-based extensions of classes of languages

A tier is a set of symbols, and a language holds *on a tier* of a word when it contains
the word's projection, what is left after erasing the symbols off the tier. Reading a language on
a tier is a homomorphism `Language.onTier T` of Boolean algebras, and the *tier-based extension*
`Language.tierBased 𝒞` of a class `𝒞` of languages collects the members of `𝒞` read on some tier.
Heinz, Rawal and Tanner introduce the construction for the strictly local languages and Lambert
relativizes each class of the piecewise-local hierarchy in the same way; `Language.tierBased`
states it for an arbitrary class. The extension is a closure operator on classes of languages, and
[a class is its own extension exactly when it is closed under reading on a
tier](##Language.tierBased_eq_self_iff).

A symbol is *salient* for a language when inserting or deleting it can change membership, which
is to say that its syntactic class is not the identity. The salient symbols of a language read on
a tier are on the tier, and [a language is its own reading on a tier exactly when its salient
symbols are on the tier](##Language.onTier_eq_self_iff). So a language read on a tier is the same
base language [read on its salient symbols](##Language.onTier_isSalient), which lie on every tier
it can be read on: every tier-based language has a least tier.

## Implementation notes

A tier is a predicate `T : α → Prop` together with its decidability, as for `FreeMonoid.filter`:
`tierBased` quantifies over both, `∃ T, ∃ _ : DecidablePred T, …`, in the manner of mathlib's
`ComputablePred`. The base language of a tier-based language ranges over the whole alphabet.
Lambert takes it over the symbols of the tier, which gives the same extension for a class whose
members over the tier's symbols are the restrictions of its members over the alphabet.

## References

* [heinz-rawal-tanner-2011]
* [lambert-2023]
-/

@[expose] public section

namespace Language

variable {α : Type*} {𝒞 𝒟 : Set (Language α)} {L L' : Language α} {w : List α}

/-! ### Reading a language on a tier -/

section OnTier

variable (T T' : α → Prop) [DecidablePred T] [DecidablePred T']

/-- The language `L` read on the tier `T`, Lambert's `[L]_T`: the words whose projection to `T`
lies in `L`. It is the inverse image of `L` under `FreeMonoid.filter T`, as a homomorphism of
Boolean algebras. -/
def onTier : BoundedLatticeHom (Language α) (Language α) where
  toFun L := {w | w.filter T ∈ L}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

variable {T} in
@[simp] theorem mem_onTier : w ∈ onTier T L ↔ w.filter T ∈ L := Iff.rfl

/-- On the tier of the whole alphabet a language reads as itself. -/
@[simp] theorem onTier_true : onTier (fun _ : α ↦ True) L = L := Language.ext fun _ ↦ by simp

theorem onTier_onTier : onTier T (onTier T' L) = onTier (fun a ↦ T' a ∧ T a) L :=
  Language.ext fun w ↦ by simp [List.filter_filter]

/-- Reading on a tier commutes with reversal. -/
theorem reverse_onTier : (onTier T L).reverse = onTier T L.reverse :=
  Language.ext fun w ↦ by simp [mem_reverse, List.filter_reverse]

end OnTier

/-! ### The tier-based extension -/

/-- The *tier-based extension* of a class `𝒞` consists of the members of `𝒞` read on a tier. -/
def tierBased (𝒞 : Set (Language α)) : Set (Language α) :=
  {L | ∃ (T : α → Prop) (_ : DecidablePred T), ∃ L' ∈ 𝒞, onTier T L' = L}

theorem onTier_mem_tierBased (T : α → Prop) [DecidablePred T] (h : L ∈ 𝒞) :
    onTier T L ∈ tierBased 𝒞 :=
  ⟨T, _, L, h, rfl⟩

theorem subset_tierBased : 𝒞 ⊆ tierBased 𝒞 := fun L h ↦ ⟨fun _ ↦ True, inferInstance, L, h, by simp⟩

theorem tierBased_mono (h : 𝒞 ⊆ 𝒟) : tierBased 𝒞 ⊆ tierBased 𝒟 := by
  rintro _ ⟨T, _, L, hL, rfl⟩
  exact onTier_mem_tierBased T (h hL)

/-- The tier-based extension as a closure operator on classes of languages. A class is closed
when it is closed under reading on a tier. -/
def tierBasedClosure : ClosureOperator (Set (Language α)) := .ofPred tierBased
  (fun 𝒞 ↦ ∀ (T : α → Prop) [DecidablePred T], ∀ L ∈ 𝒞, onTier T L ∈ 𝒞)
  (fun _ ↦ subset_tierBased)
  (by
    rintro 𝒞 T _ _ ⟨T', _, L, hL, rfl⟩
    exact onTier_onTier T T' ▸ onTier_mem_tierBased _ hL)
  (by
    rintro 𝒞 𝒟 h h𝒟 _ ⟨T, _, L, hL, rfl⟩
    exact h𝒟 T L (h hL))

@[simp] theorem coe_tierBasedClosure : ⇑(tierBasedClosure (α := α)) = tierBased := rfl

/-- A class of languages is its own tier-based extension exactly when it is closed under reading
on a tier. -/
theorem tierBased_eq_self_iff :
    tierBased 𝒞 = 𝒞 ↔ ∀ (T : α → Prop) [DecidablePred T], ∀ L ∈ 𝒞, onTier T L ∈ 𝒞 :=
  tierBasedClosure.isClosed_iff.symm

/-! ### Salient symbols and the least tier -/

/-- A symbol is *salient* for a language when inserting or deleting it can change membership,
which is to say that its syntactic class is not the identity. A symbol that is not salient is
also called *neutral*. -/
def IsSalient (L : Language α) (a : α) : Prop := L.syntacticClass [a] ≠ 1

theorem not_isSalient_iff {a : α} : ¬ L.IsSalient a ↔ L.syntacticClass [a] = 1 := not_not

theorem isSalient_iff {a : α} :
    L.IsSalient a ↔ ∃ x y : List α, ¬ (x ++ [a] ++ y ∈ L ↔ x ++ y ∈ L) := by
  simp [IsSalient, syntacticClass_eq_one_iff]

/-- A language and its complement have the same salient symbols. -/
@[simp] theorem isSalient_compl {a : α} : Lᶜ.IsSalient a ↔ L.IsSalient a := by
  rw [isSalient_iff, isSalient_iff]
  exact exists₂_congr fun _ _ ↦ not_congr not_iff_not

section Salient

variable {T : α → Prop} [DecidablePred T]

/-- Erasing the symbols off a tier that holds the salient symbols keeps the syntactic class. -/
theorem syntacticClass_filter_of_isSalient (h : ∀ a, L.IsSalient a → T a) (w : List α) :
    L.syntacticClass (w.filter T) = L.syntacticClass w :=
  syntacticClass_filter (fun a ha ↦ not_isSalient_iff.1 (mt (h a) ha)) w

/-- A symbol that is salient for a language read on a tier is on the tier. -/
theorem IsSalient.of_onTier {a : α} (h : (onTier T L).IsSalient a) : T a :=
  Decidable.by_contra fun ha ↦
    h (syntacticClass_eq_one_iff.2 fun u v ↦ by simp [List.filter_append, ha])

/-- A language is its own reading on a tier exactly when its salient symbols are on the tier. -/
theorem onTier_eq_self_iff : onTier T L = L ↔ ∀ a, L.IsSalient a → T a :=
  ⟨fun h _ ha ↦ IsSalient.of_onTier (by rwa [h]), fun h ↦ Language.ext fun w ↦
    mem_iff_of_syntacticClass_eq (syntacticClass_filter_of_isSalient h w)⟩

/-- A language read on a tier is the same base language read on its salient symbols. These lie
on the tier by `Language.IsSalient.of_onTier`, so they form the least tier the language can be
read on. -/
theorem onTier_isSalient [DecidablePred L.IsSalient] (h : onTier T L' = L) :
    onTier L.IsSalient L' = L := by
  have hS : onTier L.IsSalient L = L := onTier_eq_self_iff.2 fun _ ↦ id
  ext w
  have hT : (w.filter L.IsSalient).filter T = w.filter L.IsSalient :=
    List.filter_eq_self.2 fun a ha ↦ decide_eq_true <| IsSalient.of_onTier <| by
      rw [h]
      exact of_decide_eq_true (List.mem_filter.1 ha).2
  have h₁ := Set.ext_iff.1 h (w.filter L.IsSalient)
  rw [mem_onTier, hT] at h₁
  exact h₁.trans (Set.ext_iff.1 hS w)

/-- Every tier-based language is a member of the base class read on its salient symbols. -/
theorem exists_onTier_isSalient_eq_of_mem_tierBased [DecidablePred L.IsSalient]
    (h : L ∈ tierBased 𝒞) : ∃ L' ∈ 𝒞, onTier L.IsSalient L' = L := by
  obtain ⟨T, _, L', hL', h⟩ := h
  exact ⟨L', hL', onTier_isSalient h⟩

end Salient

end Language
