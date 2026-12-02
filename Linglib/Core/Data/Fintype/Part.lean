/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Linglib.Core.Data.Part

/-!
# Fintype instance for `Part`, and deciding claims about families of partial values

`Part α` is in bijection with `Option α` through `Part.ofOption`, so it is a `Fintype` when `α`
is. This file declares that instance and, for families `∀ i, Part (β i)` over a finite index type,
instances deciding the equality and order of two families with decidable domains and a universal or
existential claim about all families. A claim about the families defined exactly where a predicate
`p` holds is a claim about the dependent functions `∀ i, p i → β i`, and is decided over the total
families.

## Implementation notes

Partial values have no computable `DecidableEq`, so a predicate on them is in general decidable
only at particular values and `Fintype.decidableForallFintype` does not apply. The instances here
ask for the predicate to be decidable at the images of families of options, or of total families,
where domains are decidable; the classical step is in the proofs of the equivalences, and the
decision procedures compute. [UPSTREAM]
-/

@[expose] public section

open Function

namespace Part

variable {α : Type*}

instance fintype [Fintype α] : Fintype (Part α) :=
  .ofBijective _ ofOption_bijective

end Part

section Pi

variable {ι : Type*} {β : ι → Type*}

instance Pi.partDecidableEq [Fintype ι] [∀ i, DecidableEq (β i)] (f g : ∀ i, Part (β i))
    [∀ i, Decidable (f i).Dom] [∀ i, Decidable (g i).Dom] : Decidable (f = g) :=
  decidable_of_iff (∀ i, f i = g i) funext_iff.symm

instance Pi.partDecidableLE [Fintype ι] [∀ i, DecidableEq (β i)] (f g : ∀ i, Part (β i))
    [∀ i, Decidable (f i).Dom] [∀ i, Decidable (g i).Dom] : Decidable (f ≤ g) :=
  decidable_of_iff (∀ i, f i ≤ g i) Iff.rfl

variable {P : (∀ i, Part (β i)) → Prop}

instance Part.decidableForallPi [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    [∀ g : ∀ i, Option (β i), Decidable (P fun i ↦ ↑(g i))] : Decidable (∀ g, P g) :=
  decidable_of_iff (∀ g : ∀ i, Option (β i), P fun i ↦ ↑(g i))
    (Surjective.piMap fun _ ↦ Part.ofOption_surjective).forall.symm

instance Part.decidableExistsPi [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    [∀ g : ∀ i, Option (β i), Decidable (P fun i ↦ ↑(g i))] : Decidable (∃ g, P g) :=
  decidable_of_iff (∃ g : ∀ i, Option (β i), P fun i ↦ ↑(g i))
    (Surjective.piMap fun _ ↦ Part.ofOption_surjective).exists.symm

variable {p : ι → Prop}

/-- The families of partial values defined exactly where `p` holds are the dependent functions
on the proofs of `p`. -/
theorem Part.forall_dom_iff :
    (∀ g : ∀ i, Part (β i), (∀ i, (g i).Dom ↔ p i) → P g) ↔
      ∀ f : ∀ i, p i → β i, P fun i ↦ ⟨p i, f i⟩ :=
  ⟨fun h f ↦ h _ fun _ ↦ .rfl, fun h g hg ↦ by
    obtain rfl : (fun i ↦ (g i).Dom) = p := funext fun i ↦ propext (hg i)
    exact h fun i ↦ (g i).get⟩

/-- The families defined exactly where `p` holds are the restrictions of total families to `p`,
pointwise mathlib's `PFun.res`. -/
theorem Part.forall_dom_iff_forall_pi [∀ i, Nonempty (β i)] :
    (∀ g : ∀ i, Part (β i), (∀ i, (g i).Dom ↔ p i) → P g) ↔
      ∀ f : ∀ i, β i, P fun i ↦ ⟨p i, fun _ ↦ f i⟩ := by
  classical
  refine Part.forall_dom_iff.trans ⟨fun h f ↦ h fun i _ ↦ f i, fun h f ↦ ?_⟩
  convert h fun i ↦ if hi : p i then f i hi else Classical.arbitrary _ using 3 with i
  exact funext fun hi ↦ by simp only [hi, dite_true]

/-- Over a finite index type, a claim about every family defined exactly where `p` holds is
decided over the total families. -/
instance Part.decidableForallDomPi [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] [∀ f : ∀ i, β i, Decidable (P fun i ↦ ⟨p i, fun _ ↦ f i⟩)] :
    Decidable (∀ g : ∀ i, Part (β i), (∀ i, (g i).Dom ↔ p i) → P g) :=
  decidable_of_iff _ Part.forall_dom_iff_forall_pi.symm

end Pi
