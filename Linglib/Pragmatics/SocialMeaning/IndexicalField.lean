module

public import Linglib.Core.Probability.Kernel.Composition.Lemmas

/-!
# Association fields

An association field gives each variant of a variable a signed strength toward each trait, and a
variant indexes a trait when that strength is positive; the traits a variant indexes are its
indexical field. The rates of a kernel are an association field, and a form indexes a row of a
composite kernel exactly when it indexes a meaning that indexes the row.

## Main definitions

* `AssociationField`: the strength of each variant toward each trait.
* `AssociationField.Indexes`: a variant indexes a trait when its strength toward it is positive.
* `AssociationField.ofKernel`: the association field of the rates of a kernel.

## Main statements

* `AssociationField.indexes_ofKernel_comp`: what a composite of kernels indexes is the relational
  composite of what its factors index.

## References

* [eckert-2008]
* [ochs-1992]
-/

@[expose] public section

namespace SocialMeaning

/-- An association field gives each variant of a variable a signed strength toward each trait,
positive when the variant indexes the trait and negative when it indexes away from it. -/
abbrev AssociationField (Variant Trait R : Type*) := Variant → Trait → R

namespace AssociationField

variable {Variant Trait R : Type*}

section Indexes

variable [Zero R] [LT R] (M : AssociationField Variant Trait R)

/-- A variant indexes a trait when its association with the trait is positive. -/
def Indexes (v : Variant) (t : Trait) : Prop := 0 < M v t

instance [DecidableLT R] (v : Variant) (t : Trait) : Decidable (M.Indexes v t) :=
  inferInstanceAs (Decidable (0 < M v t))

end Indexes

section Kernel

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The rates of a kernel are an association field: a form's association with a row of the kernel is
the mass the row gives it. -/
noncomputable def ofKernel (κ : Kernel α β) : AssociationField β α ℝ≥0∞ := fun b a ↦ κ a {b}

@[simp] theorem ofKernel_apply (κ : Kernel α β) (b : β) (a : α) : ofKernel κ b a = κ a {b} := rfl

@[simp] theorem indexes_ofKernel {κ : Kernel α β} {b : β} {a : α} :
    (ofKernel κ).Indexes b a ↔ κ a {b} ≠ 0 :=
  pos_iff_ne_zero

/-- A form indexes a row of a composition exactly when it indexes a meaning that indexes the row:
the direct relation of a form to a social meaning and the constitutive relation of that meaning to
an identity, in the model of [ochs-1992]. -/
theorem indexes_ofKernel_comp [Fintype β] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (η : Kernel β γ) (κ : Kernel α β) :
    (ofKernel (η ∘ₖ κ)).Indexes = Relation.Comp (ofKernel η).Indexes (ofKernel κ).Indexes := by
  ext c a
  simp only [indexes_ofKernel, Relation.Comp, Kernel.comp_apply_singleton_ne_zero_iff]
  exact exists_congr fun _ ↦ and_comm

end Kernel

end AssociationField

end SocialMeaning
