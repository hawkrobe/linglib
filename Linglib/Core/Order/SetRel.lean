module

public import Mathlib.Basic.Rel
public import Mathlib.Order.SupClosed

/-!
# Relations between ordered types

Supplements to `Mathlib/Order/SupClosed.lean` for a relation between two join-semilattices, as a
set of pairs in their product: closure under joins passes to the converse relation, and a relation
closed under joins sends sets closed under joins to sets closed under joins.
-/

@[expose] public section

open Set
open scoped SetRel

variable {α β : Type*}

namespace SetRel

section SemilatticeSup

variable [SemilatticeSup α] [SemilatticeSup β] {R : SetRel α β}

@[simp]
theorem supClosed_inv : SupClosed R.inv ↔ SupClosed R :=
  ⟨fun h _ ha _ hb ↦ h (a := Prod.swap _) ha (b := Prod.swap _) hb, fun h _ ha _ hb ↦ h ha hb⟩

alias ⟨_, _root_.SupClosed.relInv⟩ := supClosed_inv

end SemilatticeSup

end SetRel

/-- The image of a set closed under joins, under a relation closed under joins, is closed under
joins. -/
theorem SupClosed.relImage [SemilatticeSup α] [SemilatticeSup β] {R : SetRel α β} {s : Set α}
    (hR : SupClosed R) (hs : SupClosed s) : SupClosed (R.image s) :=
  fun _ ⟨_, ha, hab⟩ _ ⟨_, ha', hab'⟩ ↦ ⟨_, hs ha ha', hR hab hab'⟩
