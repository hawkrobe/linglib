module

public import Linglib.Core.Order.SetRel
public import Linglib.Semantics.Mereology.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Mereology of relations

A thematic relation between objects and events is a relation `θ : SetRel α β` between two
mereologies, a set of pairs in the product part structure. Krifka's conditions on it are
part-structure properties of that set. Summativity is closure of `θ` under sums, uniqueness of
participants and of events are injectivity of the two projections on `θ`, and the mapping and
uniqueness conditions relate the parts of a related object to the parts of its event. Each
condition on the object side is the event-side condition of the converse relation `θ.inv`. A
relation maps to events exactly when the objects of a divisive set of events are divisive.
Uniqueness of objects makes mapping to subobjects the same as quantization of the events of each
object, and a summative relation with unique events gives each object one event.

A relation with unique participants is a partial function from events to objects, defined on the
events that have a participant; when it is summative it maps to objects exactly when those events
are closed under parts.

In order-theoretic terms the conditions are properties of the two projections of `θ`, as a set of
pairs ordered componentwise. Unique participants and general uniqueness of events are injectivity
of the projection to events and to objects, mapping to objects and to events say that the
projection is a fibration of the part orders (`Relation.Fibration`), so that it sends lower sets
to lower sets, and unique objects and unique events say that the lift of a part is unique.

## References

* [krifka-1989], [krifka-1998], [champollion-2017]
-/

@[expose] public section

namespace Mereology

open scoped SetRel

variable {α β : Type*}

/-! ### Uniqueness of participants and events -/

section Unique

variable (θ : SetRel α β)

/-- A relation has unique participants if an event has at most one `θ`-participant. -/
abbrev UP : Prop := Set.InjOn Prod.snd θ

/-- A relation has general uniqueness of events if an object participates in at most one
`θ`-event. -/
abbrev GUE : Prop := Set.InjOn Prod.fst θ

variable {θ}

theorem up_iff : UP θ ↔ ∀ ⦃x y e⦄, x ~[θ] e → y ~[θ] e → x = y :=
  ⟨fun h _ _ _ h₁ h₂ ↦ congrArg Prod.fst (h h₁ h₂ rfl),
    fun h ⟨_, e⟩ h₁ ⟨_, e'⟩ h₂ he ↦ by
      obtain rfl : e = e' := he
      exact Prod.ext (h h₁ h₂) rfl⟩

theorem gue_iff : GUE θ ↔ ∀ ⦃x e e'⦄, x ~[θ] e → x ~[θ] e' → e = e' :=
  ⟨fun h _ _ _ h₁ h₂ ↦ congrArg Prod.snd (h h₁ h₂ rfl),
    fun h ⟨x, _⟩ h₁ ⟨y, _⟩ h₂ hx ↦ by
      obtain rfl : x = y := hx
      exact Prod.ext rfl (h h₁ h₂)⟩

alias ⟨UP.eq, _⟩ := up_iff

alias ⟨GUE.eq, _⟩ := gue_iff

theorem UP.inv (h : UP θ) : GUE θ.inv := gue_iff.2 fun _ _ _ h₁ h₂ ↦ h.eq h₁ h₂

theorem GUE.inv (h : GUE θ) : UP θ.inv := up_iff.2 fun _ _ _ h₁ h₂ ↦ h.eq h₁ h₂

end Unique

/-! ### Summativity -/

section Sum

variable [SemilatticeSup α] [SemilatticeSup β]

/-- A relation is summative ([krifka-1989]), or cumulative in the sense of [krifka-1998], if
related pairs sum to related pairs. -/
abbrev SUM (θ : SetRel α β) : Prop := SupClosed θ

variable {θ : SetRel α β}

theorem SUM.sup (h : SUM θ) {x y : α} {e e' : β} (h₁ : x ~[θ] e) (h₂ : y ~[θ] e') :
    (x ⊔ y) ~[θ] (e ⊔ e') :=
  h h₁ h₂

theorem SUM.inv (h : SUM θ) : SUM θ.inv := SupClosed.relInv h

end Sum

/-! ### Mapping between parts -/

section Preorder

variable [Preorder α] [Preorder β] (θ : SetRel α β)

/-- A relation maps to events if a part of a related object is related to a part of the
event. -/
def ME : Prop := ∀ ⦃x e⦄, x ~[θ] e → ∀ ⦃y⦄, y ≤ x → ∃ e' ≤ e, y ~[θ] e'

/-- A relation maps to subevents if a proper part of a related object is related to a proper
part of the event. -/
def MSE : Prop := ∀ ⦃x e⦄, x ~[θ] e → ∀ ⦃y⦄, y < x → ∃ e' < e, y ~[θ] e'

/-- A relation has unique events if a part of a related object is related to exactly one
part of the event. -/
def UE : Prop := ∀ ⦃x e⦄, x ~[θ] e → ∀ ⦃y⦄, y ≤ x → ∃! e', e' ≤ e ∧ y ~[θ] e'

/-- A relation maps to objects if a part of a related event is related to a part of the
object, the converse of `ME`. -/
abbrev MO : Prop := ME θ.inv

/-- A relation maps to subobjects if a proper part of a related event is related to a proper
part of the object, the converse of `MSE`. -/
abbrev MSO : Prop := MSE θ.inv

/-- A relation has unique objects if a part of a related event is related to exactly one
part of the object, the converse of `UE`. -/
abbrev UO : Prop := UE θ.inv

variable {θ}

theorem UE.me (h : UE θ) : ME θ := fun _ _ hxe _ hle ↦ (h hxe hle).exists

theorem UO.mo (h : UO θ) : MO θ := UE.me h

/-- With mapping to objects, uniqueness of participants gives uniqueness of objects. -/
theorem UP.uo_of_mo (hU : UP θ) (hm : MO θ) : UO θ := fun _ _ hxe _ hle ↦
  let ⟨y, hy, hθ⟩ := hm hxe hle
  ⟨y, ⟨hy, hθ⟩, fun _ ⟨_, hz⟩ ↦ hU.eq hz hθ⟩

theorem GUE.ue_of_me (hG : GUE θ) (hm : ME θ) : UE θ := UP.uo_of_mo hG.inv hm

/-- A relation maps to events iff the objects related to a lower set of events form a lower
set. -/
theorem me_iff_forall_isLowerSet :
    ME θ ↔ ∀ s : Set β, IsLowerSet s → IsLowerSet (θ.preimage s) :=
  ⟨fun h _ hs _ _ hle ⟨_, he, hθ⟩ ↦ let ⟨e', he', hθ'⟩ := h hθ hle; ⟨e', hs he' he, hθ'⟩,
    fun h _ e hθ _ hle ↦ h _ (IsLowerSet.Iic e) hle ⟨e, le_rfl, hθ⟩⟩

/-- A relation maps to objects iff the events related to a lower set of objects form a lower
set. -/
theorem mo_iff_forall_isLowerSet :
    MO θ ↔ ∀ s : Set α, IsLowerSet s → IsLowerSet (θ.image s) :=
  me_iff_forall_isLowerSet

theorem ME.isLowerSet_preimage (h : ME θ) {s : Set β} (hs : IsLowerSet s) :
    IsLowerSet (θ.preimage s) :=
  me_iff_forall_isLowerSet.1 h s hs

end Preorder

theorem MSE.me [PartialOrder α] [Preorder β] {θ : SetRel α β} (h : MSE θ) : ME θ :=
  fun _ _ hxe _ hle ↦
    (eq_or_lt_of_le hle).elim (fun heq ↦ ⟨_, le_rfl, heq ▸ hxe⟩)
      (fun hlt ↦ let ⟨e', hlt', hθ⟩ := h hxe hlt; ⟨e', hlt'.le, hθ⟩)

theorem MSO.mo [Preorder α] [PartialOrder β] {θ : SetRel α β} (h : MSO θ) : MO θ := MSE.me h

section PartialOrder

variable [PartialOrder α] [PartialOrder β] {θ : SetRel α β}

/-- Uniqueness of events and of objects give mapping to subevents. The part of the event
related to a proper part of the object is proper, since the whole event's unique related part
of the object is the object itself. -/
theorem UE.mse_of_uo (hE : UE θ) (hO : UO θ) : MSE θ := fun _ _ hxe _ hyx ↦
  let ⟨e', ⟨he', hθ⟩, _⟩ := hE hxe hyx.le
  ⟨e', lt_of_le_of_ne he' fun h ↦ hyx.ne ((hO hxe le_rfl).unique ⟨hyx.le, h ▸ hθ⟩ ⟨le_rfl, hxe⟩),
    hθ⟩

theorem UO.mso_of_ue (hO : UO θ) (hE : UE θ) : MSO θ := UE.mse_of_uo hO hE

/-- Under uniqueness of objects, a relation maps to subobjects iff the events of each object form
a quantized predicate: it takes the whole event to relate the object, not a part of it
([krifka-1998], after (50)). -/
theorem UO.mso_iff_forall_qua (hO : UO θ) : MSO θ ↔ ∀ x, QUA {e | x ~[θ] e} :=
  ⟨fun hm _ ↦ qua_of_forall fun _ _ he hlt he' ↦
      let ⟨_, hy, hθ⟩ := hm he hlt
      hy.ne ((hO he hlt.le).unique ⟨hy.le, hθ⟩ ⟨le_rfl, he'⟩),
    fun hq _ x hxe e' hlt ↦
      let ⟨y, hy, hθ⟩ := (hO hxe hlt.le).exists
      ⟨y, lt_of_le_of_ne hy fun h ↦ hq x (h ▸ hθ : x ~[θ] e') hxe hlt.ne hlt.le, hθ⟩⟩

theorem UO.qua_of_mso (hO : UO θ) (hm : MSO θ) (x : α) : QUA {e | x ~[θ] e} :=
  hO.mso_iff_forall_qua.mp hm x

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup α] [SemilatticeSup β] {θ : SetRel α β}

/-- A summative relation with unique objects has unique participants: two participants of an event
sum to a participant of it, and each is a part of the sum related to the whole event. -/
theorem UO.up_of_sum (hO : UO θ) (hS : SUM θ) : UP θ := up_iff.2 fun _ _ _ ha hb ↦
  (hO (hS.sup ha hb) le_sup_left).unique ⟨le_sup_left, ha⟩ ⟨le_sup_right, hb⟩

/-- A summative relation with unique events has general uniqueness of events: two events of an
object sum to an event of it, as two readings of a novel do, and each is a part of the sum related
to the whole object ([krifka-1998], after (51)). -/
theorem UE.gue_of_sum (hE : UE θ) (hS : SUM θ) : GUE θ :=
  (UO.up_of_sum (θ := θ.inv) hE hS.inv).inv

end SemilatticeSup

/-! ### Partial thematic functions

A thematic role need not be defined on every event: in [champollion-2017] thematic roles are
partial functions from events to individuals, each event has at most one participant in each role
(thematic uniqueness), and a role is its own algebraic closure, so that it preserves sums
(cumulativity). These are the relations with unique participants that are summative, read as
partial functions defined on the events that have a participant. -/

section Partial

variable {θ : SetRel α β}

theorem MO.isLowerSet_cod [Preorder α] [Preorder β] (h : MO θ) : IsLowerSet θ.cod :=
  fun _ _ hle ⟨_, he⟩ ↦ let ⟨_, _, h'⟩ := h he hle; ⟨_, h'⟩

/-- A summative relation with unique participants maps to objects iff every part of an event
with a participant has a participant. -/
theorem UP.mo_iff_isLowerSet_cod [SemilatticeSup α] [SemilatticeSup β] (hU : UP θ)
    (hS : SUM θ) : MO θ ↔ IsLowerSet θ.cod :=
  ⟨MO.isLowerSet_cod, fun h _ x hxe _ hle ↦
    let ⟨x', hx'⟩ := h hle ⟨x, hxe⟩
    ⟨x', le_sup_right.trans_eq (hU.eq (sup_eq_left.2 hle ▸ hS.sup hxe hx') hxe), hx'⟩⟩

end Partial

end Mereology
