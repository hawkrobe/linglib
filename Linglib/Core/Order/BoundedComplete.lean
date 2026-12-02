module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Image
public import Mathlib.Order.WithBot

/-!
# Bounded-complete orders

Two pieces of partial information can be combined when they do not conflict. Order them by how much
they say. Two elements are then **compatible** when some element lies above both, and their
**unification** is the least such element, their join. An order is **bounded complete** when every
compatible pair has a join; an incompatible pair has none. These are the notions of Carpenter's
unification domains. Partial assignments are the case at hand: two possibilities are compatible when
they share their world and never give a referent different values, and merging two information
states joins their compatible points.

## Implementation notes

Compatibility is `Compat`, mathlib's `BddAbove` at a pair, so it is pointwise on functions and
componentwise on products, and it is decidable wherever it is on the components; `Compat` is an
`abbrev`, so the `BddAbove` API applies. The unification of `a` and `b` is stated as `IsLUB {a, b}
u`. In an `IsBoundedComplete` order joins of pairs reassociate (`IsLUB.pair_assoc`).

## References

* [carpenter-1992]
* [shieber-1986]
-/

@[expose] public section

/-!
### Bounds of pairs

An upper bound of a pair lies above both of its members, and their join is the least upper bound.
For functions the join is taken at each argument, and for pairs in each coordinate.
-/

theorem mem_upperBounds_pair {α : Type*} [Preorder α] {u a b : α} :
    u ∈ upperBounds ({a, b} : Set α) ↔ a ≤ u ∧ b ≤ u := by
  simp [upperBounds_insert, upperBounds_singleton]

theorem isLUB_pair_iff_forall_le {α : Type*} [Preorder α] {a b c : α} :
    IsLUB {a, b} c ↔ a ≤ c ∧ b ≤ c ∧ ∀ u, a ≤ u → b ≤ u → c ≤ u :=
  ⟨fun h ↦ ⟨(mem_upperBounds_pair.1 h.1).1, (mem_upperBounds_pair.1 h.1).2,
    fun _ ha hb ↦ h.2 (mem_upperBounds_pair.2 ⟨ha, hb⟩)⟩,
   fun ⟨ha, hb, h⟩ ↦ ⟨mem_upperBounds_pair.2 ⟨ha, hb⟩,
    fun _ hu ↦ h _ (mem_upperBounds_pair.1 hu).1 (mem_upperBounds_pair.1 hu).2⟩⟩

theorem isLUB_pair_pi_iff {F : Type*} {S : F → Type*} [∀ t, Preorder (S t)] {f g u : ∀ t, S t} :
    IsLUB {f, g} u ↔ ∀ t, IsLUB {f t, g t} (u t) := by
  simp only [isLUB_pi, Set.image_pair]

theorem isLUB_pair_prod_iff {α β : Type*} [Preorder α] [Preorder β] {a b c : α × β} :
    IsLUB {a, b} c ↔ IsLUB {a.1, b.1} c.1 ∧ IsLUB {a.2, b.2} c.2 := by
  simp only [isLUB_prod, Set.image_pair]

instance {F : Type*} {S : F → Type*} [Fintype F] [∀ t, Preorder (S t)]
    [∀ t (a b c : S t), Decidable (IsLUB {a, b} c)] (f g u : ∀ t, S t) :
    Decidable (IsLUB {f, g} u) :=
  decidable_of_iff _ isLUB_pair_pi_iff.symm

instance {α β : Type*} [Preorder α] [Preorder β] [∀ a b c : α, Decidable (IsLUB {a, b} c)]
    [∀ a b c : β, Decidable (IsLUB {a, b} c)] (a b c : α × β) : Decidable (IsLUB {a, b} c) :=
  decidable_of_iff _ isLUB_pair_prod_iff.symm

/-- A function *u* is the join of a function *f* with the function that takes the value *x* at one
argument and the least value everywhere else exactly when *u* agrees with *f* away from that
argument, and its value there is the join of the value of *f* with *x*. -/
theorem isLUB_pair_update_bot_iff {F : Type*} {S : F → Type*} [DecidableEq F]
    [∀ t, PartialOrder (S t)] [∀ t, OrderBot (S t)] {f u : ∀ t, S t} {t : F} {x : S t} :
    IsLUB {f, Function.update ⊥ t x} u ↔ IsLUB {f t, x} (u t) ∧ u = Function.update f t (u t) := by
  rw [isLUB_pair_pi_iff]
  refine ⟨fun h ↦ ⟨by simpa using h t, funext fun t' ↦ ?_⟩, fun ⟨h₁, h₂⟩ t' ↦ ?_⟩
  · rcases eq_or_ne t' t with rfl | ht
    · simp
    · have := isLUB_pair_iff_forall_le.1 (h t')
      rw [Function.update_of_ne ht]
      exact le_antisymm (this.2.2 _ le_rfl (by simp [Function.update_of_ne ht])) this.1
  · rcases eq_or_ne t' t with rfl | ht
    · simpa using h₁
    · rw [h₂]
      simp only [Function.update_of_ne ht, Pi.bot_apply]
      exact isLUB_pair_iff_forall_le.2 ⟨le_rfl, bot_le, fun _ h _ ↦ h⟩

/-- An order is **bounded complete** when every pair of elements with an upper bound has a least
upper bound. -/
class IsBoundedComplete (α : Type*) [Preorder α] : Prop where
  /-- A pair that is bounded above has a least upper bound. -/
  exists_isLUB_of_bddAbove : ∀ a b : α, BddAbove ({a, b} : Set α) → ∃ c, IsLUB {a, b} c

/-- In a bounded-complete order, joins of pairs reassociate. If *r* is the join of *w* with the join
of *p* and *q*, then *q* and *w* have a join, and *r* is the join of *p* with it. -/
theorem IsLUB.pair_assoc {α : Type*} [Preorder α] [IsBoundedComplete α] {p q w v r : α}
    (hv : IsLUB {p, q} v) (hr : IsLUB {v, w} r) : ∃ u, IsLUB {q, w} u ∧ IsLUB {p, u} r := by
  obtain ⟨hpv, hqv, hv'⟩ := isLUB_pair_iff_forall_le.1 hv
  obtain ⟨hvr, hwr, hr'⟩ := isLUB_pair_iff_forall_le.1 hr
  obtain ⟨u, hu⟩ := IsBoundedComplete.exists_isLUB_of_bddAbove q w
    ⟨r, mem_upperBounds_pair.2 ⟨hqv.trans hvr, hwr⟩⟩
  obtain ⟨hqu, hwu, hu'⟩ := isLUB_pair_iff_forall_le.1 hu
  exact ⟨u, hu, isLUB_pair_iff_forall_le.2 ⟨hpv.trans hvr, hu' r (hqv.trans hvr) hwr,
    fun x hpx hux ↦ hr' x (hv' x hpx (hqu.trans hux)) (hwu.trans hux)⟩⟩

/-!
### Compatibility

Two elements are compatible when they have a common upper bound. Compatibility is symmetric, every
element is compatible with itself, and elements below a compatible pair are compatible.
-/

section Compat

variable {α : Type*}

/-- Two elements are **compatible** when some element lies above both. This is the consistency
relation of unification. -/
abbrev Compat [Preorder α] (a b : α) : Prop := BddAbove ({a, b} : Set α)

theorem Compat.of_le [Preorder α] {a b u : α} (ha : a ≤ u) (hb : b ≤ u) : Compat a b :=
  ⟨u, mem_upperBounds_pair.mpr ⟨ha, hb⟩⟩

theorem Compat.symm [Preorder α] {a b : α} (h : Compat a b) : Compat b a :=
  h.mono (Set.pair_comm b a).le

theorem Compat.mono [Preorder α] {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) (h : Compat b d) :
    Compat a c :=
  let ⟨_, hu⟩ := h
  let ⟨hb, hd⟩ := mem_upperBounds_pair.mp hu
  .of_le (h₁.trans hb) (h₂.trans hd)

theorem compat_self [Preorder α] (a : α) : Compat a a := .of_le le_rfl le_rfl

/-- Two compatible maximal elements are equal, since a fully specified element has no proper
extension. -/
theorem Compat.eq_of_isMax [PartialOrder α] {a b : α} (h : Compat a b) (ha : IsMax a)
    (hb : IsMax b) : a = b :=
  let ⟨_, hu⟩ := h
  let ⟨hau, hbu⟩ := mem_upperBounds_pair.mp hu
  (ha.eq_of_le hau).trans (hb.eq_of_ge hbu)

theorem compat_pi_iff {F : Type*} {S : F → Type*} [∀ t, Preorder (S t)] {f g : ∀ t, S t} :
    Compat f g ↔ ∀ t, Compat (f t) (g t) := by
  simp only [Compat, bddAbove_pi, Set.image_pair]

theorem compat_prod_iff {β : Type*} [Preorder α] [Preorder β] {a b : α × β} :
    Compat a b ↔ Compat a.1 b.1 ∧ Compat a.2 b.2 := by
  simp only [Compat, bddAbove_prod, Set.image_pair]

theorem Compat.apply {F : Type*} {S : F → Type*} [∀ t, Preorder (S t)] {f g : ∀ t, S t}
    (h : Compat f g) (t : F) : Compat (f t) (g t) :=
  compat_pi_iff.mp h t

theorem bot_compat [Preorder α] [OrderBot α] (a : α) : Compat (⊥ : α) a := .of_le bot_le le_rfl

/-- In the reverse of an order, two elements are compatible exactly when they have a common lower
bound in the original order. -/
theorem compat_toDual_iff [Preorder α] {a b : α} :
    Compat (OrderDual.toDual a) (OrderDual.toDual b) ↔ ∃ c, c ≤ a ∧ c ≤ b :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨OrderDual.ofDual u, (mem_upperBounds_pair.1 hu).1, (mem_upperBounds_pair.1 hu).2⟩,
    fun ⟨c, ha, hb⟩ ↦ .of_le (u := OrderDual.toDual c) ha hb⟩

theorem compat_bot [Preorder α] [OrderBot α] (a : α) : Compat a (⊥ : α) := .of_le le_rfl bot_le

theorem not_compat_iff_of_forall_isMax [PartialOrder α] [OrderBot α]
    (h : ∀ a : α, a ≠ ⊥ → IsMax a) {a b : α} : ¬ Compat a b ↔ a ≠ ⊥ ∧ b ≠ ⊥ ∧ a ≠ b := by
  constructor
  · intro hc
    exact ⟨fun ha ↦ hc (ha ▸ bot_compat b), fun hb ↦ hc (hb ▸ compat_bot a),
      fun hab ↦ hc (hab ▸ compat_self a)⟩
  · rintro ⟨ha, hb, hab⟩ hc
    exact hab (hc.eq_of_isMax (h a ha) (h b hb))

instance {F : Type*} {S : F → Type*} [Fintype F] [∀ t, Preorder (S t)]
    [∀ t (a b : S t), Decidable (Compat a b)] (f g : ∀ t, S t) : Decidable (Compat f g) :=
  decidable_of_iff _ compat_pi_iff.symm

instance {β : Type*} [Preorder α] [Preorder β] [∀ a b : α, Decidable (Compat a b)]
    [∀ a b : β, Decidable (Compat a b)] (a b : α × β) : Decidable (Compat a b) :=
  decidable_of_iff _ compat_prod_iff.symm

end Compat

/-- Functions into bounded-complete orders, ordered argument by argument, form a bounded-complete
order. -/
instance {ι : Type*} {S : ι → Type*} [∀ i, Preorder (S i)] [∀ i, IsBoundedComplete (S i)] :
    IsBoundedComplete (∀ i, S i) where
  exists_isLUB_of_bddAbove a b h :=
    ⟨fun i ↦ (IsBoundedComplete.exists_isLUB_of_bddAbove (a i) (b i)
        (compat_pi_iff.mp h i)).choose,
      isLUB_pair_pi_iff.mpr fun i ↦ (IsBoundedComplete.exists_isLUB_of_bddAbove (a i) (b i)
        (compat_pi_iff.mp h i)).choose_spec⟩

namespace WithTop

/-- Whether an element of an order with a top adjoined is the top can be decided without deciding
equality among the other elements. -/
instance decidableEqTop {α : Type*} (x : WithTop α) : Decidable (x = ⊤) :=
  recTopCoe (isTrue rfl) (fun _ ↦ isFalse coe_ne_top) x

end WithTop

/-!
### Adjoining a bottom

A new least element, for a value that is undefined, is compatible with everything, and it changes
nothing about which of the old elements are compatible with each other.
-/

namespace WithBot

variable {α : Type*} [Preorder α] {a b : α}

@[simp] theorem compat_coe_coe : Compat (a : WithBot α) (b : WithBot α) ↔ Compat a b :=
  ⟨fun ⟨u, hu⟩ ↦ by
    obtain ⟨ha, hb⟩ := mem_upperBounds_pair.1 hu
    obtain ⟨u', rfl, hau⟩ := coe_le_iff.1 ha
    exact .of_le hau (coe_le_coe.1 hb),
   fun ⟨u, hu⟩ ↦ .of_le (u := (u : WithBot α)) (coe_le_coe.2 (mem_upperBounds_pair.1 hu).1)
    (coe_le_coe.2 (mem_upperBounds_pair.1 hu).2)⟩

instance [∀ a b : α, Decidable (Compat a b)] : ∀ x y : WithBot α, Decidable (Compat x y)
  | ⊥, y => isTrue (bot_compat y)
  | (a : α), ⊥ => isTrue (compat_bot _)
  | (a : α), (b : α) => decidable_of_iff _ compat_coe_coe.symm

end WithBot

/-!
### Nonempty finite sets under reverse inclusion

A nonempty finite set of alternatives says more the smaller it is, so these sets are ordered by
reverse inclusion. Two of them are compatible when they overlap, and their join is their
intersection.
-/

namespace Finset

variable {α : Type*} [DecidableEq α] {a b c : {s : Finset α // s.Nonempty}ᵒᵈ}

/-- Two nonempty finite sets, ordered by reverse inclusion so that the smaller set says more, are
compatible exactly when they have an element in common. -/
theorem compat_iff_inter_nonempty :
    Compat a b ↔ ((OrderDual.ofDual a).1 ∩ (OrderDual.ofDual b).1).Nonempty :=
  ⟨fun ⟨u, hu⟩ ↦ (OrderDual.ofDual u).2.mono
    (subset_inter (mem_upperBounds_pair.1 hu).1 (mem_upperBounds_pair.1 hu).2),
   fun h ↦ .of_le (u := OrderDual.toDual ⟨_, h⟩) inter_subset_left inter_subset_right⟩

/-- In that order, a nonempty finite set is the join of two others exactly when it is their
intersection. -/
theorem isLUB_pair_iff_eq_inter :
    IsLUB {a, b} c ↔ (OrderDual.ofDual c).1 = (OrderDual.ofDual a).1 ∩ (OrderDual.ofDual b).1 := by
  rw [isLUB_pair_iff_forall_le]
  refine ⟨fun ⟨ha, hb, h⟩ ↦ (subset_inter ha hb).antisymm ?_, fun h ↦ ?_⟩
  · exact h (OrderDual.toDual ⟨_, (OrderDual.ofDual c).2.mono (subset_inter ha hb)⟩)
      inter_subset_left inter_subset_right
  · exact ⟨h.subset.trans inter_subset_left, h.subset.trans inter_subset_right, fun u hau hbu ↦
      show (OrderDual.ofDual u).1 ⊆ (OrderDual.ofDual c).1 from h ▸ subset_inter hau hbu⟩

instance : Decidable (Compat a b) := decidable_of_iff _ compat_iff_inter_nonempty.symm

instance : Decidable (IsLUB {a, b} c) := decidable_of_iff _ isLUB_pair_iff_eq_inter.symm

end Finset
