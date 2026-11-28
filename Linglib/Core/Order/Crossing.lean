module

public import Linglib.Core.Order.RelSeries
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.UpperLower.Basic

/-!
# Maps from a bounded linear order into a set

Let `γ : ι → α` be a map from a bounded linear order, such as the positions of a finite series or
the unit interval, and let `R : Set α`. This file defines predicates that say how `γ` passes
through `R`. They are stated in terms of the set `γ ⁻¹' R` of positions that `γ` sends into `R`.

We say that `γ` *enters* `R` if `γ ⁻¹' R` is an upper set that contains `⊤` and not `⊥`. That is,
`γ` starts outside `R`, moves into it and stays there. Dually, `γ` *leaves* `R` if `γ ⁻¹' R` is a
lower set that contains `⊥` and not `⊤`. We say that `γ` *crosses* `R` if `γ ⁻¹' R` is a nonempty
order-connected set that contains neither `⊥` nor `⊤`.

## Main definitions

* `Order.Enters`, `Order.Leaves`, `Order.Crosses`: the three predicates above.

## Main results

* `Order.enters_iff_ordConnected`: `γ` enters `R` if and only if `γ ⁻¹' R` is an order-connected
  set that contains `⊤` and not `⊥`.
* `Order.enters_iff_of_monotone`: a monotone map enters an upper set if and only if its ends lie
  on opposite sides of it.
* `Order.enters_comp_ofDual`: a map traversed the other way enters `R` if and only if the map
  leaves `R`.
* `Order.enters_compl`: a map enters the complement of `R` if and only if it leaves `R`.
* `Order.crosses_iff_exists_enters_leaves`: a map crosses `R` if and only if at some position its
  initial segment enters `R` and its final segment leaves `R`.
* `Order.Enters.entries_eq`, `Order.Crosses.entries_eq`: a relation series that enters `R`, or
  crosses it, has one step into `R`.
-/

@[expose] public section

namespace Order

open OrderDual Set

variable {ι α : Type*} [LinearOrder ι] [BoundedOrder ι] (γ : ι → α) (R : Set α)

/-- `γ` enters `R`: it starts outside `R`, ends inside it, and stays inside once in. -/
def Enters : Prop := IsUpperSet (γ ⁻¹' R) ∧ γ ⊥ ∉ R ∧ γ ⊤ ∈ R

/-- `γ` leaves `R`: it starts inside `R`, ends outside it, and stays outside once out. -/
def Leaves : Prop := IsLowerSet (γ ⁻¹' R) ∧ γ ⊥ ∈ R ∧ γ ⊤ ∉ R

/-- `γ` crosses `R`: it starts and ends outside `R` and is inside it over one stretch. -/
def Crosses : Prop := (γ ⁻¹' R).OrdConnected ∧ (γ ⁻¹' R).Nonempty ∧ γ ⊥ ∉ R ∧ γ ⊤ ∉ R

variable {R γ}

/-- A map enters `R` if and only if the positions it sends into `R` are one stretch that
includes the last position and not the first. -/
theorem enters_iff_ordConnected :
    Enters γ R ↔ (γ ⁻¹' R).OrdConnected ∧ γ ⊥ ∉ R ∧ γ ⊤ ∈ R :=
  ⟨fun h ↦ ⟨h.1.ordConnected, h.2⟩, fun ⟨h, h₀, h₁⟩ ↦
    ⟨fun _ _ hab ha ↦ h.out ha h₁ ⟨hab, le_top⟩, h₀, h₁⟩⟩

/-- A map leaves `R` if and only if the positions it sends into `R` are one stretch that
includes the first position and not the last. -/
theorem leaves_iff_ordConnected :
    Leaves γ R ↔ (γ ⁻¹' R).OrdConnected ∧ γ ⊥ ∈ R ∧ γ ⊤ ∉ R :=
  ⟨fun h ↦ ⟨h.1.ordConnected, h.2⟩, fun ⟨h, h₀, h₁⟩ ↦
    ⟨fun _ _ hab hb ↦ h.out h₀ hb ⟨bot_le, hab⟩, h₀, h₁⟩⟩

/-- A monotone map enters an upper set if and only if its ends lie on opposite sides of it. -/
theorem enters_iff_of_monotone [Preorder α] (hγ : Monotone γ) (hR : IsUpperSet R) :
    Enters γ R ↔ γ ⊥ ∉ R ∧ γ ⊤ ∈ R :=
  and_iff_right (hR.preimage hγ)

/-- A monotone map leaves a lower set if and only if its ends lie on opposite sides of it. -/
theorem leaves_iff_of_monotone [Preorder α] (hγ : Monotone γ) (hR : IsLowerSet R) :
    Leaves γ R ↔ γ ⊥ ∈ R ∧ γ ⊤ ∉ R :=
  and_iff_right (hR.preimage hγ)

/-! ### Complement -/

/-- A map enters the complement of `R` if and only if it leaves `R`. -/
theorem enters_compl : Enters γ Rᶜ ↔ Leaves γ R := by
  simp only [Enters, Leaves, preimage_compl, isUpperSet_compl, mem_compl_iff, not_not]

/-- A map leaves the complement of `R` if and only if it enters `R`. -/
theorem leaves_compl : Leaves γ Rᶜ ↔ Enters γ R := by
  simp only [Enters, Leaves, preimage_compl, isLowerSet_compl, mem_compl_iff, not_not]

/-! ### Reversal -/

/-- A map traversed the other way, on the dual order of positions, enters `R` if and only if the
map leaves `R`. -/
theorem enters_comp_ofDual : Enters (γ ∘ ofDual) R ↔ Leaves γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  simp only [Enters, Leaves, h, isUpperSet_preimage_ofDual_iff, Function.comp_apply, ofDual_bot,
    ofDual_top]
  tauto

/-- A map traversed the other way leaves `R` if and only if the map enters `R`. -/
theorem leaves_comp_ofDual : Leaves (γ ∘ ofDual) R ↔ Enters γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  simp only [Enters, Leaves, h, isLowerSet_preimage_ofDual_iff, Function.comp_apply, ofDual_bot,
    ofDual_top]
  tauto

/-- A map crosses `R` if and only if it does so traversed the other way. -/
theorem crosses_comp_ofDual : Crosses (γ ∘ ofDual) R ↔ Crosses γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  simp only [Crosses, h, ordConnected_dual, Function.comp_apply, ofDual_bot, ofDual_top,
    OrderDual.ofDual.surjective.nonempty_preimage]
  tauto

/-! ### Initial and final segments -/

/-- A map crosses `R` if and only if at some position its initial segment enters `R` and its
final segment leaves `R`. -/
theorem crosses_iff_exists_enters_leaves :
    Crosses γ R ↔
      ∃ c : ι, Enters (fun i : Set.Iic c ↦ γ (i : ι)) R ∧
        Leaves (fun i : Set.Ici c ↦ γ (i : ι)) R := by
  constructor
  · rintro ⟨hc, ⟨c, hcR⟩, h₀, h₁⟩
    exact ⟨c, ⟨fun i j hij hi ↦ hc.out hi hcR ⟨hij, j.2⟩, h₀, hcR⟩,
      ⟨fun i j hji hi ↦ hc.out hcR hi ⟨j.2, hji⟩, hcR, h₁⟩⟩
  · rintro ⟨c, he, hl⟩
    have hcR : γ c ∈ R := he.2.2
    refine ⟨⟨fun i hi k hk j hj ↦ ?_⟩, ⟨c, hcR⟩, he.2.1, hl.2.2⟩
    rcases le_total j c with hjc | hcj
    · rcases le_total i c with hic | hci
      · exact he.1 (show (⟨i, hic⟩ : Set.Iic c) ≤ ⟨j, hjc⟩ from hj.1) hi
      · exact le_antisymm hjc (hci.trans hj.1) ▸ hcR
    · rcases le_total c k with hck | hkc
      · exact hl.1 (show (⟨j, hcj⟩ : Set.Ici c) ≤ ⟨k, hck⟩ from hj.2) hk
      · exact le_antisymm (hj.2.trans hkc) hcj ▸ hcR

/-! ### Steps of a series into a set -/

section Counts

open RelSeries

variable {r : SetRel α α} {p : RelSeries r} {R : Set α}

/-- A series that enters `R` has no step out of it. -/
theorem Enters.exits_eq (h : Enters p R) : p.exits R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.2 (h.1 Fin.castSucc_lt_succ.le hi.1)

/-- A series that enters `R` has one step into it. -/
theorem Enters.entries_eq (h : Enters p R) : p.entries R = 1 := by
  classical
  have h0 : p.head ∉ R := h.2.1
  have h1 : p.last ∈ R := h.2.2
  have := entries_add_head R p
  simpa [h.exits_eq, h0, h1] using this

/-- A series that leaves `R` has no step into it. -/
theorem Leaves.entries_eq (h : Leaves p R) : p.entries R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.1 (h.1 Fin.castSucc_lt_succ.le hi.2)

/-- A series that crosses `R` has one step into it. -/
theorem Crosses.entries_eq (h : Crosses p R) : p.entries R = 1 := by
  obtain ⟨hc, ⟨k, hk⟩, h0, -⟩ := h
  refine le_antisymm (stepCount_le_one fun i j hi hj ↦ ?_) (Nat.one_le_iff_ne_zero.2 fun hz ↦ ?_)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hj.1 (hc.out (x := i.succ) (y := j.succ) hi.2 hj.2
        ⟨by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt,
          Fin.castSucc_lt_succ.le⟩)
    · exact hi.1 (hc.out (x := j.succ) (y := i.succ) hj.2 hi.2
        ⟨by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hlt,
          Fin.castSucc_lt_succ.le⟩)
  · have hall : ∀ i : Fin (p.length + 1), p i ∉ R := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact h0
      | succ i ih => exact fun hi ↦ stepCount_eq_zero_iff.1 hz i ⟨ih, hi⟩
    exact hall k hk

end Counts

end Order
