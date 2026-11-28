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
* `Order.StaysIn`: `γ` sends every position into `R`.
* `Order.Reaches`, `Order.Departs`: `γ` is in `R` at its last position only, or at its first
  position only.
* `Order.Approaches`, `Order.Recedes`: `γ` stays outside `R`, and a given function on `α`
  strictly decreases along `γ`, or strictly increases.

## Main results

* `Order.enters_iff_ordConnected`: `γ` enters `R` if and only if `γ ⁻¹' R` is an order-connected
  set that contains `⊤` and not `⊥`.
* `Order.enters_iff_of_monotone`: a monotone map enters an upper set if and only if its ends lie
  on opposite sides of it.
* `Order.enters_comp_ofDual`: a map traversed the other way enters `R` if and only if the map
  leaves `R`. The other predicates have similar lemmas.
* `Order.reaches_iff_enters`: a map reaches `R` if and only if it enters `R` and is inside at one
  position only.
* `Order.crosses_iff_exists_enters_leaves`: a map crosses `R` if and only if at some position its
  initial segment enters `R` and its final segment leaves `R`.
* `Order.Enters.entries_eq`, `Order.Enters.exits_eq`: a relation series that enters `R` has one
  entry into `R` and no exit from it. The other predicates have similar lemmas.
-/

@[expose] public section

namespace Order

open OrderDual Set

variable {ι κ α β : Type*} [LinearOrder ι] [BoundedOrder ι] [LinearOrder κ] [BoundedOrder κ]
  (γ : ι → α) (R : Set α)

/-- `γ` enters `R`: it starts outside `R`, ends inside it, and stays inside once in. -/
def Enters : Prop := IsUpperSet (γ ⁻¹' R) ∧ γ ⊥ ∉ R ∧ γ ⊤ ∈ R

/-- `γ` leaves `R`: it starts inside `R`, ends outside it, and stays outside once out. -/
def Leaves : Prop := IsLowerSet (γ ⁻¹' R) ∧ γ ⊥ ∈ R ∧ γ ⊤ ∉ R

/-- `γ` crosses `R`: it starts and ends outside `R` and is inside it over one stretch. -/
def Crosses : Prop := (γ ⁻¹' R).OrdConnected ∧ (γ ⁻¹' R).Nonempty ∧ γ ⊥ ∉ R ∧ γ ⊤ ∉ R

/-- `γ` reaches `R`: it is inside `R` at its last position only. -/
def Reaches : Prop := γ ⁻¹' R = {⊤} ∧ (⊥ : ι) ≠ ⊤

/-- `γ` departs from `R`: it is inside `R` at its first position only. -/
def Departs : Prop := γ ⁻¹' R = {⊥} ∧ (⊥ : ι) ≠ ⊤

/-- `γ` stays in `R`: it is inside `R` throughout. -/
def StaysIn : Prop := ∀ i, γ i ∈ R

/-- `γ` approaches `R`: it is outside `R` throughout and nearer to it by `d` at each later
position, of which it has more than one. -/
def Approaches (d : α → β) [Preorder β] : Prop :=
  (∀ i, γ i ∉ R) ∧ StrictAnti (d ∘ γ) ∧ (⊥ : ι) ≠ ⊤

/-- `γ` recedes from `R`: it is outside `R` throughout and farther from it by `d` at each later
position, of which it has more than one. -/
def Recedes (d : α → β) [Preorder β] : Prop :=
  (∀ i, γ i ∉ R) ∧ StrictMono (d ∘ γ) ∧ (⊥ : ι) ≠ ⊤

variable {R γ}

theorem Reaches.enters (h : Reaches γ R) : Enters γ R := by
  obtain ⟨hS, hne⟩ := h
  refine ⟨?_, fun h ↦ ?_, ?_⟩
  · rw [hS, ← Ici_top]; exact .Ici ⊤
  · have : (⊥ : ι) ∈ γ ⁻¹' R := h
    rw [hS] at this
    exact hne this
  · show ⊤ ∈ γ ⁻¹' R; rw [hS]; rfl

theorem Departs.leaves (h : Departs γ R) : Leaves γ R := by
  obtain ⟨hS, hne⟩ := h
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [hS, ← Iic_bot]; exact .Iic ⊥
  · show ⊥ ∈ γ ⁻¹' R; rw [hS]; rfl
  · have : (⊤ : ι) ∈ γ ⁻¹' R := h
    rw [hS] at this
    exact hne this.symm

/-- No map both enters and leaves a set. -/
theorem Enters.not_leaves (h : Enters γ R) : ¬ Leaves γ R :=
  fun h' ↦ h'.2.2 h.2.2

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

/-- A map enters `R` if and only if membership in `R` is monotone along it, false at the first
position and true at the last. -/
theorem enters_iff_monotone :
    Enters γ R ↔ Monotone (fun i ↦ γ i ∈ R) ∧ γ ⊥ ∉ R ∧ γ ⊤ ∈ R :=
  and_congr_left fun _ ↦ ⟨fun h _ _ hij hi ↦ h hij hi, fun h _ _ hij hi ↦ h hij hi⟩

/-- A monotone map enters an upper set if and only if its ends lie on opposite sides of it. -/
theorem enters_iff_of_monotone [Preorder α] (hγ : Monotone γ) (hR : IsUpperSet R) :
    Enters γ R ↔ γ ⊥ ∉ R ∧ γ ⊤ ∈ R :=
  and_iff_right (hR.preimage hγ)

/-- A monotone map leaves a lower set if and only if its ends lie on opposite sides of it. -/
theorem leaves_iff_of_monotone [Preorder α] (hγ : Monotone γ) (hR : IsLowerSet R) :
    Leaves γ R ↔ γ ⊥ ∈ R ∧ γ ⊤ ∉ R :=
  and_iff_right (hR.preimage hγ)

/-- A map that approaches `R` ends nearer to it than it starts. -/
theorem Approaches.apply_top_lt_apply_bot [Preorder β] {d : α → β} (h : Approaches γ R d) :
    d (γ ⊤) < d (γ ⊥) :=
  h.2.1 (lt_of_le_of_ne bot_le h.2.2)

/-- A map that recedes from `R` ends farther from it than it starts. -/
theorem Recedes.apply_bot_lt_apply_top [Preorder β] {d : α → β} (h : Recedes γ R d) :
    d (γ ⊥) < d (γ ⊤) :=
  h.2.1 (lt_of_le_of_ne bot_le h.2.2)

/-! ### Reversal -/

/-- A map traversed the other way, on the dual order of positions, enters `R` if and only if the
map leaves `R`. -/
theorem enters_comp_ofDual : Enters (γ ∘ ofDual) R ↔ Leaves γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  simp only [Enters, Leaves, h, isUpperSet_preimage_ofDual_iff, Function.comp_apply, ofDual_bot,
    ofDual_top]
  tauto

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

theorem reaches_comp_ofDual : Reaches (γ ∘ ofDual) R ↔ Departs γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  have hne : ((⊥ : ιᵒᵈ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← toDual_top, ← toDual_bot, toDual_inj, eq_comm]
  refine and_congr ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩ hne
  · ext i
    have := congrArg (toDual i ∈ ·) h'
    simpa [h, ← toDual_bot] using this
  · ext i
    rw [h, mem_preimage, h', mem_singleton_iff, mem_singleton_iff, ← toDual_bot]
    exact ⟨fun h'' ↦ by rw [← h'', toDual_ofDual], fun h'' ↦ by rw [h'', ofDual_toDual]⟩

theorem departs_comp_ofDual : Departs (γ ∘ ofDual) R ↔ Reaches γ R := by
  have h : (γ ∘ ofDual) ⁻¹' R = ofDual ⁻¹' (γ ⁻¹' R) := rfl
  have hne : ((⊥ : ιᵒᵈ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← toDual_top, ← toDual_bot, toDual_inj, eq_comm]
  refine and_congr ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩ hne
  · ext i
    have := congrArg (toDual i ∈ ·) h'
    simpa [h, ← toDual_top] using this
  · ext i
    rw [h, mem_preimage, h', mem_singleton_iff, mem_singleton_iff, ← toDual_top]
    exact ⟨fun h'' ↦ by rw [← h'', toDual_ofDual], fun h'' ↦ by rw [h'', ofDual_toDual]⟩

omit [LinearOrder ι] [BoundedOrder ι] in
theorem staysIn_comp_ofDual : StaysIn (γ ∘ ofDual) R ↔ StaysIn γ R := OrderDual.forall

theorem approaches_comp_ofDual [Preorder β] {d : α → β} :
    Approaches (γ ∘ ofDual) R d ↔ Recedes γ R d := by
  have hne : ((⊥ : ιᵒᵈ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← toDual_top, ← toDual_bot, toDual_inj, eq_comm]
  simp only [Approaches, Recedes, OrderDual.forall, Function.comp_apply, ofDual_toDual,
    ← Function.comp_assoc, strictAnti_comp_ofDual_iff, hne]

theorem recedes_comp_ofDual [Preorder β] {d : α → β} :
    Recedes (γ ∘ ofDual) R d ↔ Approaches γ R d := by
  have hne : ((⊥ : ιᵒᵈ) ≠ ⊤ ↔ (⊥ : ι) ≠ ⊤) := by
    rw [ne_eq, ne_eq, ← toDual_top, ← toDual_bot, toDual_inj, eq_comm]
  simp only [Approaches, Recedes, OrderDual.forall, Function.comp_apply, ofDual_toDual,
    ← Function.comp_assoc, strictMono_comp_ofDual_iff, hne]

/-! ### A single position inside -/

/-- A map reaches `R` if and only if it enters `R` and is inside at one position only. -/
theorem reaches_iff_enters : Reaches γ R ↔ Enters γ R ∧ (γ ⁻¹' R).Subsingleton :=
  ⟨fun h ↦ ⟨h.enters, h.1 ▸ subsingleton_singleton⟩, fun ⟨h, hs⟩ ↦
    ⟨hs.eq_singleton_of_mem h.2.2, fun he ↦ h.2.1 (he ▸ h.2.2)⟩⟩

/-- A map departs from `R` if and only if it leaves `R` and is inside at one position only. -/
theorem departs_iff_leaves : Departs γ R ↔ Leaves γ R ∧ (γ ⁻¹' R).Subsingleton :=
  ⟨fun h ↦ ⟨h.leaves, h.1 ▸ subsingleton_singleton⟩, fun ⟨h, hs⟩ ↦
    ⟨hs.eq_singleton_of_mem h.2.1, fun he ↦ h.2.2 (he ▸ h.2.1)⟩⟩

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

/-- The initial segment of a map that enters `R`, up to the first position inside `R`, reaches
`R`. -/
theorem Enters.reaches_Iic (h : Enters γ R) {c : ι} (hc : IsLeast (γ ⁻¹' R) c) :
    Reaches (fun i : Set.Iic c ↦ γ (i : ι)) R := by
  refine reaches_iff_enters.2 ⟨⟨fun i j hij hi ↦ ?_, h.2.1, hc.1⟩, fun i hi j hj ↦ ?_⟩
  · exact h.1 (show (i : ι) ≤ j from hij) hi
  · exact Subtype.ext (le_antisymm (i.2.trans (hc.2 hj)) (j.2.trans (hc.2 hi)))

/-- The initial segment of a map that enters `R`, up to a position outside `R`, stays outside
`R`. -/
theorem Enters.forall_notMem_Iic (h : Enters γ R) {c : ι} (hc : γ c ∉ R) (i : Set.Iic c) :
    γ (i : ι) ∉ R :=
  fun hi ↦ hc (h.1 i.2 hi)

/-! ### Entries and exits of a series -/

section Counts

open RelSeries

variable {r : SetRel α α} {p : RelSeries r} {R : Set α}

theorem Enters.exits_eq (h : Enters p R) : p.exits R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.2 (h.1 Fin.castSucc_lt_succ.le hi.1)

theorem Enters.entries_eq (h : Enters p R) : p.entries R = 1 := by
  classical
  have h0 : p.head ∉ R := h.2.1
  have h1 : p.last ∈ R := h.2.2
  have := entries_add_head R p
  simpa [h.exits_eq, h0, h1] using this

theorem Leaves.entries_eq (h : Leaves p R) : p.entries R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.1 (h.1 Fin.castSucc_lt_succ.le hi.2)

theorem Leaves.exits_eq (h : Leaves p R) : p.exits R = 1 := by
  classical
  have h0 : p.head ∈ R := h.2.1
  have h1 : p.last ∉ R := h.2.2
  have := entries_add_head R p
  simpa [h.entries_eq, h0, h1] using this.symm

theorem StaysIn.entries_eq (h : StaysIn p R) : p.entries R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.1 (h _)

theorem StaysIn.exits_eq (h : StaysIn p R) : p.exits R = 0 :=
  stepCount_eq_zero_iff.2 fun _ hi ↦ hi.2 (h _)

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

/-- A series that crosses `R` has one step out of it. -/
theorem Crosses.exits_eq (h : Crosses p R) : p.exits R = 1 := by
  classical
  have h0 : p.head ∉ R := h.2.2.1
  have h1 : p.last ∉ R := h.2.2.2
  have := entries_add_head R p
  simpa [h.entries_eq, h0, h1] using this.symm

end Counts

end Order
