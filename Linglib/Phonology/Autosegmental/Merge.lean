/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.OCP

/-!
# Merging concatenation of autosegmental representations

Jardine and Heinz concatenate two representations by bridging them and merging the seam: on the
melody tier, the last node of the first factor and the first node of the second become one node
when they bear the same label, and that node keeps the lines of both. `AR.WithMerge m τ` is `AR τ`
with this concatenation at melody tier `m` as its multiplication, the repointing of the bridging
concatenation along `OCP.mergeIdx`; a string realizes as the product of its symbols' primitives.

The merge happens at the seam only, so a primitive that itself violates the OCP keeps its
violation. Collapsing every run after concatenating would merge it away. The two realizations
agree when the primitives are OCP-clean, because the collapse is a monoid hom from bridging to
merging concatenation.

## Main definitions

* `AR.WithMerge m τ`: representations under merging concatenation at melody tier `m`, a monoid.
* `AR.WithMerge.collapseHom`: the collapse, as a monoid hom from bridging concatenation.

## Main results

* `AR.WithMerge.link_ofMerge_mul`: a line of a merging concatenation is a line of the first
  factor, or a shifted line of the second.
* `AR.WithMerge.noCrossing_ofMerge_mul`, `AR.WithMerge.isCleanAt_ofMerge_mul`: merging
  concatenation preserves the NCC, and the OCP of OCP-clean factors.
* `AR.WithMerge.prod_map_toMerge`: over OCP-clean primitives, the realization by merging
  concatenation is the collapsed realization.

## Implementation notes

`AR.WithMerge` is a one-field structure and not a definitional synonym of `AR τ`, as mathlib's
`WithConv` is, so that the bridging and the merging product are never confused by unfolding.

Jardine and Heinz merge at every melody tier; `AR.WithMerge m τ` merges at one tier `m`, the
two-tier case their primitives assume. They prove associativity for the graphs generated from
primitives, whose tiers are strings; here the tiers are words, so it holds for all
representations.

## References

* [jardine-heinz-2015]
* [jardine-2019]
-/

@[expose] public section

namespace Autosegmental.AR

/-- Representations under merging concatenation at melody tier `m`: a copy of `AR τ` whose
multiplication merges the seam of tier `m`. -/
@[ext]
structure WithMerge {ι : Type*} (m : ι) (τ : ι → Type*) where
  /-- A representation as an element of the merging monoid. -/ toMerge ::
  /-- An element of the merging monoid as a representation. -/ ofMerge : AR τ

namespace WithMerge

variable {ι : Type*} {τ : ι → Type*} {m : ι}

@[simp] theorem ofMerge_toMerge (X : AR τ) : ofMerge (toMerge X : WithMerge m τ) = X := rfl

@[simp] theorem toMerge_ofMerge (X : WithMerge m τ) : toMerge (ofMerge X) = X := rfl

theorem ofMerge_injective : Function.Injective (ofMerge : WithMerge m τ → AR τ) :=
  fun _ _ ↦ WithMerge.ext

variable (m τ) in
/-- `ofMerge` and `toMerge` as an equivalence. -/
protected def equiv : WithMerge m τ ≃ AR τ where
  toFun := ofMerge
  invFun := toMerge
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype ι] [∀ i, DecidableEq (τ i)] : DecidableEq (WithMerge m τ) :=
  ofMerge_injective.decidableEq

/-- The empty representation. -/
instance : One (WithMerge m τ) := ⟨toMerge 1⟩

@[simp] theorem ofMerge_one : ofMerge (1 : WithMerge m τ) = 1 := rfl

section Mul

variable [DecidableEq ι] [DecidableEq (τ m)] (X Y : WithMerge m τ)

/-- Where tier `i` of the second factor starts in a merging concatenation. -/
def offset (i : ι) : ℕ :=
  if i = m then OCP.mergeOffset ((ofMerge X).word m) ((ofMerge Y).word m)
  else ((ofMerge X).word i).length

section
variable {X Y}

private theorem repointIdx_mergeIdx_of_lt {i : ι} {p : ℕ}
    (hp : p < ((ofMerge X).word i).length) :
    repointIdx m (OCP.mergeIdx ((ofMerge X).word m) ((ofMerge Y).word m)) i p = p := by
  rcases eq_or_ne i m with rfl | hi
  · exact (repointIdx_self p).trans (OCP.mergeIdx_of_lt hp)
  · exact repointIdx_of_ne hi p

private theorem repointIdx_runIdx_append_left {X Y : AR τ} {i : ι} {p : ℕ}
    (hp : p < (X.word i).length) :
    repointIdx m (OCP.runIdx (X.word m ++ Y.word m)) i p =
      repointIdx m (OCP.runIdx (X.word m)) i p := by
  rcases eq_or_ne i m with rfl | hi
  · simp only [repointIdx_self]
    exact OCP.runIdx_append_left hp
  · simp [hi]

private theorem repointIdx_mergeIdx_add (i : ι) (p : ℕ) :
    repointIdx m (OCP.mergeIdx ((ofMerge X).word m) ((ofMerge Y).word m)) i
      (((ofMerge X).word i).length + p) = offset X Y i + p := by
  rcases eq_or_ne i m with rfl | hi
  · rw [repointIdx_self, OCP.mergeIdx_length_add]
    simp [offset]
  · simp [offset, hi]

end

/-- **Merging concatenation**: the bridging concatenation with the seam of melody tier `m`
merged, the last node of `X` and the first node of `Y` becoming one node when they bear the
same label. -/
instance : Mul (WithMerge m τ) where
  mul X Y := toMerge <| (ofMerge X * ofMerge Y).repoint m
    (OCP.mergeAppend ((ofMerge X).word m) ((ofMerge Y).word m))
    (f := OCP.mergeIdx ((ofMerge X).word m) ((ofMerge Y).word m))
    fun _ hp ↦ OCP.mergeIdx_lt (by simpa using hp)

theorem ofMerge_mul : ofMerge (X * Y) = (ofMerge X * ofMerge Y).repoint m
    (OCP.mergeAppend ((ofMerge X).word m) ((ofMerge Y).word m))
    (f := OCP.mergeIdx ((ofMerge X).word m) ((ofMerge Y).word m))
    (fun _ hp ↦ OCP.mergeIdx_lt (by simpa using hp)) := rfl

variable {X Y}

@[simp] theorem word_ofMerge_mul_self :
    (ofMerge (X * Y)).word m = OCP.mergeAppend ((ofMerge X).word m) ((ofMerge Y).word m) := by
  rw [ofMerge_mul]
  exact AR.word_repoint_self ..

@[simp] theorem word_ofMerge_mul_of_ne {i : ι} (h : i ≠ m) :
    (ofMerge (X * Y)).word i = (ofMerge X).word i ++ (ofMerge Y).word i := by
  rw [ofMerge_mul]
  exact AR.word_repoint_of_ne _ _ _ _ h

/-- A line of a merging concatenation is a line of the first factor, or a line of the second
shifted to where that factor starts. -/
theorem link_ofMerge_mul {i j : ι} {r s : ℕ} :
    (ofMerge (X * Y)).Link i j r s ↔ (ofMerge X).Link i j r s ∨
      ∃ p q, (ofMerge Y).Link i j p q ∧ offset X Y i + p = r ∧ offset X Y j + q = s := by
  rw [ofMerge_mul, AR.link_repoint]
  constructor
  · rintro ⟨p, q, hl, rfl, rfl⟩
    rcases (AR.link_mul i j p q).mp hl with hX | ⟨hp, hq, hY⟩
    · left
      rwa [repointIdx_mergeIdx_of_lt hX.lt_left, repointIdx_mergeIdx_of_lt hX.lt_right]
    · refine .inr ⟨_, _, hY, ?_, ?_⟩
      · rw [← repointIdx_mergeIdx_add, Nat.add_sub_cancel' hp]
      · rw [← repointIdx_mergeIdx_add, Nat.add_sub_cancel' hq]
  · rintro (hX | ⟨p, q, hY, rfl, rfl⟩)
    · exact ⟨r, s, (AR.link_mul i j r s).mpr (.inl hX), repointIdx_mergeIdx_of_lt hX.lt_left,
        repointIdx_mergeIdx_of_lt hX.lt_right⟩
    · exact ⟨((ofMerge X).word i).length + p, ((ofMerge X).word j).length + q,
        (AR.link_mul i j _ _).mpr (.inr ⟨by omega, by omega, by simpa using hY⟩),
        repointIdx_mergeIdx_add i p, repointIdx_mergeIdx_add j q⟩

/-! ### The theorems of Jardine and Heinz -/

section Offset
variable {Z : WithMerge m τ}

private theorem offset_mul_left (i : ι) :
    offset (X * Y) Z i = offset X (Y * Z) i + offset Y Z i := by
  rcases eq_or_ne i m with rfl | hi
  · simp [offset, OCP.mergeOffset_mergeAppend_left]
  · simp [offset, hi]

private theorem offset_mul_right {i : ι} (h : 0 < ((ofMerge Y).word i).length) :
    offset X (Y * Z) i = offset X Y i := by
  rcases eq_or_ne i m with rfl | hi
  · simp [offset, OCP.mergeOffset_mergeAppend_right (List.length_pos_iff.mp h)]
  · simp [offset, hi]

end Offset

end Mul

variable [DecidableEq ι] [DecidableEq (τ m)]

/-- Merging concatenation is a monoid with the empty representation as unit
([jardine-heinz-2015] Theorems 1 and 3). -/
instance : Monoid (WithMerge m τ) where
  one_mul X := ofMerge_injective <| AR.ext (funext fun i ↦ by
    rcases eq_or_ne i m with rfl | hi
    · simp
    · simp [hi])
    fun i j r s ↦ by simp [link_ofMerge_mul, offset]
  mul_one X := ofMerge_injective <| AR.ext (funext fun i ↦ by
    rcases eq_or_ne i m with rfl | hi
    · simp
    · simp [hi])
    fun i j r s ↦ by simp [link_ofMerge_mul]
  mul_assoc X Y Z := by
    refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
    · rcases eq_or_ne i m with rfl | hi
      · simp [OCP.mergeAppend_assoc]
      · simp [hi]
    simp only [link_ofMerge_mul]
    constructor
    · rintro ((hX | ⟨p, q, hY, rfl, rfl⟩) | ⟨p, q, hZ, rfl, rfl⟩)
      · exact .inl hX
      · have hp := hY.lt_left
        have hq := hY.lt_right
        exact .inr ⟨p, q, .inl hY, by rw [offset_mul_right (by omega)],
          by rw [offset_mul_right (by omega)]⟩
      · exact .inr ⟨_, _, .inr ⟨p, q, hZ, rfl, rfl⟩, by rw [offset_mul_left]; omega,
          by rw [offset_mul_left]; omega⟩
    · rintro (hX | ⟨_, _, hY | ⟨p, q, hZ, rfl, rfl⟩, rfl, rfl⟩)
      · exact .inl (.inl hX)
      · have hp := hY.lt_left
        have hq := hY.lt_right
        exact .inl (.inr ⟨_, _, hY, by rw [offset_mul_right (by omega)],
          by rw [offset_mul_right (by omega)]⟩)
      · exact .inr ⟨p, q, hZ, by rw [offset_mul_left]; omega, by rw [offset_mul_left]; omega⟩

variable {X Y : WithMerge m τ}

/-- Merging concatenation preserves the NCC, the inductive step of [jardine-heinz-2015]
Theorem 4. -/
theorem noCrossing_ofMerge_mul (hX : (ofMerge X).NoCrossing) (hY : (ofMerge Y).NoCrossing) :
    (ofMerge (X * Y)).NoCrossing := by
  rw [ofMerge_mul]
  exact (hX.mul hY).repoint _ OCP.mergeIdx_monotone

/-- Merging concatenation of OCP-clean factors is OCP-clean, the inductive step of
[jardine-heinz-2015] Theorem 5. -/
theorem isCleanAt_ofMerge_mul (hX : (ofMerge X).IsCleanAt m) (hY : (ofMerge Y).IsCleanAt m) :
    (ofMerge (X * Y)).IsCleanAt m := by
  simpa [AR.IsCleanAt] using OCP.isClean_mergeAppend hX hY

/-- Over primitives obeying the NCC, every realization by merging concatenation obeys it
([jardine-heinz-2015] Theorem 4). -/
theorem noCrossing_ofMerge_prod {l : List (WithMerge m τ)}
    (h : ∀ X ∈ l, (ofMerge X).NoCrossing) :
    (ofMerge l.prod).NoCrossing := by
  induction l with
  | nil => exact AR.NoCrossing.one
  | cons X l ih =>
    rw [List.prod_cons]
    exact noCrossing_ofMerge_mul (h X (by simp)) (ih fun Y hY ↦ h Y (by simp [hY]))

/-- Over OCP-clean primitives, every realization by merging concatenation is OCP-clean
([jardine-heinz-2015] Theorem 5). -/
theorem isCleanAt_ofMerge_prod {l : List (WithMerge m τ)}
    (h : ∀ X ∈ l, (ofMerge X).IsCleanAt m) :
    (ofMerge l.prod).IsCleanAt m := by
  induction l with
  | nil => simp [AR.IsCleanAt]
  | cons X l ih =>
    rw [List.prod_cons]
    exact isCleanAt_ofMerge_mul (h X (by simp)) (ih fun Y hY ↦ h Y (by simp [hY]))

/-! ### Collapse as a homomorphism -/

section Collapse

variable {X Y : AR τ}

private theorem repointIdx_runIdx_append_right {i : ι} {p : ℕ} (hp : p < (Y.word i).length) :
    repointIdx m (OCP.runIdx (X.word m ++ Y.word m)) i ((X.word i).length + p) =
      offset (toMerge (X.collapse m) : WithMerge m τ) (toMerge (Y.collapse m)) i +
        repointIdx m (OCP.runIdx (Y.word m)) i p := by
  rcases eq_or_ne i m with rfl | hi
  · simp only [repointIdx_self, offset, ↓reduceIte, AR.word_collapse_self]
    exact OCP.runIdx_append_right hp
  · simp [offset, hi]

variable (X Y) in
theorem collapse_mul :
    toMerge ((X * Y).collapse m) =
      (toMerge (X.collapse m) * toMerge (Y.collapse m) : WithMerge m τ) := by
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · rcases eq_or_ne i m with rfl | hi
    · simp [OCP.destutter_append]
    · simp [hi]
  simp only [AR.link_collapse, link_ofMerge_mul, AR.word_mul]
  constructor
  · rintro ⟨p, q, hl, rfl, rfl⟩
    rcases (AR.link_mul i j p q).mp hl with hX | ⟨hp, hq, hY⟩
    · exact .inl ⟨p, q, hX, (repointIdx_runIdx_append_left hX.lt_left).symm,
        (repointIdx_runIdx_append_left hX.lt_right).symm⟩
    · refine .inr ⟨_, _, ⟨_, _, hY, rfl, rfl⟩, ?_, ?_⟩
      · rw [← repointIdx_runIdx_append_right hY.lt_left, Nat.add_sub_cancel' hp]
      · rw [← repointIdx_runIdx_append_right hY.lt_right, Nat.add_sub_cancel' hq]
  · rintro (⟨p, q, hX, rfl, rfl⟩ | ⟨_, _, ⟨p, q, hY, rfl, rfl⟩, rfl, rfl⟩)
    · exact ⟨p, q, (AR.link_mul i j p q).mpr (.inl hX), repointIdx_runIdx_append_left hX.lt_left,
        repointIdx_runIdx_append_left hX.lt_right⟩
    · exact ⟨(X.word i).length + p, (X.word j).length + q,
        (AR.link_mul i j _ _).mpr (.inr ⟨by omega, by omega, by simpa using hY⟩),
        repointIdx_runIdx_append_right hY.lt_left, repointIdx_runIdx_append_right hY.lt_right⟩

end Collapse

variable (m) in
/-- The collapse at melody tier `m`, a monoid hom from bridging to merging concatenation. -/
def collapseHom : AR τ →* WithMerge m τ where
  toFun X := toMerge (X.collapse m)
  map_one' := congrArg toMerge (AR.IsCleanAt.collapse_eq (by simp [AR.IsCleanAt]))
  map_mul' := collapse_mul

@[simp] theorem ofMerge_collapseHom (X : AR τ) : ofMerge (collapseHom m X) = X.collapse m := rfl

theorem collapseHom_of_isCleanAt {X : AR τ} (h : X.IsCleanAt m) :
    collapseHom m X = (toMerge X : WithMerge m τ) :=
  congrArg toMerge h.collapse_eq

/-- Over OCP-clean primitives, the realization by merging concatenation is the collapsed
realization. -/
theorem prod_map_toMerge {S : Type*} {g₀ : S → AR τ} (hg : ∀ s, (g₀ s).IsCleanAt m)
    (w : List S) :
    (w.map fun s ↦ (toMerge (g₀ s) : WithMerge m τ)).prod =
      toMerge ((w.map g₀).prod.collapse m) := by
  rw [← ofMerge_collapseHom, toMerge_ofMerge, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦ (collapseHom_of_isCleanAt (hg s)).symm)

end WithMerge

end Autosegmental.AR
