module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Homogeneity.Defs
public import Linglib.Semantics.Exhaustification.InnocentExclusion
public import Linglib.Semantics.Exhaustification.InnocentInclusion

/-!
# Presuppositional exhaustification

A presuppositional exhaustivity operator asserts its prejacent alone and presupposes what the
exhaustivity operator asserts besides. Bassi, Del Pinal and Sauerland's `pex^{IE}` presupposes
that the relevant innocently excludable alternatives are false (`excludesIE`), and in trivalent
form it is true where the prejacent is true and the presupposition holds, and false exactly where
the prejacent is false, so that it contributes nothing to the falsity conditions of its
prejacent. The partial entry has the same presupposition and is undefined wherever it fails, so
that the presupposition projects from under negation. The two are true at the same worlds, and
the first extends the second. Del Pinal, Bassi and Sauerland's `pex^{IE+II}` adds to the partial
entry the presupposition that the
relevant innocently includable alternatives other than the prejacent are homogeneous, true
together or false together, and its presupposition survives negation: negation denies the
assertion and leaves the presupposition. When the prejacent lies between the meet and the join of
those alternatives, as `◇(p ∨ q)` lies between `◇p ∧ ◇q` and `◇p ∨ ◇q`, homogeneity makes it true
where all of them are and false where none is.

## Main definitions

* `pexIE`: the operator of Bassi, Del Pinal and Sauerland, the Strong Kleene conjunction of the
  prejacent with the presupposition.
* `pexIEPartial`: the entry with the same presupposition that is defined only where it holds.
* `pexII`: the operator of Del Pinal, Bassi and Sauerland, the partial entry with a further
  presupposition of homogeneity.

## Main results

* `pexIE_eq_true_iff_mem_exhIE`, `pexIE_nonneg_iff`: `pex^{IE}` is designated at K3 exactly where
  the exhaustified prejacent is true and at LP exactly where the prejacent is.
* `pexIE_eq_of_pexIEPartial_ne_undefined`: `pex^{IE}` extends the partial entry.
* `pexII_eq_restrict`: `pex^{IE+II}` is the partial entry restricted to the worlds where the
  relevant includable alternatives are homogeneous.
* `pexIEPartial_eq_pexIE`: the partial entry is `pex^{IE}` when the relevant excludable
  alternatives entail the prejacent.
* `pexII_eq_true_iff_forall_mem`, `pexII_eq_false_iff_forall_notMem`: a prejacent between
  the meet and the join of its relevant includable alternatives is true together with all of them
  and false together with all of them.

## Implementation notes

The two operators differ in their falsity conditions. Bassi, Del Pinal and Sauerland give the
trivalent entry as their (14) and set aside, in footnote 15, an entry that is false only where the
presupposition holds, since the contribution of `pex` to the falsity conditions of its prejacent
must be vacuous; the two entries agree when every excludable alternative is stronger than the
prejacent. The set-aside entry is `pexIEPartial`, the entry Crnič uses for the `exh` that
accompanies *only*. Del Pinal, Bassi and Sauerland state `pex^{IE+II}` as an assertion
and a presupposition and say that, other than the includable alternatives, they follow the earlier
paper; their negative free choice under negation, `¬pex^{IE+II}[□(T ∧ B)]` (their (20)), has the
presupposition `□T ↔ □B` project from under negation although `□T` and `□B` are weaker than the
prejacent, which takes the analogue of the set-aside entry for includable alternatives. `pexII`
follows the later paper.

## References

* [delpinal-bassi-sauerland-2024]
* [bassi-delpinal-sauerland-2021]
* [bar-lev-fox-2020]
* [crnic-2024]
-/

@[expose] public section

namespace Exhaustification

open Homogeneity

variable {World : Type*}

/-! ### `pex^{IE}` -/

open Classical in
/-- `pex^{IE}` ([bassi-delpinal-sauerland-2021], (14)) is true where the prejacent is true and the
relevant innocently excludable alternatives are false, and false exactly where the prejacent is
false: the Strong Kleene conjunction of the prejacent with the presupposition. -/
noncomputable def pexIE (ALT : Set (Set World)) (φ : Set World) (Rc : Set (Set World)) :
    World → Trivalent := fun w ↦
  Trivalent.ofProp (w ∈ φ) ⊓ (Trivalent.ofProp (w ∈ excludesIE ALT φ Rc) ⊔ .undefined)

@[inherit_doc] scoped notation "pexᴵᴱ" => pexIE

section PexIE

variable {ALT : Set (Set World)} {φ : Set World} {Rc : Set (Set World)} {w : World}

theorem pexIE_eq_true_iff : pexᴵᴱ ALT φ Rc w = .true ↔ w ∈ φ ∧ w ∈ excludesIE ALT φ Rc := by
  simp [pexIE]

theorem pexIE_eq_false_iff : pexᴵᴱ ALT φ Rc w = .false ↔ w ∉ φ := by
  simp [pexIE]

/-- With every alternative relevant, `pex^{IE}` is true exactly where the exhaustified prejacent
is. -/
theorem pexIE_eq_true_iff_mem_exhIE (h : ALT ⊆ Rc) : pexᴵᴱ ALT φ Rc w = .true ↔ w ∈ exhᴵᴱ ALT φ :=
  pexIE_eq_true_iff.trans <| and_congr_right fun _ ↦
    forall₂_congr fun _ hψ ↦ ⟨fun H ↦ H (h hψ.1), fun H _ ↦ H⟩

/-- `pex^{IE}` is not false exactly where its prejacent is true. -/
theorem pexIE_nonneg_iff : .undefined ≤ pexᴵᴱ ALT φ Rc w ↔ w ∈ φ := by
  rw [Trivalent.undefined_le_iff_ne_false, Ne, pexIE_eq_false_iff, not_not]

end PexIE

/-! ### The partial `pex^{IE}` -/

open Classical in
/-- The partial entry for `pex^{IE}` is defined where the relevant innocently excludable
alternatives are false, and there it has the truth value of the prejacent ([crnic-2024]). -/
noncomputable def pexIEPartial (ALT : Set (Set World)) (φ : Set World) (Rc : Set (Set World)) :
    World → Trivalent :=
  Trivalent.condEvent (· ∈ excludesIE ALT φ Rc) (· ∈ φ)

section PexIEPartial

variable {ALT : Set (Set World)} {φ : Set World} {Rc : Set (Set World)} {w : World}

@[simp] theorem pexIEPartial_ne_undefined_iff :
    pexIEPartial ALT φ Rc w ≠ .undefined ↔ w ∈ excludesIE ALT φ Rc := by
  simp [pexIEPartial]

@[simp] theorem pexIEPartial_eq_true_iff :
    pexIEPartial ALT φ Rc w = .true ↔ w ∈ excludesIE ALT φ Rc ∧ w ∈ φ := by
  simp [pexIEPartial]

@[simp] theorem pexIEPartial_eq_false_iff :
    pexIEPartial ALT φ Rc w = .false ↔ w ∈ excludesIE ALT φ Rc ∧ w ∉ φ := by
  simp [pexIEPartial]

theorem posExt_pexIEPartial :
    Trivalent.posExt (pexIEPartial ALT φ Rc) = Trivalent.posExt (pexᴵᴱ ALT φ Rc) := by
  ext w
  simp [pexIE_eq_true_iff, and_comm]

/-- `pex^{IE}` has the value of the partial entry wherever the partial entry is defined. -/
theorem pexIE_eq_of_pexIEPartial_ne_undefined (h : pexIEPartial ALT φ Rc w ≠ .undefined) :
    pexᴵᴱ ALT φ Rc w = pexIEPartial ALT φ Rc w := by
  rw [pexIEPartial_ne_undefined_iff] at h
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [pexIE_eq_true_iff, pexIEPartial_eq_true_iff, and_comm]
  · rw [pexIE_eq_false_iff, pexIEPartial_eq_false_iff, and_iff_right h]

/-- The partial entry is `pex^{IE}` when the relevant excludable alternatives entail the
prejacent: where the prejacent is false, so are they. -/
theorem pexIEPartial_eq_pexIE (hIE : ∀ ψ, ψ ∈ IE ALT φ → ψ ∈ Rc → ψ ⊆ φ) :
    pexIEPartial ALT φ Rc = pexᴵᴱ ALT φ Rc := by
  funext w
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [pexIEPartial_eq_true_iff, pexIE_eq_true_iff, and_comm]
  · rw [pexIEPartial_eq_false_iff, pexIE_eq_false_iff, and_iff_right_iff_imp]
    exact fun hw ψ hψ hR hwψ ↦ hw (hIE ψ hψ hR hwψ)

end PexIEPartial

/-! ### `pex^{IE+II}` -/

open Classical in
/-- `pex^{IE+II}` asserts the prejacent and presupposes that the innocently excludable
alternatives in the relevance set `Rc` are false and that the innocently includable ones in it,
other than the prejacent, are homogeneous. -/
noncomputable def pexII (ALT : Set (Set World)) (φ : Set World) (Rc : Set (Set World)) :
    World → Trivalent :=
  Trivalent.condEvent
    (· ∈ excludesIE ALT φ Rc ∩
      {w | Homogeneous {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} w})
    (· ∈ φ)

@[inherit_doc] scoped notation "pexᴵᴱ⁺ᴵᴵ" => pexII

variable {ALT : Set (Set World)} {φ : Set World} {Rc : Set (Set World)} {w : World}

theorem pexII_ne_undefined_iff :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ↔ w ∈ excludesIE ALT φ Rc ∧
      Homogeneous {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} w := by
  simp [pexII]

theorem pexII_eq_true_iff :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w = .true ↔ pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ∧ w ∈ φ := by
  simp [pexII]

theorem pexII_eq_false_iff :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w = .false ↔ pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ∧ w ∉ φ := by
  simp [pexII]

open Classical in
/-- `pex^{IE+II}` is the partial `pex^{IE}` restricted to the worlds where the relevant
includable alternatives other than the prejacent are homogeneous. -/
theorem pexII_eq_restrict :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = Trivalent.restrict
      (fun w ↦ Homogeneous {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} w) (pexIEPartial ALT φ Rc) := by
  funext w
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [pexII_eq_true_iff, pexII_eq_false_iff, pexII_ne_undefined_iff, and_comm] <;>
    exact and_left_comm

/-- A prejacent between the meet and the join of its relevant includable alternatives is true
under `pex` exactly where the presupposition holds and all of them are true. -/
theorem pexII_eq_true_iff_forall_mem
    (hl : ⋂₀ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} ⊆ φ)
    (hu : φ ⊆ ⋃₀ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ}) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w = .true ↔ pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ∧
      ∀ α ∈ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ}, w ∈ α :=
  pexII_eq_true_iff.trans <|
    and_congr_right fun h ↦ (pexII_ne_undefined_iff.1 h).2.mem_iff hl hu

/-- A prejacent between the meet and the join of its relevant includable alternatives is false
under `pex` exactly where the presupposition holds and all of them are false. -/
theorem pexII_eq_false_iff_forall_notMem
    (hl : ⋂₀ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} ⊆ φ)
    (hu : φ ⊆ ⋃₀ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ}) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w = .false ↔ pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ∧
      ∀ α ∈ {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ}, w ∉ α :=
  pexII_eq_false_iff.trans <| and_congr_right fun h ↦
    (pexII_ne_undefined_iff.1 h).2.notMem_iff hl hu

theorem pexII_ne_undefined_iff_of_inter_eq_empty
    (h : {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} = ∅) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc w ≠ .undefined ↔ w ∈ excludesIE ALT φ Rc := by
  simp [pexII_ne_undefined_iff, h]

/-- Without relevant includable alternatives, `pex^{IE+II}` is the partial `pex^{IE}`. -/
theorem pexII_eq_pexIEPartial (h : {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} = ∅) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = pexIEPartial ALT φ Rc := by
  funext w
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [pexII_eq_true_iff, pexII_eq_false_iff, pexII_ne_undefined_iff_of_inter_eq_empty h]

/-- Without relevant includable alternatives, `pex^{IE+II}` is `pex^{IE}` when the relevant
excludable alternatives entail the prejacent. -/
theorem pexII_eq_pexIE (h : {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} = ∅)
    (hIE : ∀ ψ, ψ ∈ IE ALT φ → ψ ∈ Rc → ψ ⊆ φ) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = pexᴵᴱ ALT φ Rc :=
  (pexII_eq_pexIEPartial h).trans (pexIEPartial_eq_pexIE hIE)

end Exhaustification
