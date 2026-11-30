module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Homogeneity.Defs
public import Linglib.Semantics.Exhaustification.InnocentExclusion
public import Linglib.Semantics.Exhaustification.InnocentInclusion

/-!
# Presuppositional exhaustification

A presuppositional exhaustivity operator asserts its prejacent alone and presupposes what the
exhaustivity operator asserts besides. `pex^{IE}` presupposes that the relevant innocently
excludable alternatives are false (`excludesIE`): it is defined where they are, and there it has
the truth value of the prejacent, so the presupposition projects from under negation.
Del Pinal, Bassi and Sauerland's `pex^{IE+II}` adds the presupposition that the
relevant innocently includable alternatives other than the prejacent are homogeneous, true
together or false together. When the prejacent lies between the meet and the join of
those alternatives, as `◇(p ∨ q)` lies between `◇p ∧ ◇q` and `◇p ∨ ◇q`, homogeneity makes it true
where all of them are and false where none is.

The entry Bassi, Del Pinal and Sauerland print for `pex` has the truth conditions of `pex^{IE}`
and is false exactly where the prejacent is false, so that it contributes nothing to the falsity
conditions of its prejacent. It extends `pex^{IE}`, and the two coincide when the relevant
excludable alternatives entail the prejacent.

## Main definitions

* `pexIE`: the operator that asserts the prejacent and presupposes that the relevant innocently
  excludable alternatives are false.
* `pexII`: the operator of Del Pinal, Bassi and Sauerland, `pexIE` with a further presupposition
  of homogeneity.
* `pexKleene`: the entry of Bassi, Del Pinal and Sauerland, the Strong Kleene conjunction of the
  prejacent with the presupposition.

## Main results

* `pexII_eq_restrict`: `pex^{IE+II}` is `pex^{IE}` restricted to the worlds where the relevant
  includable alternatives are homogeneous.
* `pexII_eq_true_iff_forall_mem`, `pexII_eq_false_iff_forall_notMem`: a prejacent between
  the meet and the join of its relevant includable alternatives is true together with all of them
  and false together with all of them.
* `pexKleene_eq_of_pexIE_ne_undefined`, `pexIE_eq_pexKleene`: the Strong Kleene entry extends
  `pex^{IE}`, and equals it when the relevant excludable alternatives entail the prejacent.
* `pexKleene_eq_true_iff_mem_exhIE`, `pexKleene_nonneg_iff`: the Strong Kleene entry is
  designated at K3 exactly where the exhaustified prejacent is true and at LP exactly where the
  prejacent is.

## Implementation notes

Bassi, Del Pinal and Sauerland give the Strong Kleene entry as their (14) and set aside, in
footnote 15, the entry that is false only where the presupposition holds, since the contribution
of `pex` to the falsity conditions of its prejacent must be vacuous for their embedded cases. The
later literature writes `pex^{IE}` for both. The set-aside entry is the one Crnič gives for the
`exh` that accompanies *only*, and it is the form in which Del Pinal, Bassi and Sauerland state
`pex^{IE+II}`, as an assertion and a presupposition: their negative free choice under negation,
`¬pex^{IE+II}[□(T ∧ B)]` (their (20)), has the presupposition `□T ↔ □B` project from under
negation although `□T` and `□B` are weaker than the prejacent. `pexIE` is that entry, and `pexII`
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

/-! ### The Strong Kleene entry -/

open Classical in
/-- The Strong Kleene entry for `pex` ([bassi-delpinal-sauerland-2021], (14)) is true where the
prejacent is true and the relevant innocently excludable alternatives are false, and false
exactly where the prejacent is false: the Strong Kleene conjunction of the prejacent with the
presupposition. -/
noncomputable def pexKleene (ALT : Set (Set World)) (φ : Set World) (Rc : Set (Set World)) :
    World → Trivalent := fun w ↦
  Trivalent.ofProp (w ∈ φ) ⊓ (Trivalent.ofProp (w ∈ excludesIE ALT φ Rc) ⊔ .undefined)

section PexKleene

variable {ALT : Set (Set World)} {φ : Set World} {Rc : Set (Set World)} {w : World}

theorem pexKleene_eq_true_iff : pexKleene ALT φ Rc w = .true ↔ w ∈ φ ∧ w ∈ excludesIE ALT φ Rc := by
  simp [pexKleene]

theorem pexKleene_eq_false_iff : pexKleene ALT φ Rc w = .false ↔ w ∉ φ := by
  simp [pexKleene]

/-- With every alternative relevant, the entry is true exactly where the exhaustified prejacent
is. -/
theorem pexKleene_eq_true_iff_mem_exhIE (h : ALT ⊆ Rc) :
    pexKleene ALT φ Rc w = .true ↔ w ∈ exhᴵᴱ ALT φ :=
  pexKleene_eq_true_iff.trans <| and_congr_right fun _ ↦
    forall₂_congr fun _ hψ ↦ ⟨fun H ↦ H (h hψ.1), fun H _ ↦ H⟩

/-- The Strong Kleene entry is not false exactly where its prejacent is true. -/
theorem pexKleene_nonneg_iff : .undefined ≤ pexKleene ALT φ Rc w ↔ w ∈ φ := by
  rw [Trivalent.undefined_le_iff_ne_false, Ne, pexKleene_eq_false_iff, not_not]

end PexKleene

/-! ### `pex^{IE}` -/

open Classical in
/-- `pex^{IE}` asserts the prejacent and presupposes that the innocently excludable alternatives
in the relevance set `Rc` are false ([crnic-2024]). -/
noncomputable def pexIE (ALT : Set (Set World)) (φ : Set World) (Rc : Set (Set World)) :
    World → Trivalent :=
  Trivalent.condEvent (· ∈ excludesIE ALT φ Rc) (· ∈ φ)

@[inherit_doc] scoped notation "pexᴵᴱ" => pexIE

section PexIE

variable {ALT : Set (Set World)} {φ : Set World} {Rc : Set (Set World)} {w : World}

@[simp] theorem pexIE_ne_undefined_iff :
    pexIE ALT φ Rc w ≠ .undefined ↔ w ∈ excludesIE ALT φ Rc := by
  simp [pexIE]

@[simp] theorem pexIE_eq_true_iff :
    pexIE ALT φ Rc w = .true ↔ w ∈ excludesIE ALT φ Rc ∧ w ∈ φ := by
  simp [pexIE]

@[simp] theorem pexIE_eq_false_iff :
    pexIE ALT φ Rc w = .false ↔ w ∈ excludesIE ALT φ Rc ∧ w ∉ φ := by
  simp [pexIE]

theorem posExt_pexIE :
    Trivalent.posExt (pexIE ALT φ Rc) = Trivalent.posExt (pexKleene ALT φ Rc) := by
  ext w
  simp [pexKleene_eq_true_iff, and_comm]

/-- The Strong Kleene entry has the value of `pex^{IE}` wherever `pex^{IE}` is defined. -/
theorem pexKleene_eq_of_pexIE_ne_undefined (h : pexIE ALT φ Rc w ≠ .undefined) :
    pexKleene ALT φ Rc w = pexIE ALT φ Rc w := by
  rw [pexIE_ne_undefined_iff] at h
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [pexKleene_eq_true_iff, pexIE_eq_true_iff, and_comm]
  · rw [pexKleene_eq_false_iff, pexIE_eq_false_iff, and_iff_right h]

/-- `pex^{IE}` is the Strong Kleene entry when the relevant excludable alternatives entail the
prejacent: where the prejacent is false, so are they. -/
theorem pexIE_eq_pexKleene (hIE : ∀ ψ, ψ ∈ IE ALT φ → ψ ∈ Rc → ψ ⊆ φ) :
    pexIE ALT φ Rc = pexKleene ALT φ Rc := by
  funext w
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [pexIE_eq_true_iff, pexKleene_eq_true_iff, and_comm]
  · rw [pexIE_eq_false_iff, pexKleene_eq_false_iff, and_iff_right_iff_imp]
    exact fun hw ψ hψ hR hwψ ↦ hw (hIE ψ hψ hR hwψ)

end PexIE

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
/-- `pex^{IE+II}` is `pex^{IE}` restricted to the worlds where the relevant
includable alternatives other than the prejacent are homogeneous. -/
theorem pexII_eq_restrict :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = Trivalent.restrict
      (fun w ↦ Homogeneous {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} w) (pexIE ALT φ Rc) := by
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

/-- Without relevant includable alternatives, `pex^{IE+II}` is `pex^{IE}`. -/
theorem pexII_eq_pexIE (h : {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} = ∅) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = pexIE ALT φ Rc := by
  funext w
  refine Trivalent.eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [pexII_eq_true_iff, pexII_eq_false_iff, pexII_ne_undefined_iff_of_inter_eq_empty h]

/-- Without relevant includable alternatives, `pex^{IE+II}` is the Strong Kleene entry when the
relevant excludable alternatives entail the prejacent. -/
theorem pexII_eq_pexKleene (h : {a ∈ Rc | a ∈ II ALT φ ∧ a ≠ φ} = ∅)
    (hIE : ∀ ψ, ψ ∈ IE ALT φ → ψ ∈ Rc → ψ ⊆ φ) :
    pexᴵᴱ⁺ᴵᴵ ALT φ Rc = pexKleene ALT φ Rc :=
  (pexII_eq_pexIE h).trans (pexIE_eq_pexKleene hIE)

end Exhaustification
