module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Logic.Trivalent.Supervaluation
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

## Main definitions

* `pexIE`: the operator that asserts the prejacent and presupposes that the relevant innocently
  excludable alternatives are false.
* `pexII`: the operator of Del Pinal, Bassi and Sauerland, with the further presupposition of
  homogeneity.

## Main results

* `pexII_eq_true_iff_forall_mem`, `pexII_eq_false_iff_forall_notMem`: a prejacent between
  the meet and the join of its relevant includable alternatives is true together with all of them
  and false together with all of them.

## Implementation notes

Both operators are conditional events: the prejacent given the presupposition. Bassi, Del Pinal
and Sauerland print a different entry for `pex`, true where the prejacent and the presupposition
hold and false exactly where the prejacent is false, so that `pex` contributes nothing to the
falsity conditions of its prejacent; they set the conditional event aside in a footnote. With
every alternative relevant that entry is the predicate of the interval from the exhaustified
prejacent to the prejacent, `Trivalent.ofIcc`, and is stated in that form where it is used. The
conditional event is the entry Crnič gives for the `exh` that accompanies *only*, and the form in
which Del Pinal, Bassi and Sauerland state `pex^{IE+II}`, as an assertion and a presupposition:
their negative free choice under negation, `¬pex^{IE+II}[□(T ∧ B)]`, has the presupposition
`□T ↔ □B` project from under negation although `□T` and `□B` are weaker than the prejacent.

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

end Exhaustification
