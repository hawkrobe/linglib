module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Union

/-!
# Neighborhoods

A neighborhood is the local environment a postsyntactic rule inspects: the features of a focus
terminal and of the terminals near it. We take it to be the finite set of positioned features
`(i, f)`, the feature `f` on the terminal at offset `i` from the focus. Vocabulary Items and
Impoverishment rules are stated over the same neighborhoods, and the Subset Principle's inclusion
of a site in a neighborhood is the inclusion of finite sets.

## Main definitions

* `DistributedMorphology.Neighborhood`: a finite set of positioned features.
* `DistributedMorphology.Neighborhood.ofBundle`: the features of one terminal, at an offset.
* `DistributedMorphology.Neighborhood.focus`: the part of a neighborhood on the focus terminal.
* `DistributedMorphology.Neighborhood.around`, `DistributedMorphology.Neighborhood.along`: the
  neighborhood of a position of a string of terminals, and the neighborhood of each position.

## Main results

* `DistributedMorphology.Neighborhood.mem_around_sub`: terminal `k` of a string stands at offset
  `k - i` from position `i`.

## Implementation notes

Offsets are integers: `0` is the focus, negative offsets lie to the left (toward the root) and
positive ones to the right (toward the clause). A list of terminals with a marked focus presents a
neighborhood, but two lists that differ in empty terminals past either end present the same one,
so inclusion on lists is a preorder only. On finite sets of positioned features it is the partial
order of `Finset`, a Vocabulary Item's site is a neighborhood, and the neighborhoods an item
applies in are the principal upper set of its site.

## References

* [M. Halle and A. Marantz, *Distributed Morphology and the pieces of
  inflection*][halle-marantz-1993]
* [M. Halle, *Distributed Morphology: Impoverishment and Fission*][halle-1997]
* [D. Embick, *Localism versus Globalism in Morphology and Phonology*][embick-2010]
* [K. Arregi and A. Nevins, *Morphotactics*][arregi-nevins-2012]
-/

@[expose] public section

namespace DistributedMorphology

/-- A neighborhood is the local context a postsyntactic rule may inspect, the finite set of
pairs `(i, f)` of a feature `f` and the offset `i` from the focus of the terminal that bears it.
A condition that only inspects offset `0` is paradigmatic; one that reads other offsets is
syntagmatic. -/
abbrev Neighborhood (F : Type*) := Finset (ℤ × F)

namespace Neighborhood

variable {F : Type*} {n : Neighborhood F} {fs : Finset F} {i : ℤ} {x : ℤ × F}

/-- The neighborhood bearing the features `fs` on the terminal at offset `i`. -/
def ofBundle (i : ℤ) (fs : Finset F) : Neighborhood F := fs.map (.sectR i F)

@[simp] theorem mem_ofBundle : x ∈ ofBundle i fs ↔ x.1 = i ∧ x.2 ∈ fs := by
  obtain ⟨j, f⟩ := x
  simp [ofBundle, eq_comm, and_comm]

@[simp] theorem ofBundle_empty : ofBundle i (∅ : Finset F) = ∅ := rfl

/-- A bundle at an offset is included in a neighborhood exactly when the neighborhood bears each
of its features there. -/
@[simp] theorem ofBundle_subset_iff : ofBundle i fs ⊆ n ↔ ∀ f ∈ fs, (i, f) ∈ n := by
  simp [ofBundle, Finset.subset_iff]

/-- The part of a neighborhood on the focus terminal. -/
def focus (n : Neighborhood F) : Neighborhood F := n.filter (·.1 = 0)

@[simp] theorem mem_focus : x ∈ n.focus ↔ x ∈ n ∧ x.1 = 0 := Finset.mem_filter

theorem focus_subset (n : Neighborhood F) : n.focus ⊆ n := Finset.filter_subset _ _

@[simp] theorem focus_ofBundle_zero : (ofBundle 0 fs).focus = ofBundle 0 fs := by
  ext; simp +contextual

/-! ### Neighborhoods of a string -/

section String

variable [DecidableEq F] (d : List (Finset F)) (p : ℕ)

/-- `around d p` is the neighborhood of position `p` of the string of terminals `d`, in which
terminal `k` stands at offset `k - p`. -/
def around : Neighborhood F :=
  (Finset.range d.length).biUnion fun k ↦ ofBundle ((k : ℤ) - p) (d.getD k ∅)

variable {d p}

theorem mem_around {o : ℤ} {f : F} :
    (o, f) ∈ around d p ↔ ∃ k : ℕ, (k : ℤ) = p + o ∧ f ∈ d.getD k ∅ := by
  simp only [around, Finset.mem_biUnion, Finset.mem_range, mem_ofBundle]
  refine ⟨fun ⟨k, _, hk, hf⟩ ↦ ⟨k, by omega, hf⟩, fun ⟨k, hk, hf⟩ ↦ ⟨k, ?_, by omega, hf⟩⟩
  by_contra h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h)] at hf

/-- Terminal `k` of a string stands at offset `k - p` from position `p`. -/
theorem mem_around_sub {k : ℕ} {f : F} : ((k : ℤ) - p, f) ∈ around d p ↔ f ∈ d.getD k ∅ := by
  rw [mem_around]
  exact ⟨fun ⟨j, hj, hf⟩ ↦ by rwa [show k = j by omega], fun hf ↦ ⟨k, by omega, hf⟩⟩

@[simp] theorem mem_around_zero {f : F} : (0, f) ∈ around d p ↔ f ∈ d.getD p ∅ := by
  simpa using mem_around_sub (d := d) (p := p) (k := p) (f := f)

variable (d) in
/-- The neighborhood of each position of the string `d`, in order. -/
def along : List (Neighborhood F) := (List.range d.length).map (around d)

@[simp] theorem length_along : (along d).length = d.length := by simp [along]

@[simp] theorem getElem_along {k : ℕ} (h : k < (along d).length) :
    (along d)[k] = around d k := by
  simp [along]

end String

end Neighborhood

end DistributedMorphology
