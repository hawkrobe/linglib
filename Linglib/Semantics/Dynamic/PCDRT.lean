module

public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Core.Data.Part
public import Linglib.Semantics.Quantifier.Defs
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fin.VecNotation

/-!
# Plural CDRT

Compositional DRT over plural information states ([van-den-berg-1996], [brasoveanu-2007],
[brasoveanu-2010]). An information state `I` is a set of CDRT states, a matrix whose rows are
assignments and whose columns are drefs. A register holds an individual or the dummy ★, which is
`⊥` in `Part E`. The values of a dref `u` are the individuals it holds in some row of `I`,
and the dependency between `u` and `v` is the set of pairs of their values in one row,
so a column stores a set and the rows store how the sets are related.

Every CDRT update lifts to plural states cumulatively: each input row has a successor among the
output rows and each output row a predecessor among the input rows. Dref introduction `[u]` is
the lift of random assignment. An atomic condition holds distributively of the rows where its
drefs have values, and requires that there be one. Structured inclusion `u' ⋐ u` says that in every
row `u'` has `u`'s value or ★, so the subset keeps only dependencies of the superset.

Quantification is decomposed into three parts. Maximization `max^u(D)` introduces `u`, updates
with `D`, and keeps the outputs whose rows valuing `u` are maximal. Distributivity updates the cell
`{i ∈ I | val u i = x}` of each value `x` separately; the operator `_u(D)` requires `u` to have a
value, and `⟨u⟩(D)` is the identity where it has none. The generalized determiner maximizes the
restrictor into `u` and the nuclear scope into a structured subset `u'` of `u`, each under `⟨·⟩`,
and tests a static determiner on the two sets of values. Maximization keeps local maxima, so it
may have several outputs, but when the updates leave `u` and `u'` in place all of them store the
same two sets.

## Main results

* `PCDRT.distrib_test_atom_self`: distributivity over a dref's own atomic condition is redundant.
* `PCDRT.value_eq_of_mem_max_distribOrId`: after `max^u(⟨u⟩(D))` the values of `u` are the
  individuals `x` for which some non-empty set of input rows, with `u` set to `x`, has an output
  under `D`.
* `PCDRT.value_eq_of_mem_maxSub_distribOrId`: after `max^{u'⊑u}(⟨u'⟩(D))` the values of `u'` are
  the values `x` of `u` whose whole cell, with `u'` set to `x`, has an output under `D`.
* `PCDRT.mem_maxSub_distribOrId_of_forall_cell`: an output of `max^{u'⊑u}(⟨u'⟩(D))` is glued from
  one output of `D` for each cell that has one, each not properly included in another.
* `PCDRT.mem_determiner_iff_inter`: the generalized determiner of `q` is that of the conservative
  determiner `fun A B ↦ q A (A ∩ B)`.
* `PCDRT.mem_determiner_iff`: on a non-empty restrictor, and for a static determiner false of an
  empty nuclear scope, `⟨·⟩` can be replaced by `_·` in the generalized determiner.
* `PCDRT.not_mem_max_comp_maxSub_distrib`: with `_·` in place of `⟨·⟩`, a determiner that relates
  only disjoint sets has no output.

## Implementation notes

[brasoveanu-2010]'s states are total assignments into the individuals and ★, while
[van-den-berg-1996]'s are partial. Here a state is a register structure with contents in `Part E`
and ★ is the undefined value.

## References

* [M. H. van den Berg, *Some aspects of the internal structure of discourse: the dynamics of
  nominal anaphora* (1996)][van-den-berg-1996]
* [A. Brasoveanu, *Structured nominal and modal reference* (2007)][brasoveanu-2007]
* [A. Brasoveanu, *Decomposing modal quantification* (2010)][brasoveanu-2010]
* [S. Beck and U. Sauerland, *Cumulation is needed: A reply to Winter (2000)*
  (2000)][beck-sauerland-2000]
-/

@[expose] public section

namespace PCDRT

open DynamicSemantics Update SetRel RegisterStructure

section

variable {R S E ι : Type*} [RegisterStructure R S (Part E)] {u u' v : R} {w : ι → R}
  {I J K : Set S} {D D' : Update (Set S)} {C : Condition (Set S)} {x : E}

/-! ### Values and dependencies -/

/-- The values of `u` in `I`, `uI` ([brasoveanu-2010] (16), (38)); ★ is no value. -/
def value (u : R) (I : Set S) : Set E := {x | ∃ i ∈ I, val u i = .some x}

/-- The dependency between `u` and `v` that `I` stores is the set of pairs of their values in a
row. -/
def dep (u v : R) (I : Set S) : SetRel E E :=
  {p | ∃ i ∈ I, val u i = .some p.1 ∧ val v i = .some p.2}

/-- The tuples of values that the drefs `w` take together in a row of `I`; a row where some `wₖ`
is no individual contributes none, so these are read off the substate `I_{u₁≠★,…,uₙ≠★}` ((33)). -/
def tuples (w : ι → R) (I : Set S) : Set (ι → E) :=
  {y | ∃ i ∈ I, ∀ k, val (w k) i = .some (y k)}

@[simp] theorem mem_value : x ∈ value u I ↔ ∃ i ∈ I, val u i = .some x := Iff.rfl

@[simp] theorem mem_tuples {y : ι → E} :
    y ∈ tuples w I ↔ ∃ i ∈ I, ∀ k, val (w k) i = .some (y k) :=
  Iff.rfl

theorem value_singleton_of_eq {i : S} (h : val u i = .some x) : value u {i} = {x} := by
  ext y
  simp [h, eq_comm]

theorem dep_singleton_of_eq {i : S} {x y : E} (hu : val u i = .some x) (hv : val v i = .some y) :
    dep u v {i} = {(x, y)} := by
  ext ⟨a, b⟩
  simp [dep, hu, hv, eq_comm]

theorem fst_mem_value_of_mem_dep {p : E × E} (h : p ∈ dep u v I) : p.1 ∈ value u I :=
  let ⟨i, hi, hu, _⟩ := h; ⟨i, hi, hu⟩

theorem snd_mem_value_of_mem_dep {p : E × E} (h : p ∈ dep u v I) : p.2 ∈ value v I :=
  let ⟨i, hi, _, hv⟩ := h; ⟨i, hi, hv⟩

theorem value_mono (h : I ⊆ J) : value u I ⊆ value u J :=
  fun _ ⟨i, hi, hx⟩ ↦ ⟨i, h hi, hx⟩

theorem value_union : value u (I ∪ J) = value u I ∪ value u J := by
  ext; simp [or_and_right, exists_or]

theorem value_eq_singleton (hI : I.Nonempty) (h : ∀ i ∈ I, val u i = .some x) :
    value u I = {x} := by
  ext y
  refine ⟨fun ⟨i, hi, hy⟩ ↦ Part.some_inj.1 (hy.symm.trans (h i hi)), ?_⟩
  rintro rfl
  exact let ⟨i, hi⟩ := hI; ⟨i, hi, h i hi⟩

theorem dep_mono (h : I ⊆ J) : dep u v I ⊆ dep u v J :=
  fun _ ⟨i, hi, hu, hv⟩ ↦ ⟨i, h hi, hu, hv⟩

@[simp] theorem tuples_union (w : ι → R) (I J : Set S) :
    tuples w (I ∪ J) = tuples w I ∪ tuples w J := by
  ext
  simp [or_and_right, exists_or]

theorem tuples_singleton_of_eq {i : S} {y : ι → E} (h : ∀ k, val (w k) i = .some (y k)) :
    tuples w {i} = {y} := by
  ext z; simp [h, funext_iff, eq_comm]

theorem tuples_vec1 (u : R) (I : Set S) : tuples ![u] I = (fun x ↦ ![x]) '' value u I := by
  ext y; simp [funext_iff]

theorem tuples_vec2 (u v : R) (I : Set S) :
    tuples ![u, v] I = (fun p ↦ ![p.1, p.2]) '' dep u v I := by
  ext y; simp [funext_iff, Fin.forall_fin_two, dep]

/-! ### Dref introduction and conditions -/

/-- Dref introduction `[u]` ([brasoveanu-2010] (18)): the cumulative lift of CDRT's random
assignment. -/
def intro (u : R) : Update (Set S) := cumul (randomAssign u)

theorem singleton_mem_intro (i : S) (u : R) (e : Part E) :
    {i} ~[intro u] {extend i u e} :=
  ⟨fun _ hi ↦ ⟨_, rfl, e, by rw [hi]⟩, fun _ hj ↦ ⟨i, rfl, e, by rw [hj]⟩⟩

/-- The atomic condition `P{u₁, …, uₙ}` ((30), (32), (34)) holds when some row values every `wₖ`
and the values in every such row satisfy `P`. -/
def atom (P : (ι → E) → Prop) (w : ι → R) : Condition (Set S) :=
  {I | (tuples w I).Nonempty ∧ ∀ y ∈ tuples w I, P y}

@[simp] theorem mem_atom {P : (ι → E) → Prop} :
    I ∈ atom P w ↔ (tuples w I).Nonempty ∧ ∀ y ∈ tuples w I, P y :=
  Iff.rfl

theorem supClosed_atom (P : (ι → E) → Prop) (w : ι → R) : SupClosed (atom P w : Set (Set S)) :=
  fun _ ⟨hI, hP⟩ _ ⟨_, hQ⟩ ↦ ⟨by simpa using Or.inl hI,
    by simpa using fun y h ↦ h.elim (hP y) (hQ y)⟩

theorem singleton_mem_atom_iff {P : (ι → E) → Prop} {i : S} {y : ι → E}
    (h : ∀ k, val (w k) i = .some (y k)) : {i} ∈ atom P w ↔ P y := by
  simp [tuples_singleton_of_eq h]

theorem mem_atom_vec1 {P : (Fin 1 → E) → Prop} :
    I ∈ atom P ![u] ↔ (value u I).Nonempty ∧ ∀ x ∈ value u I, P ![x] := by
  simp only [mem_atom, tuples_vec1, Set.image_nonempty, Set.forall_mem_image]

theorem mem_atom_vec2 {P : (Fin 2 → E) → Prop} :
    I ∈ atom P ![u, v] ↔ (dep u v I).Nonempty ∧ ∀ p ∈ dep u v I, P ![p.1, p.2] := by
  simp only [mem_atom, tuples_vec2, Set.image_nonempty, Set.forall_mem_image]

/-- Singular number `sing(u)` ((39)) holds when `u` has exactly one value. -/
def sing (u : R) : Condition (Set S) := {I | ∃ x, value u I = {x}}

/-- The determiner condition `DET{u, u'}` ((76)): the static determiner `q` relates the values of
`u` and `u'`. -/
def det (q : Quantifier.Det E) (u u' : R) : Condition (Set S) :=
  {I | q (value u I) (value u' I)}

@[simp] theorem mem_det {q : Quantifier.Det E} :
    I ∈ det q u u' ↔ q (value u I) (value u' I) :=
  Iff.rfl

/-! ### Preservation -/

/-- An update preserves the drefs `w` when its inputs and outputs have the same columns for
them: the rows of the two states, restricted to `w`, are the same set. -/
def Preserves (w : ι → R) (D : Update (Set S)) : Prop :=
  Fixes (fun I ↦ (fun i k ↦ val (w k) i) '' I) D

theorem Preserves.image_eq (h : Preserves w D) (hIJ : I ~[D] J) :
    (fun i k ↦ val (w k) i) '' I = (fun i k ↦ val (w k) i) '' J :=
  h hIJ

theorem Preserves.exists_of_mem (h : Preserves w D) (hIJ : I ~[D] J) {j : S} (hj : j ∈ J) :
    ∃ i ∈ I, ∀ k, val (w k) i = val (w k) j :=
  let ⟨i, hi, hij⟩ := (h.image_eq hIJ ▸ Set.mem_image_of_mem _ hj : _ ∈ _ '' I)
  ⟨i, hi, congrFun hij⟩

theorem Preserves.value_eq (h : Preserves ![v] D) (hIJ : I ~[D] J) : value v J = value v I := by
  ext x
  simpa [funext_iff] using (Set.ext_iff.1 (h.image_eq hIJ) ![.some x]).symm

theorem Preserves.comp (h₁ : Preserves w D) (h₂ : Preserves w D') : Preserves w (D ○ D') :=
  Fixes.comp h₁ h₂

theorem preserves_test (w : ι → R) (C : Condition (Set S)) : Preserves w (test C) :=
  fixes_test _ C

theorem preserves_cumul {D : Update S} (h : ∀ k, Fixes (val (w k)) D) :
    Preserves w (cumul D) :=
  (fixes_pi_iff.2 h).cumul

theorem preserves_intro (h : ∀ k, w k ≠ u) : Preserves w (intro u : Update (Set S)) :=
  preserves_cumul fun k ↦ fixes_randomAssign_of_ne (h k)

theorem value_intro_of_ne (h : v ≠ u) (hIJ : I ~[intro u] J) : value v J = value v I :=
  (preserves_intro (w := ![v]) (Fin.forall_fin_one.2 h)).value_eq hIJ

/-! ### Cells and the dummy ★ -/

/-- The rows of `I` where `u` holds `e`, `I_{u=e}` ((71)); at `e = ★` the rows where `u` has no
value. -/
def cell (u : R) (e : Part E) (I : Set S) : Set S := {i ∈ I | val u i = e}

/-- The rows of `I` where `u` has a value, the non-dummy substate `I_{u≠★}` ((29)). -/
def nonDummy (u : R) (I : Set S) : Set S := {i ∈ I | (val u i).Dom}

@[simp] theorem mem_cell {e : Part E} {i : S} : i ∈ cell u e I ↔ i ∈ I ∧ val u i = e := Iff.rfl

@[simp] theorem mem_nonDummy {i : S} : i ∈ nonDummy u I ↔ i ∈ I ∧ (val u i).Dom := Iff.rfl

theorem cell_some_eq_empty (h : x ∉ value u I) : cell u (.some x) I = ∅ :=
  Set.eq_empty_of_forall_notMem fun i hi ↦ h ⟨i, hi⟩

theorem eq_of_forall_cell_eq (h : ∀ e, cell u e I = cell u e J) : I = J :=
  Set.ext fun i ↦ by simpa using Set.ext_iff.1 (h (val u i)) i

theorem cell_bot_union_biUnion_cell (u : R) (I : Set S) :
    cell u ⊥ I ∪ ⋃ x ∈ value u I, cell u (.some x) I = I := by
  ext i
  simp only [Set.mem_union, mem_cell, Set.mem_iUnion, mem_value, exists_prop]
  refine ⟨by rintro (⟨hi, -⟩ | ⟨x, -, hi, -⟩) <;> exact hi, fun hi ↦ ?_⟩
  rcases eq_or_ne (val u i) ⊥ with h | h
  · exact .inl ⟨hi, h⟩
  · obtain ⟨x, hx⟩ := Part.ne_bot_iff_exists.1 h
    exact .inr ⟨x, ⟨i, hi, hx⟩, hi, hx⟩

theorem value_cell (h : x ∈ value u I) : value u (cell u (.some x) I) = {x} :=
  let ⟨i, hi, hx⟩ := h
  value_eq_singleton ⟨i, hi, hx⟩ fun _ hj ↦ hj.2

theorem cell_union {e : Part E} : cell u e (I ∪ J) = cell u e I ∪ cell u e J := by
  ext; simp [or_and_right]

theorem cell_eq_self {e : Part E} (h : ∀ i ∈ I, val u i = e) : cell u e I = I :=
  Set.ext fun i ↦ ⟨And.left, fun hi ↦ ⟨hi, h i hi⟩⟩

theorem cell_eq_empty {e : Part E} (h : ∀ i ∈ I, val u i ≠ e) : cell u e I = ∅ :=
  Set.eq_empty_of_forall_notMem fun i hi ↦ h i hi.1 hi.2

theorem cell_bot_eq_self (h : value u I = ∅) : cell u ⊥ I = I :=
  cell_eq_self fun i hi ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := Part.ne_bot_iff_exists.1 hne
    exact Set.notMem_empty x (h ▸ ⟨i, hi, hx⟩)

@[simp] theorem value_nonDummy : value u (nonDummy u I) = value u I :=
  Set.ext fun _ ↦ ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, ⟨hi, h ▸ Part.some_dom _⟩, h⟩⟩

@[simp] theorem cell_some_nonDummy : cell u (.some x) (nonDummy u I) = cell u (.some x) I :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ Part.some_dom _⟩, h.2⟩⟩

theorem nonDummy_mono (h : I ⊆ J) : nonDummy u I ⊆ nonDummy u J :=
  fun _ hi ↦ ⟨h hi.1, hi.2⟩

theorem nonDummy_nonempty_iff : (nonDummy u I).Nonempty ↔ (value u I).Nonempty := by
  refine ⟨fun ⟨i, hi, hne⟩ ↦ ?_, fun ⟨x, i, hi, hx⟩ ↦ ⟨i, hi, hx ▸ Part.some_dom _⟩⟩
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hne
  exact ⟨x, i, hi, Part.eq_some_iff.2 hx⟩

theorem tuples_singleton_of_eq_bot {i : S} (k : ι) (h : val (w k) i = ⊥) :
    tuples w {i} = (∅ : Set (ι → E)) :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ by simp_all

/-- Where every row valuing `u` also values `v`, the values of `u` are the domain of the
dependency between them. -/
theorem dom_dep (h : ∀ i ∈ I, (val u i).Dom → (val v i).Dom) :
    (dep u v I).dom = value u I := by
  refine Set.ext fun x ↦ ⟨fun ⟨y, hp⟩ ↦ fst_mem_value_of_mem_dep hp, fun ⟨i, hi, hx⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 (h i hi (hx ▸ Part.some_dom _))
  exact ⟨y, i, hi, hx, Part.eq_some_iff.2 hy⟩

/-- Where every row valuing `v` also values `u`, the values of `v` are the codomain of the
dependency between them. -/
theorem cod_dep (h : ∀ i ∈ I, (val v i).Dom → (val u i).Dom) :
    (dep u v I).cod = value v I := by
  refine Set.ext fun y ↦ ⟨fun ⟨x, hp⟩ ↦ snd_mem_value_of_mem_dep hp, fun ⟨i, hi, hy⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (h i hi (hy ▸ Part.some_dom _))
  exact ⟨x, i, hi, Part.eq_some_iff.2 hx, hy⟩

/-! ### Structured inclusion -/

/-- Structured inclusion `u' ⋐ u` ((66)) holds when in every row `u'` has `u`'s value or ★. -/
def structSub (u' u : R) : Condition (Set S) :=
  {I | ∀ i ∈ I, val u' i = val u i ∨ val u' i = ⊥}

/-- Full structured inclusion `u' ⊑ u` ((68)) is structured inclusion that also keeps every row
in which `u` has one of `u'`'s values. -/
def structSubAll (u' u : R) : Condition (Set S) :=
  {I | I ∈ structSub u' u ∧ ∀ i ∈ I, ∀ x ∈ value u' I, val u i = .some x → val u' i = .some x}

/-- A structured subset keeps only the superset's dependencies (p. 465), since whatever `u'` is
paired with in a row, `u` is paired with there too. -/
theorem dep_subset_of_structSub (h : I ∈ structSub u' u) : dep u' v I ⊆ dep u v I := by
  rintro ⟨x, y⟩ ⟨i, hi, hx, hy⟩
  refine ⟨i, hi, ?_, hy⟩
  rcases h i hi with h' | h'
  · exact h' ▸ hx
  · simp [h'] at hx

theorem value_subset_of_structSub (h : I ∈ structSub u' u) : value u' I ⊆ value u I := by
  rintro x ⟨i, hi, hx⟩
  rcases h i hi with h' | h'
  · exact ⟨i, hi, h' ▸ hx⟩
  · simp [h'] at hx

/-- A fully structured subset keeps all of the superset's dependencies at its own values
(p. 466). -/
theorem dep_eq_of_structSubAll (h : I ∈ structSubAll u' u) :
    dep u' v I = {p ∈ dep u v I | p.1 ∈ value u' I} := by
  ext ⟨x, y⟩
  refine ⟨fun hp ↦ ⟨dep_subset_of_structSub h.1 hp, ?_⟩, ?_⟩
  · obtain ⟨i, hi, hx, -⟩ := hp
    exact ⟨i, hi, hx⟩
  · rintro ⟨⟨i, hi, hx, hy⟩, hxu'⟩
    exact ⟨i, hi, h.2 i hi x hxu' hx, hy⟩

/-! ### Distributivity -/

/-- Distributivity `dist_u(D)` ((72)): `u` keeps its values, and `D` relates the cell of each
value in the input to its cell in the output. -/
def dist (u : R) (D : Update (Set S)) : Update (Set S) :=
  {(I, J) | value u I = value u J ∧
    ∀ x ∈ value u I, cell u (.some x) I ~[D] cell u (.some x) J}

/-- The distributivity operator `_u(D)` ((74)): the rows where `u` is ★ pass unchanged, `u` has a
value, and `D` updates the rest distributively over `u`. -/
def distrib (u : R) (D : Update (Set S)) : Update (Set S) :=
  {(I, J) | cell u ⊥ I = cell u ⊥ J ∧ (value u I).Nonempty ∧
    nonDummy u I ~[dist u D] nonDummy u J}

theorem mem_distrib : I ~[distrib u D] J ↔ cell u ⊥ I = cell u ⊥ J ∧ (value u I).Nonempty ∧
    value u I = value u J ∧ ∀ x ∈ value u I, cell u (.some x) I ~[D] cell u (.some x) J := by
  simp only [distrib, dist, Set.mem_ofPred_eq, value_nonDummy, cell_some_nonDummy]

/-- Distributivity over a test tests every cell. -/
theorem distrib_test (u : R) (C : Condition (Set S)) :
    distrib u (test C) =
      test {I : Set S | (value u I).Nonempty ∧ ∀ x ∈ value u I, cell u (.some x) I ∈ C} := by
  ext ⟨I, J⟩
  simp only [mem_distrib, mem_test, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hbot, hne, hv, hc⟩
    obtain rfl : I = J := eq_of_forall_cell_eq (u := u) fun e ↦ by
      rcases e.eq_none_or_eq_some with rfl | ⟨x, rfl⟩
      · exact hbot
      · by_cases hx : x ∈ value u I
        · exact (hc x hx).1
        · rw [cell_some_eq_empty hx, cell_some_eq_empty (hv ▸ hx)]
    exact ⟨rfl, hne, fun x hx ↦ (hc x hx).2⟩
  · rintro ⟨rfl, hne, hc⟩
    exact ⟨rfl, hne, rfl, fun x hx ↦ ⟨rfl, hc x hx⟩⟩

/-- Distributivity over a dref's own atomic condition is redundant (p. 470): each cell holds one
value of the dref. -/
theorem distrib_test_atom_self (P : (Fin 1 → E) → Prop) (u : R) :
    distrib u (test (atom P ![u])) = test (atom P ![u] : Condition (Set S)) := by
  rw [distrib_test]
  congr 1
  ext I
  simp only [mem_atom_vec1, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  simp [value_cell hx]

/-- The distributivity operator `⟨u⟩(D)` ((75)): as `distrib u D` where `u` has a value, and the
identity on a state where it has none. -/
def distribOrId (u : R) (D : Update (Set S)) : Update (Set S) :=
  {(I, J) | cell u ⊥ I = cell u ⊥ J ∧ (value u I = ∅ → I = J) ∧
    ((value u I).Nonempty → nonDummy u I ~[dist u D] nonDummy u J)}

/-- `⟨u⟩(D)` is `_u(D)`, or the identity where `u` has no value. -/
theorem mem_distribOrId_iff :
    I ~[distribOrId u D] J ↔ I ~[distrib u D] J ∨ value u I = ∅ ∧ I = J := by
  rcases (value u I).eq_empty_or_nonempty with h | h
  · refine ⟨fun ⟨_, hIJ, _⟩ ↦ .inr ⟨h, hIJ h⟩, ?_⟩
    rintro (⟨-, hne, -⟩ | ⟨-, rfl⟩)
    · exact absurd h hne.ne_empty
    · exact ⟨rfl, fun _ ↦ rfl, fun hne ↦ absurd h hne.ne_empty⟩
  · refine ⟨fun ⟨hbot, _, hd⟩ ↦ .inl ⟨hbot, h, hd h⟩, ?_⟩
    rintro (⟨hbot, -, hd⟩ | ⟨h', -⟩)
    · exact ⟨hbot, fun h' ↦ absurd h' h.ne_empty, fun _ ↦ hd⟩
    · exact absurd h' h.ne_empty

theorem distrib_subset_distribOrId (u : R) (D : Update (Set S)) :
    distrib u D ⊆ distribOrId u D :=
  fun _ h ↦ mem_distribOrId_iff.2 (.inl h)

/-- `⟨u⟩(D)` is `_u(D)` without the requirement that `u` have a value: the rows where `u` is ★
pass unchanged, `u` keeps its values, and `D` updates the cell of each. -/
theorem mem_distribOrId : I ~[distribOrId u D] J ↔ cell u ⊥ I = cell u ⊥ J ∧
    value u I = value u J ∧ ∀ x ∈ value u I, cell u (.some x) I ~[D] cell u (.some x) J := by
  refine mem_distribOrId_iff.trans ⟨?_, fun ⟨hbot, hv, hc⟩ ↦ ?_⟩
  · rintro (h | ⟨h, rfl⟩)
    · exact ⟨(mem_distrib.1 h).1, (mem_distrib.1 h).2.2⟩
    · exact ⟨rfl, rfl, fun y hy ↦ absurd hy (by rw [h]; exact Set.notMem_empty y)⟩
  · rcases (value u I).eq_empty_or_nonempty with h | h
    · exact .inr ⟨h, by rw [← cell_bot_eq_self h, hbot, cell_bot_eq_self (hv ▸ h)]⟩
    · exact .inl (mem_distrib.2 ⟨hbot, h, hv, hc⟩)

/-- Rows without a value for `u` can be removed from both sides of `⟨u⟩(D)`. -/
theorem distribOrId_sdiff {T : Set S} (h : I ~[distribOrId u D] J)
    (hT : ∀ t ∈ T, val u t = ⊥) :
    (I \ T) ~[distribOrId u D] (J \ T) := by
  have hc (y : E) (N : Set S) : cell u (.some y) (N \ T) = cell u (.some y) N :=
    Set.ext fun i ↦ ⟨fun hi ↦ ⟨hi.1.1, hi.2⟩,
      fun hi ↦ ⟨⟨hi.1, fun hiT ↦ by simp [hT i hiT] at hi⟩, hi.2⟩⟩
  have hval (N : Set S) : value u (N \ T) = value u N :=
    Set.ext fun y ↦ ⟨fun ⟨i, hi, hy⟩ ↦ ⟨i, hi.1, hy⟩,
      fun ⟨i, hi, hy⟩ ↦ ⟨i, ⟨hi, fun hiT ↦ by simp [hT i hiT] at hy⟩, hy⟩⟩
  obtain ⟨hbot, hv, hcell⟩ := mem_distribOrId.1 h
  refine mem_distribOrId.2 ⟨?_, by rw [hval, hval, hv],
    fun y hy ↦ by rw [hc, hc]; exact hcell y (hval I ▸ hy)⟩
  ext i
  have := Set.ext_iff.1 hbot i
  simp only [mem_cell, Set.mem_sdiff] at this ⊢
  tauto

/-- A cell for a value that `u` does not yet have can be added to both sides of `⟨u⟩(D)`. -/
theorem distrib_union {C O : Set S} (h : I ~[distribOrId u D] J) (hx : x ∉ value u I)
    (hC : ∀ c ∈ C, val u c = .some x) (hO : ∀ o ∈ O, val u o = .some x)
    (hCne : C.Nonempty) (hOne : O.Nonempty) (hCO : C ~[D] O) :
    (I ∪ C) ~[distrib u D] (J ∪ O) := by
  obtain ⟨hbot, hv, hcell⟩ := mem_distribOrId.1 h
  have hxJ : x ∉ value u J := hv ▸ hx
  have hne (N : Set S) (hN : ∀ c ∈ N, val u c = .some x) {e : Part E} (he : e ≠ .some x) :
      cell u e N = ∅ := cell_eq_empty fun c hc h ↦ he (h ▸ hN c hc)
  refine mem_distrib.2 ⟨?_, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [cell_union, cell_union, hbot, hne C hC (by simp), hne O hO (by simp)]
  · exact ⟨x, by rw [value_union, value_eq_singleton hCne hC]; exact .inr rfl⟩
  · rw [value_union, value_union, hv, value_eq_singleton hCne hC, value_eq_singleton hOne hO]
  · rw [cell_union, cell_union]
    obtain rfl | hyx := eq_or_ne y x
    · rw [cell_some_eq_empty hx, cell_some_eq_empty hxJ, cell_eq_self hC, cell_eq_self hO]
      simpa using hCO
    · rw [hne C hC (by simpa using hyx), hne O hO (by simpa using hyx)]
      rw [value_union, value_eq_singleton hCne hC] at hy
      simpa using hcell y (hy.resolve_right hyx)

/-! ### Maximization -/

/-- Maximization `max^u(D)` ((69)): introduce `u` and update with `D`, keeping the outputs whose
non-dummy substate for `u` no other output's strictly contains. -/
def max (u : R) (D : Update (Set S)) : Update (Set S) := maxBy (nonDummy u) (intro u ○ D)

/-- Maximization of a fully structured subset `max^{u'⊑u}(D)` ((70)). -/
def maxSub (u' u : R) (D : Update (Set S)) : Update (Set S) :=
  max u' (test (structSubAll u' u) ○ D)

theorem mem_max : I ~[max u D] J ↔ MaximalFor (I ~[intro u ○ D] ·) (nonDummy u) J :=
  Iff.rfl

theorem max_subset (u : R) (D : Update (Set S)) : max u D ⊆ intro u ○ D :=
  maxBy_subset _ _

theorem mem_max_of_forall_subset (hJ : I ~[intro u ○ D] J)
    (h : ∀ K, I ~[intro u ○ D] K → nonDummy u K ⊆ nonDummy u J) : I ~[max u D] J :=
  mem_max.2 ⟨hJ, fun K hK _ ↦ h K hK⟩

/-- Adding outputs on which `u` has no value does not change maximization, where some output already
gives `u` a value. -/
theorem mem_max_iff_of_subset (hDD' : D ⊆ D')
    (h : ∀ K, I ~[intro u ○ D'] K → ¬I ~[intro u ○ D] K → nonDummy u K = ∅)
    (hne : ∃ K, I ~[intro u ○ D] K ∧ (nonDummy u K).Nonempty) :
    I ~[max u D'] J ↔ I ~[max u D] J := by
  have hsub : intro u ○ D ⊆ intro u ○ D' := comp_subset_comp_right hDD'
  obtain ⟨K₀, hK₀, hne₀⟩ := hne
  simp only [mem_max]
  constructor
  · intro hJ
    have hJD : I ~[intro u ○ D] J := by
      by_contra hJD
      have h₀ := h J hJ.prop hJD
      have := hJ.le_of_le (hsub hK₀) (by simp [h₀])
      rw [h₀, Set.subset_empty_iff] at this
      exact hne₀.ne_empty this
    exact ⟨hJD, fun K hK hle ↦ hJ.le_of_le (hsub hK) hle⟩
  · intro hJ
    refine ⟨hsub hJ.prop, fun K hK hle ↦ ?_⟩
    by_cases hKD : I ~[intro u ○ D] K
    · exact hJ.le_of_le hKD hle
    · simp [h K hK hKD]

/-- Maximization of a union-closed condition stores every individual that satisfies it (p. 466):
the non-dummy substate of a maximal output contains that of every output. -/
theorem nonDummy_subset_of_mem_max (hC : SupClosed C) (hJ : I ~[max u (test C)] J)
    (hK : I ~[intro u ○ test C] K) : nonDummy u K ⊆ nonDummy u J := by
  have hJ' := mem_max.1 hJ
  obtain ⟨hIJ, hJC⟩ := mem_comp_test.1 hJ'.prop
  obtain ⟨hIK, hKC⟩ := mem_comp_test.1 hK
  have hIJK : I ~[intro u ○ test C] (J ∪ K) := by
    refine mem_comp_test.2 ⟨?_, hC hJC hKC⟩
    have := Set.LiftRel.union hIJ hIK
    rwa [Set.union_self] at this
  exact fun k hk ↦ hJ'.le_of_le hIJK (nonDummy_mono Set.subset_union_left)
    (nonDummy_mono Set.subset_union_right hk)

/-- Maximization of a dref's own atomic condition pairs every input row with every individual
that satisfies it (p. 466): its outputs are the introductions of `u` whose non-dummy rows are
exactly those pairs. -/
theorem mem_max_test_atom_self_iff {P : (Fin 1 → E) → Prop} (hI : I.Nonempty) (hP : ∃ x, P ![x]) :
    I ~[max u (test (atom P ![u]))] J ↔
      I ~[intro u] J ∧
        nonDummy u J = Set.image2 (fun i x ↦ extend i u (.some x)) I {x | P ![x]} := by
  set W : Set S := Set.image2 (fun i x ↦ extend i u (.some x)) I {x | P ![x]}
  have hW : I ~[intro u ○ test (atom P ![u])] W := by
    obtain ⟨x₀, hx₀⟩ := hP
    refine mem_comp_test.2 ⟨⟨fun i hi ↦ ⟨_, ⟨i, hi, x₀, hx₀, rfl⟩, .some x₀, rfl⟩,
      fun _ ⟨i, hi, x, _, hj⟩ ↦ ⟨i, hi, .some x, hj.symm⟩⟩, mem_atom_vec1.2 ⟨?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ := hI
      exact ⟨x₀, _, ⟨i, hi, x₀, hx₀, rfl⟩, val_extend_self ..⟩
    · rintro x ⟨_, ⟨i, -, y, hy, rfl⟩, hx⟩
      rwa [← Part.some_inj.1 ((val_extend_self ..).symm.trans hx)]
  have hsub : ∀ K, I ~[intro u ○ test (atom P ![u])] K → nonDummy u K ⊆ W := by
    rintro K hK k ⟨hk, hne⟩
    obtain ⟨hIK, hKP⟩ := mem_comp_test.1 hK
    obtain ⟨i, hi, e, rfl⟩ := hIK.2 k hk
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hne
    rw [val_extend_self] at hx
    obtain rfl := Part.eq_some_iff.2 hx
    exact ⟨i, hi, x, (mem_atom_vec1.1 hKP).2 x ⟨_, hk, val_extend_self ..⟩, rfl⟩
  constructor
  · intro hJ
    have hJ' := mem_comp_test.1 (max_subset u _ hJ)
    refine ⟨hJ'.1, (hsub J (max_subset u _ hJ)).antisymm fun j hj ↦ ?_⟩
    have hne : (val u j).Dom := by
      obtain ⟨_, -, _, -, rfl⟩ := hj
      simp [val_extend_self]
    exact nonDummy_subset_of_mem_max (supClosed_atom _ _) hJ hW ⟨hj, hne⟩
  · rintro ⟨hIJ, hJW⟩
    refine mem_max_of_forall_subset (mem_comp_test.2 ⟨hIJ, ?_⟩) fun K hK ↦ hJW ▸ hsub K hK
    have hv : value u J = value u W := by rw [← value_nonDummy, hJW]
    rw [mem_atom_vec1, hv]
    exact mem_atom_vec1.1 (mem_comp_test.1 hW).2

/-! ### Copies -/

/-- The state where `u'` holds `u`'s value, or ★, in every row of `I`: the fully structured subset
of `u` that keeps all of its values. -/
def copy (u' u : R) (I : Set S) : Set S := (fun i ↦ extend i u' (val u i)) '' I

theorem mem_intro_copy (I : Set S) : I ~[intro u'] copy u' u I :=
  ⟨fun i hi ↦ ⟨_, ⟨i, hi, rfl⟩, _, rfl⟩, fun _ ⟨i, hi, hj⟩ ↦ ⟨i, hi, _, hj.symm⟩⟩

theorem value_copy_of_ne (hv : v ≠ u') (I : Set S) : value v (copy u' u I) = value v I := by
  ext x
  simp [copy, val_extend_of_ne _ _ _ _ hv]

theorem value_copy_self (I : Set S) : value u' (copy u' u I) = value u I := by
  ext x
  simp [copy, val_extend_self]

theorem cell_copy_self (I : Set S) (e : Part E) :
    cell u' e (copy u' u I) = copy u' u (cell u e I) := by
  ext j
  simp only [copy, mem_cell, Set.mem_image]
  grind [val_extend_self]

section Copy

variable (hu : u ≠ u')
include hu

theorem copy_mem_structSubAll (I : Set S) : copy u' u I ∈ structSubAll u' u := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨i, -, rfl⟩ <;> simp [val_extend_self, val_extend_of_ne _ _ _ _ hu]

/-- Maximization of a structured subset under a test is maximal at the copy, provided the copy
passes the test. -/
theorem mem_maxSub_test_copy (hC : copy u' u I ∈ C) :
    I ~[maxSub u' u (test C)] copy u' u I := by
  refine mem_max_of_forall_subset ⟨_, mem_intro_copy I,
    mem_test_comp.2 ⟨copy_mem_structSubAll hu I, rfl, hC⟩⟩ ?_
  rintro K ⟨K₀, hIK, hK⟩ k ⟨hk, hne⟩
  obtain ⟨⟨hK₀, -⟩, hK₀K⟩ := mem_test_comp.1 hK
  obtain ⟨rfl, -⟩ := hK₀K
  obtain ⟨i, hi, e, rfl⟩ := hIK.2 k hk
  refine ⟨⟨i, hi, ?_⟩, hne⟩
  rcases hK₀ _ hk with h | h
  · rw [val_extend_self, val_extend_of_ne _ _ _ _ hu] at h
    rw [h]
  · exact absurd hne (Part.eq_bot_iff_not_dom.1 h)

end Copy

/-- The generalized determiner `det^{u, u'⊑u}` ((77)): `u` stores the maximal restrictor set and
`u'` its maximal structured subset satisfying the nuclear scope, each updated under `⟨·⟩`, and the
static determiner `q` relates the two. -/
def determiner (q : Quantifier.Det E) (u u' : R) (P P' : R → Update (Set S)) : Update (Set S) :=
  max u (distribOrId u (P u)) ○ maxSub u' u (distribOrId u' (P' u')) ○ test (det q u u')

theorem Preserves.max (h : ∀ k, w k ≠ u) (hD : Preserves w D) : Preserves w (max u D) :=
  ((preserves_intro h).comp hD).maxBy

theorem Preserves.maxSub (h : ∀ k, w k ≠ u') (hD : Preserves w D) :
    Preserves w (maxSub u' u D) :=
  ((preserves_test w _).comp hD).max h

theorem Preserves.distribOrId (hD : Preserves w D) : Preserves w (distribOrId u D) := by
  intro I J hIJ
  obtain ⟨hbot, hv, hc⟩ := mem_distribOrId.1 hIJ
  change (fun i k ↦ val (w k) i) '' I = (fun i k ↦ val (w k) i) '' J
  rw [← cell_bot_union_biUnion_cell u I, ← cell_bot_union_biUnion_cell u J, ← hbot, ← hv]
  simp only [Set.image_union, Set.image_iUnion]
  exact congrArg _ (Set.iUnion₂_congr fun x hx ↦ hD.image_eq (hc x hx))

theorem Preserves.distrib (hD : Preserves w D) : Preserves w (distrib u D) :=
  fun _ _ h ↦ hD.distribOrId (distrib_subset_distribOrId _ _ h)

theorem Preserves.mem_structSub (h : Preserves ![u', u] D) (hIJ : I ~[D] J)
    (hI : I ∈ structSub u' u) : J ∈ structSub u' u := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := h.exists_of_mem hIJ hj
  have h₀ : val u' i = val u' j := hij 0
  have h₁ : val u i = val u j := hij 1
  rw [← h₀, ← h₁]
  exact hI i hi

/-- The values that maximization of a structured subset stores are among the superset's, when the
update leaves both drefs in place. -/
theorem value_subset_of_mem_maxSub (hD : Preserves ![u', u] D) (h : I ~[maxSub u' u D] J) :
    value u' J ⊆ value u J := by
  obtain ⟨K, -, hKJ⟩ := max_subset _ _ h
  obtain ⟨hK, hKJ⟩ := mem_test_comp.1 hKJ
  exact value_subset_of_structSub (hD.mem_structSub hKJ hK.1)

/-- After a generalized determiner whose static determiner relates only disjoint sets, as `NO`
does, the nuclear scope dref has no value (p. 468). -/
theorem value_eq_empty_of_mem_determiner {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hq : ∀ A B, q A B → Disjoint A B) (hP' : Preserves ![u', u] (P' u'))
    (h : I ~[determiner q u u' P P'] J) : value u' J = ∅ := by
  obtain ⟨⟨K, -, hKJ⟩, hdet⟩ := mem_comp_test.1 h
  exact Set.eq_empty_of_forall_notMem fun x hx ↦ Set.disjoint_left.1 (hq _ _ hdet)
    (value_subset_of_mem_maxSub hP'.distribOrId hKJ hx) hx

/-- With the distributivity operators `_·` in place of `⟨·⟩`, a generalized determiner whose static
determiner relates only disjoint sets has no output (p. 468): `_u'` requires the nuclear scope
dref to have a value, and its values are among the restrictor's. -/
theorem not_mem_max_comp_maxSub_distrib {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hq : ∀ A B, q A B → Disjoint A B) (hP' : Preserves ![u', u] (P' u')) :
    ¬I ~[max u (distrib u (P u)) ○ maxSub u' u (distrib u' (P' u')) ○ test (det q u u')] J := by
  intro h
  obtain ⟨⟨K, -, hKJ⟩, hdet⟩ := mem_comp_test.1 h
  obtain ⟨L, -, hLJ⟩ := max_subset _ _ hKJ
  obtain ⟨-, hne, hv, -⟩ := mem_distrib.1 (mem_test_comp.1 hLJ).2
  obtain ⟨x, hx⟩ := hv ▸ hne
  exact Set.disjoint_left.1 (hq _ _ hdet) (value_subset_of_mem_maxSub hP'.distrib hKJ hx) hx

/-- An output of introducing `u` and updating under `⟨u⟩` that `_u` does not reach leaves `u`
without a value. -/
private theorem nonDummy_eq_empty_of_distribOrId {C : Condition (Set S)}
    (hK : I ~[intro u ○ (test C ○ distribOrId u D)] K)
    (hK' : ¬I ~[intro u ○ (test C ○ distrib u D)] K) : nonDummy u K = ∅ := by
  obtain ⟨L, hIL, M, ⟨rfl, hC⟩, hLK⟩ := hK
  rcases mem_distribOrId_iff.1 hLK with h | ⟨h, rfl⟩
  · exact absurd ⟨L, hIL, L, ⟨rfl, hC⟩, h⟩ hK'
  · exact Set.not_nonempty_iff_eq_empty.1 fun hne ↦
      (Set.nonempty_iff_ne_empty.1 (nonDummy_nonempty_iff.1 hne)) h

/-- Where `_u(D)` has an output after `u` is introduced, maximization over `⟨u⟩(D)` is
maximization over `_u(D)`. -/
theorem mem_max_distribOrId_iff (hI : ∃ K, I ~[intro u ○ distrib u D] K) :
    I ~[max u (distribOrId u D)] J ↔ I ~[max u (distrib u D)] J := by
  refine mem_max_iff_of_subset (distrib_subset_distribOrId _ _) (fun K hK hK' ↦ ?_) ?_
  · obtain ⟨L, hIL, hLK⟩ := hK
    rcases mem_distribOrId_iff.1 hLK with h | ⟨h, rfl⟩
    · exact absurd ⟨L, hIL, h⟩ hK'
    · exact Set.not_nonempty_iff_eq_empty.1 fun hne ↦
        (Set.nonempty_iff_ne_empty.1 (nonDummy_nonempty_iff.1 hne)) h
  · obtain ⟨K, L, hIL, hLK⟩ := hI
    obtain ⟨-, hne, hv, -⟩ := mem_distrib.1 hLK
    exact ⟨K, ⟨L, hIL, hLK⟩, nonDummy_nonempty_iff.2 (hv ▸ hne)⟩

/-- Where no structured subset of `u` satisfying `⟨u'⟩(D)` gives `u'` a value, maximization stores
★ for `u'` in every row. -/
theorem mem_maxSub_distribOrId_of_forall_value_eq_empty
    (h : ∀ L, I ~[intro u' ○ (test (structSubAll u' u) ○ distribOrId u' D)] L → value u' L = ∅) :
    I ~[maxSub u' u (distribOrId u' D)] (extend · u' ⊥) '' I := by
  have hv : value u' ((extend · u' ⊥) '' I : Set S) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨_, ⟨i, _, hj⟩, hx⟩ ↦ by
      rw [← hj, val_extend_self] at hx
      simp at hx
  have hI : I ~[intro u'] (extend · u' ⊥) '' I :=
    ⟨fun i hi ↦ ⟨_, ⟨i, hi, rfl⟩, ⊥, rfl⟩, fun _ ⟨i, hi, hj⟩ ↦ ⟨i, hi, ⊥, hj.symm⟩⟩
  refine mem_max_of_forall_subset ⟨_, hI,
    mem_test_comp.2 ⟨⟨?_, ?_⟩, mem_distribOrId_iff.2 (.inr ⟨hv, rfl⟩)⟩⟩ fun L hL ↦ ?_
  · rintro _ ⟨i, -, rfl⟩
    exact .inr (val_extend_self ..)
  · intro _ _ x hx
    simp [hv] at hx
  · rw [Set.not_nonempty_iff_eq_empty.1 (mt nonDummy_nonempty_iff.1 (by simp [h L hL]))]
    exact Set.empty_subset _

/-- On a non-empty restrictor, the distributivity operators `⟨·⟩` of the generalized determiner
(77) can be replaced by `_·` (p. 470) when the static determiner is false of an empty nuclear scope,
as `EVERY` is. -/
theorem mem_determiner_iff {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hq : ∀ A : Set E, A.Nonempty → ¬q A ∅) (huu' : u ≠ u')
    (hI : ∃ K, I ~[intro u ○ distrib u (P u)] K) :
    I ~[determiner q u u' P P'] J ↔
      I ~[max u (distrib u (P u)) ○ maxSub u' u (distrib u' (P' u')) ○ test (det q u u')] J := by
  have hres (K : Set S) := mem_max_distribOrId_iff (J := K) hI
  have hscope (K : Set S) (hK : (value u K).Nonempty) :
      K ~[maxSub u' u (distribOrId u' (P' u'))] J ∧ J ∈ det q u u' ↔
        K ~[maxSub u' u (distrib u' (P' u'))] J ∧ J ∈ det q u u' := by
    by_cases hex : ∃ K', K ~[intro u' ○ (test (structSubAll u' u) ○ distrib u' (P' u'))] K'
    · rw [maxSub, maxSub, mem_max_iff_of_subset
        (comp_subset_comp_right (distrib_subset_distribOrId _ _))
        (fun K' hK' hK'' ↦ nonDummy_eq_empty_of_distribOrId hK' hK'')]
      obtain ⟨K', L, hKL, M, ⟨rfl, hC⟩, hLK'⟩ := hex
      obtain ⟨-, hne, hv, -⟩ := mem_distrib.1 hLK'
      exact ⟨K', ⟨L, hKL, L, ⟨rfl, hC⟩, hLK'⟩, nonDummy_nonempty_iff.2 (hv ▸ hne)⟩
    · refine ⟨fun ⟨hJ, hdet⟩ ↦ absurd ?_ (hq (value u J) ?_), fun ⟨hJ, _⟩ ↦
        absurd ⟨J, max_subset _ _ hJ⟩ hex⟩
      all_goals obtain ⟨L, hKL, M, ⟨rfl, hC⟩, hLJ⟩ := max_subset _ _ hJ
      all_goals rcases mem_distribOrId_iff.1 hLJ with h | ⟨h, rfl⟩
      · exact absurd ⟨J, L, hKL, L, ⟨rfl, hC⟩, h⟩ hex
      · simpa [h] using hdet
      · exact absurd ⟨J, L, hKL, L, ⟨rfl, hC⟩, h⟩ hex
      · rwa [value_intro_of_ne huu' hKL]
  have hval (K : Set S) (hK : I ~[max u (distrib u (P u))] K) : (value u K).Nonempty := by
    obtain ⟨L, -, hLK⟩ := max_subset _ _ hK
    obtain ⟨-, hne, hv, -⟩ := mem_distrib.1 hLK
    exact hv ▸ hne
  simp only [determiner, mem_comp_test]
  constructor
  · rintro ⟨⟨K, hK, hKJ⟩, hdet⟩
    have hK' := (hres K).1 hK
    obtain ⟨hKJ', hdet'⟩ := (hscope K (hval K hK')).1 ⟨hKJ, hdet⟩
    exact ⟨⟨K, hK', hKJ'⟩, hdet'⟩
  · rintro ⟨⟨K, hK, hKJ⟩, hdet⟩
    obtain ⟨hKJ', hdet'⟩ := (hscope K (hval K hK)).2 ⟨hKJ, hdet⟩
    exact ⟨⟨K, (hres K).2 hK, hKJ'⟩, hdet'⟩

/-! ### The restrictor and nuclear scope sets

Maximization may have several outputs, but they store the same values. -/

/-- The restrictor set: the values of `u` after `max^u(⟨u⟩(D))` are the individuals `x` for which
some non-empty set of rows of the input, with `u` set to `x`, has an output under `D`. -/
theorem value_eq_of_mem_max_distribOrId (hD : Preserves ![u] D)
    (h : I ~[max u (distribOrId u D)] K) :
    value u K = {x | ∃ C ⊆ (extend · u (.some x)) '' I, C.Nonempty ∧ C ∈ D.dom} := by
  obtain ⟨L, hIL, hLK⟩ := max_subset _ _ h
  obtain ⟨-, hv, hcell⟩ := mem_distribOrId.1 hLK
  ext x
  constructor
  · intro hx
    have hxL : x ∈ value u L := hv ▸ hx
    refine ⟨cell u (.some x) L, ?_, let ⟨l, hl, hlx⟩ := hxL; ⟨l, hl, hlx⟩, _, hcell x hxL⟩
    rintro l ⟨hl, hlx⟩
    obtain ⟨i, hi, e, rfl⟩ := hIL.2 l hl
    rw [val_extend_self] at hlx
    exact ⟨i, hi, by rw [hlx]⟩
  · rintro ⟨C, hCI, hCne, O, hCO⟩
    by_contra hx
    have hC : ∀ c ∈ C, val u c = .some x := fun c hc ↦ by
      obtain ⟨i, -, rfl⟩ := hCI hc
      exact val_extend_self ..
    have hO : ∀ o ∈ O, val u o = .some x := fun o ho ↦ by
      obtain ⟨c, hc, hco⟩ := hD.exists_of_mem hCO ho
      exact (hco 0).symm.trans (hC c hc)
    have hOne : O.Nonempty := Set.image_nonempty.1 (hD.image_eq hCO ▸ hCne.image _)
    have hIL' : I ~[intro u] (L ∪ C) :=
      ⟨fun i hi ↦ let ⟨l, hl, h⟩ := hIL.1 i hi; ⟨l, .inl hl, h⟩,
        fun l hl ↦ hl.elim (hIL.2 l) fun hc ↦ let ⟨i, hi, hil⟩ := hCI hc; ⟨i, hi, _, hil.symm⟩⟩
    have hK' : I ~[intro u ○ distribOrId u D] (K ∪ O) :=
      ⟨_, hIL', distrib_subset_distribOrId _ _
        (distrib_union hLK (hv ▸ hx) hC hO hCne hOne hCO)⟩
    obtain ⟨o, ho⟩ := hOne
    have := (mem_max.1 h).le_of_le hK' (nonDummy_mono Set.subset_union_left)
      ⟨.inr ho, hO o ho ▸ Part.some_dom _⟩
    exact hx ⟨o, this.1, hO o ho⟩

/-- Under full structured inclusion the cell of a value of `u'` is the whole cell of that value
of `u`, with `u'` set to it. -/
theorem cell_eq_image_of_mem_structSubAll {M : Set S} (huu' : u ≠ u') (hKM : K ~[intro u'] M)
    (hss : M ∈ structSubAll u' u) (hx : x ∈ value u' M) :
    cell u' (.some x) M = (extend · u' (.some x)) '' cell u (.some x) K := by
  ext m
  constructor
  · rintro ⟨hm, hmx⟩
    obtain ⟨k, hk, e, rfl⟩ := hKM.2 m hm
    have hu := hss.1 _ hm
    rw [hmx, val_extend_of_ne _ _ _ _ huu'] at hu
    rw [val_extend_self] at hmx
    exact ⟨k, ⟨hk, (hu.resolve_right (by simp)).symm⟩, by rw [hmx]⟩
  · rintro ⟨k, ⟨hk, hkx⟩, rfl⟩
    obtain ⟨m, hm, e, rfl⟩ := hKM.1 k hk
    have := hss.2 _ hm x hx (by rw [val_extend_of_ne _ _ _ _ huu', hkx])
    rw [val_extend_self] at this
    exact ⟨this ▸ hm, val_extend_self ..⟩

/-- The nuclear scope set: the values of `u'` after `max^{u'⊑u}(⟨u'⟩(D))` are the values `x` of `u`
whose whole cell, with `u'` set to `x`, has an output under `D`. -/
theorem value_eq_of_mem_maxSub_distribOrId (huu' : u ≠ u') (hD : Preserves ![u', u] D)
    (h : K ~[maxSub u' u (distribOrId u' D)] J) :
    value u' J =
      {x ∈ value u K | (extend · u' (.some x)) '' cell u (.some x) K ∈ D.dom} := by
  obtain ⟨M, hKM, hMJ⟩ := max_subset _ _ h
  obtain ⟨hss, hMJ⟩ := mem_test_comp.1 hMJ
  obtain ⟨-, hv, hcell⟩ := mem_distribOrId.1 hMJ
  have hcopy {x : E} (hx : x ∈ value u' M) := cell_eq_image_of_mem_structSubAll huu' hKM hss hx
  ext x
  constructor
  · intro hx
    have hxM : x ∈ value u' M := hv ▸ hx
    refine ⟨?_, hcopy hxM ▸ ⟨_, hcell x hxM⟩⟩
    obtain ⟨m, hm, hmx⟩ := hxM
    have hm' : m ∈ cell u' (.some x) M := ⟨hm, hmx⟩
    rw [hcopy ⟨m, hm, hmx⟩] at hm'
    obtain ⟨k, ⟨hk, hkx⟩, -⟩ := hm'
    exact ⟨k, hk, hkx⟩
  · rintro ⟨hxK, O, hCO⟩
    by_contra hx
    have hxM : x ∉ value u' M := hv ▸ hx
    set C : Set S := (extend · u' (.some x)) '' cell u (.some x) K
    set T : Set S := {m ∈ M | val u m = .some x}
    have hT : ∀ t ∈ T, val u' t = ⊥ := fun t ht ↦
      (hss.1 t ht.1).resolve_left fun h ↦ hxM ⟨t, ht.1, h.trans ht.2⟩
    have hC : ∀ c ∈ C, val u' c = .some x := by
      rintro _ ⟨k, -, rfl⟩
      exact val_extend_self ..
    have hCu : ∀ c ∈ C, val u c = .some x := by
      rintro _ ⟨k, hk, rfl⟩
      rw [val_extend_of_ne _ _ _ _ huu']
      exact hk.2
    have hCne : C.Nonempty := let ⟨k, hk, hkx⟩ := hxK; ⟨_, k, ⟨hk, hkx⟩, rfl⟩
    have hO : ∀ o ∈ O, val u' o = .some x := fun o ho ↦ by
      obtain ⟨c, hc, hco⟩ := hD.exists_of_mem hCO ho
      exact (hco 0).symm.trans (hC c hc)
    have hOne : O.Nonempty := Set.image_nonempty.1 (hD.image_eq hCO ▸ hCne.image _)
    have hKM' : K ~[intro u'] (M \ T ∪ C) := by
      refine ⟨fun k hk ↦ ?_, fun m hm ↦ hm.elim (fun hm ↦ hKM.2 m hm.1)
        fun hc ↦ let ⟨k, hk, hkm⟩ := hc; ⟨k, hk.1, _, hkm.symm⟩⟩
      by_cases hkx : val u k = .some x
      · exact ⟨_, .inr ⟨k, ⟨hk, hkx⟩, rfl⟩, _, rfl⟩
      · obtain ⟨m, hm, e, rfl⟩ := hKM.1 k hk
        exact ⟨_, .inl ⟨hm, fun ht ↦ hkx (by simpa [val_extend_of_ne _ _ _ _ huu'] using ht.2)⟩,
          e, rfl⟩
    have hval : value u' (M \ T ∪ C) ⊆ insert x (value u' M) := by
      rw [value_union, value_eq_singleton hCne hC]
      rintro y (hy | rfl)
      · exact .inr (value_mono Set.sdiff_subset hy)
      · exact .inl rfl
    have hss' : M \ T ∪ C ∈ structSubAll u' u := by
      refine ⟨?_, ?_⟩
      · rintro m (hm | hm)
        · exact hss.1 m hm.1
        · exact .inl ((hC m hm).trans (hCu m hm).symm)
      · rintro m (hm | hm) y hy hmy
        · rcases hval hy with rfl | hy
          · exact absurd ⟨hm.1, hmy⟩ hm.2
          · exact hss.2 m hm.1 y hy hmy
        · rw [hC m hm, ← hCu m hm, hmy]
    have hJ' : K ~[intro u' ○ (test (structSubAll u' u) ○ distribOrId u' D)] (J \ T ∪ O) :=
      ⟨_, hKM', mem_test_comp.2 ⟨hss', distrib_subset_distribOrId _ _
        (distrib_union (distribOrId_sdiff hMJ hT) (fun h ↦ hxM (value_mono Set.sdiff_subset h))
          hC hO hCne hOne hCO)⟩⟩
    obtain ⟨o, ho⟩ := hOne
    have hle : nonDummy u' J ⊆ nonDummy u' (J \ T ∪ O) := fun j hj ↦
      ⟨.inl ⟨hj.1, fun ht ↦ by simp [hT j ht] at hj⟩, hj.2⟩
    have := (mem_max.1 h).le_of_le hJ' hle ⟨.inr ho, hO o ho ▸ Part.some_dom _⟩
    exact hx ⟨o, this.1, hO o ho⟩

theorem mem_max_of_subset (hDD' : D ⊆ D') (h : I ~[max u D'] J) (hJ : I ~[intro u ○ D] J) :
    I ~[max u D] J :=
  mem_max.2 ⟨hJ, fun _ ⟨L, hIL, hLK⟩ hle ↦ (mem_max.1 h).le_of_le ⟨L, hIL, hDD' hLK⟩ hle⟩

/-- Outputs of `max^{u'⊑u}(⟨u'⟩(D))` are glued from cells: given a set `B` of values of `u`, and
for each `x ∈ B` an output `O x` of the cell of `x` that no other output of that cell properly
includes, the union of the `O x` with the remaining rows, where `u'` is ★, is an output, provided
the cell of no value outside `B` has an output. -/
theorem mem_maxSub_distribOrId_of_forall_cell (huu' : u ≠ u') (hD : Preserves ![u', u] D)
    {B : Set E} {O : E → Set S} (hB : B ⊆ value u K)
    (hO : ∀ x ∈ B, (extend · u' (.some x)) '' cell u (.some x) K ~[D] O x)
    (hmax : ∀ x ∈ B, ∀ O', (extend · u' (.some x)) '' cell u (.some x) K ~[D] O' →
      O x ⊆ O' → O' ⊆ O x)
    (hnot : ∀ x ∈ value u K, x ∉ B → (extend · u' (.some x)) '' cell u (.some x) K ∉ D.dom) :
    K ~[maxSub u' u (distribOrId u' D)]
      ((extend · u' ⊥) '' {k ∈ K | ∀ x ∈ B, val u k ≠ .some x} ∪ ⋃ x ∈ B, O x) := by
  set T : Set S := (extend · u' ⊥) '' {k ∈ K | ∀ x ∈ B, val u k ≠ .some x}
  set C : E → Set S := fun x ↦ (extend · u' (.some x)) '' cell u (.some x) K
  have hT : ∀ t ∈ T, val u' t = ⊥ := by
    rintro _ ⟨k, -, rfl⟩
    exact val_extend_self ..
  have hC : ∀ x, ∀ c ∈ C x, val u' c = .some x := by
    rintro x _ ⟨k, -, rfl⟩
    exact val_extend_self ..
  have hCne : ∀ x ∈ B, (C x).Nonempty := fun x hx ↦
    let ⟨k, hk, hkx⟩ := hB hx; ⟨_, k, ⟨hk, hkx⟩, rfl⟩
  have hOu : ∀ x ∈ B, ∀ o ∈ O x, val u' o = .some x := fun x hx o ho ↦ by
    obtain ⟨c, hc, hco⟩ := hD.exists_of_mem (hO x hx) ho
    exact (hco 0).symm.trans (hC x c hc)
  have hOne : ∀ x ∈ B, (O x).Nonempty := fun x hx ↦
    Set.image_nonempty.1 (hD.image_eq (hO x hx) ▸ (hCne x hx).image _)
  have key (F : E → Set S) (hF : ∀ x ∈ B, ∀ o ∈ F x, val u' o = .some x)
      (hne : ∀ x ∈ B, (F x).Nonempty) :
      value u' (T ∪ ⋃ x ∈ B, F x) = B ∧ cell u' ⊥ (T ∪ ⋃ x ∈ B, F x) = T ∧
        ∀ x ∈ B, cell u' (.some x) (T ∪ ⋃ x ∈ B, F x) = F x := by
    refine ⟨Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩, Set.ext fun i ↦ ⟨?_, fun hi ↦ ⟨.inl hi, hT i hi⟩⟩,
      fun x hx ↦ Set.ext fun i ↦ ⟨?_, fun hi ↦ ⟨.inr (Set.mem_biUnion hx hi), hF x hx i hi⟩⟩⟩
    · rintro ⟨i, hi | hi, hy⟩
      · simp [hT i hi] at hy
      · obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.1 hi
        exact Part.some_inj.1 (hy.symm.trans (hF x hx i hix)) ▸ hx
    · obtain ⟨o, ho⟩ := hne y hy
      exact ⟨o, .inr (Set.mem_biUnion hy ho), hF y hy o ho⟩
    · rintro ⟨hi | hi, hbot⟩
      · exact hi
      · obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.1 hi
        simp [hF x hx i hix] at hbot
    · rintro ⟨hi | hi, hix⟩
      · simp [hT i hi] at hix
      · obtain ⟨y, hy, hiy⟩ := Set.mem_iUnion₂.1 hi
        exact Part.some_inj.1 ((hF y hy i hiy).symm.trans hix) ▸ hiy
  obtain ⟨hvM, hbotM, hcellM⟩ := key C (fun x _ ↦ hC x) hCne
  obtain ⟨hvJ, hbotJ, hcellJ⟩ := key O hOu hOne
  have hKM : K ~[intro u'] (T ∪ ⋃ x ∈ B, C x) := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · by_cases h : ∃ x ∈ B, val u k = .some x
      · obtain ⟨x, hx, hkx⟩ := h
        exact ⟨_, .inr (Set.mem_biUnion hx ⟨k, ⟨hk, hkx⟩, rfl⟩), _, rfl⟩
      · exact ⟨_, .inl ⟨k, ⟨hk, fun x hx hkx ↦ h ⟨x, hx, hkx⟩⟩, rfl⟩, _, rfl⟩
    · rintro m (⟨k, hk, rfl⟩ | hm)
      · exact ⟨k, hk.1, _, rfl⟩
      · obtain ⟨x, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        exact ⟨k, hk.1, _, rfl⟩
  have hss : T ∪ ⋃ x ∈ B, C x ∈ structSubAll u' u := by
    refine ⟨?_, ?_⟩
    · rintro m (hm | hm)
      · exact .inr (hT m hm)
      · obtain ⟨x, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        exact .inl (by rw [val_extend_self, val_extend_of_ne _ _ _ _ huu', hk.2])
    · rintro m hm x hx hmx
      rw [hvM] at hx
      rcases hm with ⟨k, hk, rfl⟩ | hm
      · rw [val_extend_of_ne _ _ _ _ huu'] at hmx
        exact absurd hmx (hk.2 x hx)
      · obtain ⟨y, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        rw [val_extend_of_ne _ _ _ _ huu', hk.2] at hmx
        rw [val_extend_self, hmx]
  have hMJ : (T ∪ ⋃ x ∈ B, C x) ~[distribOrId u' D] (T ∪ ⋃ x ∈ B, O x) :=
    mem_distribOrId.2 ⟨by rw [hbotM, hbotJ], by rw [hvM, hvJ], fun x hx ↦ by
      rw [hvM] at hx
      rw [hcellM x hx, hcellJ x hx]
      exact hO x hx⟩
  refine mem_max.2 ⟨⟨_, hKM, mem_test_comp.2 ⟨hss, hMJ⟩⟩, ?_⟩
  rintro L ⟨M', hKM', hM'L⟩ hle l ⟨hl, hdom⟩
  obtain ⟨hss', hM'L⟩ := mem_test_comp.1 hM'L
  obtain ⟨-, hv', hcell'⟩ := mem_distribOrId.1 hM'L
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
  have hlx := Part.eq_some_iff.2 hx
  have hxM' : x ∈ value u' M' := hv' ▸ ⟨l, hl, hlx⟩
  have hcp := cell_eq_image_of_mem_structSubAll huu' hKM' hss' hxM'
  have hCO' : C x ~[D] cell u' (.some x) L := by
    have := hcell' x hxM'
    rwa [hcp] at this
  by_cases hxB : x ∈ B
  · refine ⟨.inr (Set.mem_biUnion hxB (hmax x hxB _ hCO' (fun o ho ↦ ?_) ⟨hl, hlx⟩)), hdom⟩
    have ho' := hOu x hxB o ho
    exact ⟨(hle ⟨.inr (Set.mem_biUnion hxB ho), ho' ▸ Part.some_dom _⟩).1, ho'⟩
  · obtain ⟨m, hm, hmx⟩ := hxM'
    have hm' : m ∈ cell u' (.some x) M' := ⟨hm, hmx⟩
    rw [hcp] at hm'
    obtain ⟨k, hk, -⟩ := hm'
    exact absurd ⟨_, hCO'⟩ (hnot x ⟨k, hk.1, hk.2⟩ hxB)

/-- The glued output is also an output under `_u'`, when some cell has an output. -/
theorem mem_maxSub_distrib_of_forall_cell (huu' : u ≠ u') (hD : Preserves ![u', u] D)
    {B : Set E} {O : E → Set S} (hBne : B.Nonempty) (hB : B ⊆ value u K)
    (hO : ∀ x ∈ B, (extend · u' (.some x)) '' cell u (.some x) K ~[D] O x)
    (hmax : ∀ x ∈ B, ∀ O', (extend · u' (.some x)) '' cell u (.some x) K ~[D] O' →
      O x ⊆ O' → O' ⊆ O x)
    (hnot : ∀ x ∈ value u K, x ∉ B → (extend · u' (.some x)) '' cell u (.some x) K ∉ D.dom) :
    K ~[maxSub u' u (distrib u' D)]
      ((extend · u' ⊥) '' {k ∈ K | ∀ x ∈ B, val u k ≠ .some x} ∪ ⋃ x ∈ B, O x) := by
  have h := mem_maxSub_distribOrId_of_forall_cell huu' hD hB hO hmax hnot
  obtain ⟨M, hKM, hMJ⟩ := max_subset _ _ h
  obtain ⟨hss, hMJ⟩ := mem_test_comp.1 hMJ
  have hsub : test (structSubAll u' u) ○ distrib u' D ⊆
      test (structSubAll u' u) ○ distribOrId u' D :=
    fun _ ⟨N, h₁, h₂⟩ ↦ ⟨N, h₁, distrib_subset_distribOrId _ _ h₂⟩
  refine mem_max_of_subset hsub h
    ⟨M, hKM, mem_test_comp.2 ⟨hss, (mem_distribOrId_iff.1 hMJ).resolve_right fun ⟨he, hMJ⟩ ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hBne
  have : x ∈ value u' M := by
    rw [hMJ, value_eq_of_mem_maxSub_distribOrId huu' hD h]
    exact ⟨hB hx, _, hO x hx⟩
  exact Set.notMem_empty x (he ▸ this)

/-- The generalized determiner reads its static determiner only at a restrictor set and a subset
of it, so it is that of the conservative determiner `fun A B ↦ q A (A ∩ B)`. -/
theorem mem_determiner_iff_inter {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hP' : Preserves ![u', u] (P' u')) :
    I ~[determiner q u u' P P'] J ↔ I ~[determiner (fun A B ↦ q A (A ∩ B)) u u' P P'] J := by
  simp only [determiner, mem_comp_test, mem_det]
  refine and_congr_right fun ⟨K, _, hKJ⟩ ↦ ?_
  rw [Set.inter_eq_right.2 (value_subset_of_mem_maxSub hP'.distribOrId hKJ)]


end

end PCDRT
