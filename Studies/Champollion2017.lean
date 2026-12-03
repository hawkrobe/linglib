module

public import Linglib.Semantics.Mereology.Stratified
public import Linglib.Semantics.Plurality.Algebra
public import Studies.Krifka1998

/-!
# Distributivity, atelicity and measurement as stratified reference

One condition governs distributive constructions: the predicate, or Share, stratifies the event
or entity described along a map at a granularity the construction fixes. For adverbial *each* the
map is a thematic role and the granularity the atoms; for a *for*-adverbial and a pseudopartitive
the map is the run time, the spatial extent or a measure, and the granularity is the set of
values below that of the event or entity described.

A verb that distributes on a role stratifies each event in its denotation along the role at
atomic granularity. From this the book derives that if the officers killed Bonnie and Clyde then
Bonnie was killed, and here a model shows it does not follow that Sheriff Jordan killed anyone.
In the book's scenario of pushing carts back and forth to a store, the sum of the trips is
stratified along its run time and not along its spatial extent, and fails the presupposition
that every temporal part is again in the predicate.

## Main definitions

* `Champollion2017.SubregionPresup`: an event has a temporal part and each of its temporal parts
  is in the predicate.

## Implementation notes

In the cart-pushing model an event is a set of legs, each leg at an instant of its own, so the
run time of an event is the event and the dimension is `id`.

## References

* [champollion-2017]
* [krifka-1998]
-/

@[expose] public section

namespace Champollion2017

open Mereology

/-! ### Distributivity along a thematic role -/

section Kill

variable {E Entity : Type*} [SemilatticeSup E] [DistribLattice Entity] [OrderBot Entity]

/-- If a verb is distributive on its theme then an event of it whose theme is the sum of `b` and
`c`, with `b` an atom, has a part in the verb's denotation whose theme is `b`: the officers killed
Bonnie and Clyde, so Bonnie was killed. -/
theorem exists_theme_eq_of_theme_eq_sup {kill : Set E} {theme : SupHom E Entity}
    (h : kill ⊆ stratified theme {a | IsAtom a} kill) {e : E} (he : e ∈ kill) {b c : Entity}
    (hb : IsAtom b) (hbc : theme e = b ⊔ c) : ∃ e' ∈ kill, theme e' = b :=
  let ⟨e', he', _, h'⟩ := exists_le_of_mem_stratified_isAtom (h he) hb (hbc ▸ le_sup_left)
  ⟨e', he', h'⟩

/-- A killing event of the model is a nonempty set of killings, the killing of Bonnie and the
killing of Clyde. -/
def kill : Set (Finset (Fin 2)) := {e | e.Nonempty}

/-- The theme of a killing event is the set of its victims, Bonnie and Clyde being the first two
of four individuals. -/
def theme : SupHom (Finset (Fin 2)) (Finset (Fin 4)) where
  toFun e := e.image (Fin.castLE (by decide))
  map_sup' _ _ := Finset.image_union ..

/-- The agent of every killing event is the posse, Sheriff Jordan and one more officer. -/
def agent : SupHom (Finset (Fin 2)) (Finset (Fin 4)) := .const _ {2, 3}

theorem kill_subset_stratified_theme : kill ⊆ stratified theme {a | IsAtom a} kill := fun e he ↦
  have h : ({·} : Fin 2 → Finset (Fin 2)) '' Set.univ ⊆ kill ∩ theme ⁻¹' {a | IsAtom a} := by
    rintro _ ⟨i, -, rfl⟩
    exact ⟨Finset.singleton_nonempty i, (show ∀ i : Fin 2, IsAtom (theme {i}) by decide) i⟩
  supClosure_mono h ((mem_supClosure_image_singleton Set.univ e).2 ⟨he, Set.subset_univ _⟩)

/-- In the posse model *kill* is distributive on its theme and not on its agent, the two victims
were killed, and no event of killing has Sheriff Jordan as its agent. -/
theorem not_exists_agent_eq_jordan :
    kill ⊆ stratified theme {a | IsAtom a} kill ∧ ¬ kill ⊆ stratified agent {a | IsAtom a} kill ∧
      Finset.univ ∈ kill ∧ theme Finset.univ = {0, 1} ∧ ∀ e ∈ kill, agent e ≠ {2} :=
  ⟨kill_subset_stratified_theme,
    fun h ↦ let ⟨_, _, ha, _⟩ := exists_le_of_mem_stratified (h (Finset.singleton_nonempty 0))
      absurd (show IsAtom ({2, 3} : Finset (Fin 4)) from ha) (by decide),
    Finset.univ_nonempty, by decide, fun _ _ ↦ show ({2, 3} : Finset (Fin 4)) ≠ {2} by decide⟩

end Kill

/-! ### The subregion presupposition and the strata of an event -/

section Subregion

open Krifka1998

variable {α T : Type*} [SemilatticeSup α] [PartialOrder T] [OrderBot T] (τ : α → T) (P : Set α)

/-- The presupposition the book derives from the *for*-adverbial of [krifka-1998] holds of an
event that has a temporal part and whose temporal parts are all in the predicate. -/
def SubregionPresup (e : α) : Prop :=
  (∃ e', IsTemporalPart τ e' e) ∧ ∀ e', IsTemporalPart τ e' e → e' ∈ P

variable {τ P}

-- an event of two parts with disjoint run times whose temporal parts are in the predicate is
-- stratified along the run time
theorem sup_mem_stratified_of_forall_isTemporalPart (hτ : Monotone τ) {a b : α}
    (hov : Disjoint (τ a) (τ b)) (ha : τ a ≠ ⊥) (hb : τ b ≠ ⊥)
    (hdiv : ∀ e', IsTemporalPart τ e' (a ⊔ b) → e' ∈ P) :
    a ⊔ b ∈ stratified τ (Set.Iio (τ (a ⊔ b))) P := by
  have hlt {a b : α} (hov : Disjoint (τ a) (τ b)) (hb : τ b ≠ ⊥) : τ a < τ (a ⊔ b) :=
    lt_of_le_of_ne (hτ le_sup_left) fun h ↦
      not_disjoint_iff_exists.2 ⟨τ b, hb, h ▸ hτ le_sup_right, le_rfl⟩ hov
  refine supClosed_stratified (d := τ) (g := Set.Iio (τ (a ⊔ b))) (s := P)
    (inter_preimage_subset_stratified ⟨hdiv a ⟨le_sup_left, b, le_sup_right, hov⟩, hlt hov hb⟩)
    (inter_preimage_subset_stratified ⟨hdiv b ⟨le_sup_right, a, le_sup_left, hov.symm⟩, ?_⟩)
  rw [Set.mem_preimage, sup_comm]
  exact hlt hov.symm ha

end Subregion

/-! ### Back and forth -/

/-- The scenario has four trips of two legs each, a leg at each instant: the even legs run from
the lot halfway to the store and the odd legs on to the store. An event is a set of legs. -/
abbrev Leg := Fin 8

/-- The spatial extent of an event is the set of half-paths its legs cover, the first from the
lot to the halfway point and the second on to the store. -/
def extent (e : Finset Leg) : Finset (Fin 2) :=
  e.image fun k ↦ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩

/-- *Push carts all the way to the store* holds of the events whose spatial extent ends at the
store. -/
def pushCartsToStore : Set (Finset Leg) := {e | 1 ∈ extent e}

instance : DecidablePred (· ∈ pushCartsToStore) := fun e ↦
  inferInstanceAs (Decidable (1 ∈ extent e))

/-- The sum of the trips is stratified along its run time, the strata being the four trips, so
*for fifty minutes* is acceptable. -/
theorem univ_mem_stratified_id :
    (Finset.univ : Finset Leg) ∈ stratified id (Set.Iio Finset.univ) pushCartsToStore :=
  have h : ∀ p ∈ ({{0, 1}, {2, 3}, {4, 5}, {6, 7}} : Finset (Finset Leg)),
      p ∈ pushCartsToStore ∧ p < Finset.univ := by decide +kernel
  ⟨{{0, 1}, {2, 3}, {4, 5}, {6, 7}}, by decide, fun p hp ↦ h p hp, by decide +kernel⟩

/-- The sum of the trips is not stratified along its spatial extent, since a part that reaches
the store and includes the first leg covers the whole path, so *for fifty meters* is not
acceptable. -/
theorem univ_notMem_stratified_extent :
    (Finset.univ : Finset Leg) ∉
      stratified extent (Set.Iio (extent Finset.univ)) pushCartsToStore := by
  rintro ⟨t, ht, hts, h⟩
  have h0 : (0 : Leg) ∈ t.sup' ht id := h ▸ Finset.mem_univ 0
  rw [Finset.sup'_eq_sup] at h0
  obtain ⟨p, hp, h0p⟩ := Finset.mem_sup.1 h0
  obtain ⟨hstore, hlt⟩ := hts hp
  refine (lt_irrefl (extent p)) (lt_of_lt_of_le hlt fun i _ ↦ ?_)
  fin_cases i
  · exact Finset.mem_image_of_mem _ h0p
  · exact hstore

/-- The four legs to the halfway point are a temporal part of the sum of the trips that does not
reach the store, so the subregion presupposition fails. -/
theorem not_subregionPresup_univ :
    ¬ SubregionPresup id pushCartsToStore (Finset.univ : Finset Leg) := fun ⟨_, hdiv⟩ ↦
  absurd (hdiv {0, 2, 4, 6} ⟨by decide, {1, 3, 5, 7}, by decide, by decide⟩) (by decide)

end Champollion2017
