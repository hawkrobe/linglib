module

public import Linglib.Core.Order.Concept
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Factors of relational structures

The Gaifman graph of a structure joins two distinct elements that some tuple of a relation
mentions together. A `k`-factor is a structure on `Fin n` for some `n ≤ k` whose Gaifman graph is
connected. It occurs in a structure `M` when it maps homomorphically into `M`. Homomorphisms are
the weak ones of mathlib, so a factor may leave a relation unsaid, and a factor occurring in a
structure occurs in every structure it maps into. One factor is a subfactor of another when it
occurs in it; this preorder is the subfactor order of Chandlee, Eyraud, Heinz, Jardine and Rawski,
and the factors of a structure form a lower set in it.

A member of a family of structures avoids a factor that does not occur in it. The extents of
avoidance are the sets of members cut out by a set of forbidden factors, or equally by a set of
permitted ones, and they grow with `k`.

## Main definitions

* `FirstOrder.Language.gaifman`: the Gaifman graph of a structure.
* `FirstOrder.Language.Factor`: connected structures on at most `k` elements, preordered by the
  subfactor relation.
* `FirstOrder.Language.Factor.Occurs`, `FirstOrder.Language.factors`: occurrence, and the
  `k`-factors of a structure.
* `FirstOrder.Language.Avoids`: a member of a family of structures avoids a factor that does not
  occur in it.
* `FirstOrder.Language.Factor.castLE`, `FirstOrder.Language.Factor.castLEOrderEmb`: a `k`-factor
  as a `k'`-factor for `k ≤ k'`, an embedding of the subfactor orders.

## Main results

* `FirstOrder.Language.Factor.le_iff_forall_occurs`: one factor is a subfactor of another exactly
  when it occurs in every structure the other occurs in.
* `FirstOrder.Language.Hom.factors_subset_factors`: a homomorphism carries the factors of its
  domain to factors of its codomain.
* `FirstOrder.Language.isExtent_avoids_iff`: a set of members of a family is an extent of
  avoidance exactly when it contains every member whose factors all occur in its members.
* `FirstOrder.Language.isLowerSet_factors`: the factors of a structure are closed under
  subfactors.

## Implementation notes

* A factor carries its structure on `Fin n` as an instance field, so that a homomorphism out of
  it is a homomorphism of mathlib. Mathlib's `FirstOrder.Language.age` takes bundled structures
  on arbitrary types in one universe; the carrier `Fin n` keeps the factors of a language a type
  in the universes of the language, and a set of them a grammar.

## References

* [libkin-2004]
* [rogers-lambert-2019]
* [chandlee-eyraud-heinz-jardine-rawski-2019]
-/

@[expose] public section

universe u v w x

namespace FirstOrder.Language

open Structure

variable {L : Language.{u, v}}

variable (L) in
/-- The Gaifman graph of a structure joins two distinct elements that some tuple of a relation
mentions together. -/
def gaifman (M : Type w) [L.Structure M] : SimpleGraph M :=
  .fromRel fun x y ↦ ∃ (n : ℕ) (R : L.Relations n) (xs : Fin n → M),
    RelMap R xs ∧ x ∈ Set.range xs ∧ y ∈ Set.range xs

variable (L) in
/-- A `k`-factor is a connected structure on at most `k` elements. -/
structure Factor (k : ℕ) where
  /-- The number of elements. -/
  {n : ℕ}
  n_le : n ≤ k
  /-- The structure on the elements. -/
  [str : L.Structure (Fin n)]
  preconnected : (L.gaifman (Fin n)).Preconnected

attribute [instance] Factor.str

namespace Factor

variable {k : ℕ} {M : Type w} {N : Type x} [L.Structure M] [L.Structure N] {f g : L.Factor k}

variable (M) in
/-- A factor occurs in a structure when it maps homomorphically into it. -/
def Occurs (f : L.Factor k) : Prop :=
  Nonempty (Fin f.n →[L] M)

theorem Occurs.hom (φ : M →[L] N) : f.Occurs M → f.Occurs N :=
  fun ⟨ψ⟩ ↦ ⟨φ.comp ψ⟩

/-! ### The subfactor order -/

/-- One factor is a subfactor of another when it occurs in it. -/
instance : Preorder (L.Factor k) where
  le f g := f.Occurs (Fin g.n)
  le_refl _ := ⟨Hom.id L _⟩
  le_trans _ _ _ := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨ψ.comp φ⟩

theorem le_iff_occurs : f ≤ g ↔ f.Occurs (Fin g.n) :=
  .rfl

/-- A subfactor of a factor occurring in a structure occurs in it. -/
theorem Occurs.of_le (h : f ≤ g) (hg : g.Occurs M) : f.Occurs M :=
  let ⟨φ⟩ := h
  let ⟨ψ⟩ := hg
  ⟨ψ.comp φ⟩

/-- One factor is a subfactor of another exactly when it occurs in every structure the other
occurs in. -/
theorem le_iff_forall_occurs :
    f ≤ g ↔ ∀ (M : Type) [L.Structure M], g.Occurs M → f.Occurs M :=
  ⟨fun h _ _ ↦ .of_le h, fun h ↦ h _ ⟨Hom.id L _⟩⟩

/-- Over finitely many relation symbols there are finitely many `k`-factors. -/
instance [L.IsRelational] [Finite (Σ n, L.Relations n)] : Finite (L.Factor k) :=
  .of_injective (β := Σ n : Fin (k + 1), Set (Σ R : Σ m, L.Relations m, Fin R.1 → Fin n))
    (fun f ↦ ⟨⟨f.n, Nat.lt_succ_of_le f.n_le⟩, {p | RelMap p.1.2 p.2}⟩) <| by
      rintro @⟨_, _, s, _⟩ @⟨_, _, t, _⟩ h
      simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain rfl : s = t := by
        ext m r xs
        exacts [isEmptyElim r, Set.ext_iff.1 (eq_of_heq h) ⟨⟨m, r⟩, xs⟩]
      rfl

/-! ### Widening the bound -/

section CastLE

variable {k' : ℕ}

/-- A `k`-factor is a `k'`-factor for `k ≤ k'`. -/
def castLE (h : k ≤ k') (f : L.Factor k) : L.Factor k' where
  n_le := f.n_le.trans h
  str := f.str
  preconnected := f.preconnected

@[simp] theorem occurs_castLE (h : k ≤ k') : (f.castLE h).Occurs M ↔ f.Occurs M := .rfl

theorem castLE_injective (h : k ≤ k') : Function.Injective (castLE (L := L) h) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ e
  simp only [castLE, mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  cases e
  rfl

/-- Widening the bound on the number of elements embeds the subfactor orders. -/
@[simps! apply]
def castLEOrderEmb (h : k ≤ k') : L.Factor k ↪o L.Factor k' where
  toFun := castLE h
  inj' := castLE_injective h
  map_rel_iff' := .rfl

end CastLE

end Factor

variable (L) in
/-- The `k`-factors of a structure are the factors occurring in it. -/
def factors (k : ℕ) (M : Type w) [L.Structure M] : Set (L.Factor k) :=
  {f | f.Occurs M}

@[simp] theorem mem_factors {k : ℕ} {M : Type w} [L.Structure M] {f : L.Factor k} :
    f ∈ L.factors k M ↔ f.Occurs M :=
  .rfl

/-- The factor on no elements occurs in every structure. -/
theorem factors_nonempty [L.IsRelational] (k : ℕ) (M : Type w) [L.Structure M] :
    (L.factors k M).Nonempty :=
  letI : L.Structure (Fin 0) := ⟨fun f ↦ isEmptyElim f, fun _ _ ↦ False⟩
  ⟨⟨Nat.zero_le k, fun a ↦ a.elim0⟩,
    (⟨⟨fun i ↦ i.elim0, fun f ↦ isEmptyElim f, fun _ _ h ↦ h.elim⟩⟩ : Nonempty (Fin 0 →[L] M))⟩

/-- A homomorphism carries the factors of its domain to factors of its codomain. -/
theorem Hom.factors_subset_factors {k : ℕ} {M : Type w} {N : Type x} [L.Structure M]
    [L.Structure N] (φ : M →[L] N) : L.factors k M ⊆ L.factors k N :=
  fun _ ↦ Factor.Occurs.hom φ

/-- The `k`-factors of a structure are those of its `k'`-factors on at most `k` elements. -/
@[simp] theorem preimage_castLE_factors {k k' : ℕ} (h : k ≤ k') (M : Type w) [L.Structure M] :
    Factor.castLE h ⁻¹' L.factors k' M = L.factors k M :=
  rfl

/-- The factors of a structure are closed under subfactors. -/
theorem isLowerSet_factors {k : ℕ} {M : Type w} [L.Structure M] : IsLowerSet (L.factors k M) :=
  fun _ _ h ↦ Factor.Occurs.of_le h

/-! ### Avoidance -/

section Avoids

open Order Set

variable {ι : Type*} (M : ι → Type w) [∀ i, L.Structure (M i)] (k : ℕ) {S : Set ι} {i : ι}

variable (L) in
/-- A member of a family of structures avoids a factor that does not occur in it. -/
def Avoids (i : ι) (f : L.Factor k) : Prop :=
  ¬ f.Occurs (M i)

variable (L) in
/-- The members avoiding every factor of a set are those whose factors are disjoint from it. -/
theorem lowerPolar_avoids (F : Set (L.Factor k)) :
    lowerPolar (L.Avoids M k) F = {i | Disjoint (L.factors k (M i)) F} :=
  lowerPolar_not _ F

variable (L) in
/-- The factors every member of a set avoids are those occurring in none of them. -/
theorem upperPolar_avoids (S : Set ι) :
    upperPolar (L.Avoids M k) S = (⋃ j ∈ S, L.factors k (M j))ᶜ :=
  upperPolar_not _ S

variable {M k}

/-- The least extent of avoidance containing a set consists of the members all of whose factors
occur in its members. -/
theorem mem_extentClosure_avoids :
    i ∈ extentClosure (L.Avoids M k) S ↔ L.factors k (M i) ⊆ ⋃ j ∈ S, L.factors k (M j) :=
  mem_extentClosure_not _

/-- The extents of avoidance are the sets a set of permitted factors cuts out. -/
theorem isExtent_avoids_iff_exists_subset :
    IsExtent (L.Avoids M k) S ↔ ∃ G : Set (L.Factor k), S = {i | L.factors k (M i) ⊆ G} :=
  isExtent_not_iff_exists_subset _

/-- A set is an extent of avoidance exactly when it contains every member whose factors all occur
in its members. -/
theorem isExtent_avoids_iff :
    IsExtent (L.Avoids M k) S ↔ ∀ i, L.factors k (M i) ⊆ ⋃ j ∈ S, L.factors k (M j) → i ∈ S :=
  isExtent_not_iff _

/-- An extent of avoidance of `k`-factors is one of `k'`-factors for `k ≤ k'`. -/
theorem IsExtent.avoids_mono {k' : ℕ} (hS : IsExtent (L.Avoids M k) S) (h : k ≤ k') :
    IsExtent (L.Avoids M k') S := by
  obtain ⟨F, rfl⟩ := hS
  exact ⟨Factor.castLE h '' F, by
    simp only [lowerPolar_avoids, disjoint_image_right, preimage_castLE_factors]⟩

end Avoids

end FirstOrder.Language
