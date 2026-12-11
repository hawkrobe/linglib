module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.Concept

/-!
# Atoms over variables

An atom `R(x₁, …, xₙ)` applies a relation symbol to variables, and an assignment of the variables
in a structure realizes a set of atoms when it makes each of them true. Over a relational language
a set of atoms on `α` and a structure on `α` are the same thing. The positive diagram of a
structure is the set of atoms true of its elements. The canonical structure of a set of atoms is
the structure on its variables in which a relation holds of exactly the tuples the atoms list.
The positive diagram of the canonical structure of `T` is `T`.

The assignments realizing the positive diagram of `M` in `N` are the homomorphisms `M →[L] N`,
which is the diagram lemma, and so the assignments realizing `T` are the homomorphisms out of its
canonical structure. A conjunctive query is a set of atoms `T` on `α` with a map `h : γ → α`
naming its head variables, and its answers in `M` are the restrictions `v ∘ h` of the assignments
`v` realizing `T`. The answers of one query lie among those of another in every structure exactly
when a map of variables carries the atoms of the second into the first and respects the heads.

## Main definitions

* `FirstOrder.Language.Atom`: atoms, renamed by `Atom.map`.
* `FirstOrder.Language.Atom.realizers`: the assignments realizing a set of atoms.
* `FirstOrder.Language.Atom.positiveDiagram`: the positive diagram of a structure.
* `FirstOrder.Language.Atom.Canonical`: the structure a set of atoms presents on its variables.

## Main results

* `FirstOrder.Language.Atom.positiveDiagramHomEquiv`: the homomorphisms out of a structure are the
  assignments realizing its positive diagram.
* `FirstOrder.Language.Atom.Canonical.homEquiv`: the homomorphisms out of the canonical structure
  are the realizing assignments.
* `FirstOrder.Language.Atom.positiveDiagram_canonical`,
  `FirstOrder.Language.Atom.Canonical.positiveDiagramEquiv`: the positive diagram and the canonical
  structure are inverse to each other.
* `FirstOrder.Language.Atom.forall_image_realizers_subset_iff`: containment of conjunctive queries
  in every structure is the existence of a map of variables respecting the heads.
* `FirstOrder.Language.Atom.forall_realizers_subset_preimage_iff`: entailment along a given map in
  every structure is inclusion of the renamed atoms.

## Implementation notes

* Atoms are over variables alone, with no terms and no equations, so the canonical structure is
  carried by the variables themselves and no quotient is taken.
* `Canonical T` is a synonym of the type of variables carrying the structure as an instance, so
  that `Canonical T →[L] M` is a homomorphism of mathlib as it stands.
* Containment is over the structures in the universe of the contained query's variables, which
  holds its canonical structure.

## References

* [hodges-1993]
* [chandra-merlin-1977]
-/

@[expose] public section

universe u v w x y

namespace FirstOrder.Language

open Structure

/-- An atom `R(x₁, …, xₙ)` applies a relation symbol to variables. -/
structure Atom (L : Language.{u, v}) (α : Type w) where
  {arity : ℕ}
  /-- The relation symbol. -/
  rel : L.Relations arity
  /-- The variables the relation symbol is applied to. -/
  args : Fin arity → α

namespace Atom

variable {L : Language.{u, v}} {α : Type w} {β : Type x} {M : Type y} [L.Structure M]

/-- `a.map f` renames the variables of `a` along `f`. -/
def map (f : α → β) (a : L.Atom α) : L.Atom β := ⟨a.rel, f ∘ a.args⟩

@[simp] theorem map_id (a : L.Atom α) : a.map id = a := rfl

@[simp] theorem map_id' : (map id : L.Atom α → L.Atom α) = id := rfl

@[simp] theorem map_map {γ : Type*} (f : α → β) (g : β → γ) (a : L.Atom α) :
    (a.map f).map g = a.map (g ∘ f) := rfl

/-- An assignment realizes an atom when the relation holds of the values of its variables. -/
def Realize (a : L.Atom α) (v : α → M) : Prop := RelMap a.rel (v ∘ a.args)

@[simp] theorem realize_mk {n : ℕ} (R : L.Relations n) (xs : Fin n → α) (v : α → M) :
    (⟨R, xs⟩ : L.Atom α).Realize v ↔ RelMap R (v ∘ xs) :=
  .rfl

@[simp] theorem realize_map {f : α → β} {a : L.Atom α} {v : β → M} :
    (a.map f).Realize v ↔ a.Realize (v ∘ f) :=
  .rfl

/-- An atom is a relation symbol together with its arguments. -/
def equivSigma : L.Atom α ≃ Σ R : Σ n, L.Relations n, Fin R.1 → α where
  toFun a := ⟨⟨_, a.rel⟩, a.args⟩
  invFun p := ⟨p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite (Σ n, L.Relations n)] [Finite α] : Finite (L.Atom α) :=
  .of_equiv _ equivSigma.symm

variable (M) in
/-- The assignments that realize every atom of a set. -/
def realizers (T : Set (L.Atom α)) : Set (α → M) :=
  upperPolar (fun a v ↦ a.Realize v) T

variable {T T₁ T₂ : Set (L.Atom α)} {v : α → M}

theorem mem_realizers : v ∈ realizers M T ↔ ∀ a ∈ T, a.Realize v :=
  .rfl

theorem realizers_union (T₁ T₂ : Set (L.Atom α)) :
    realizers M (T₁ ∪ T₂) = realizers M T₁ ∩ realizers M T₂ :=
  upperPolar_union ..

theorem realizers_anti : Antitone (realizers M : Set (L.Atom α) → Set (α → M)) :=
  upperPolar_anti _

theorem mem_realizers_image_map {f : α → β} {v : β → M} :
    v ∈ realizers M (map f '' T) ↔ v ∘ f ∈ realizers M T := by
  simp [mem_realizers]

theorem realizers_image_map (f : α → β) (T : Set (L.Atom α)) :
    realizers M (map f '' T) = (· ∘ f) ⁻¹' realizers M T :=
  Set.ext fun _ ↦ mem_realizers_image_map

theorem comp_mem_realizers {N : Type*} [L.Structure N] (φ : M →[L] N) (hv : v ∈ realizers M T) :
    φ ∘ v ∈ realizers N T :=
  mem_realizers.2 fun a ha ↦ φ.map_rel a.rel _ (mem_realizers.1 hv a ha)

variable (L M) in
/-- The positive diagram of a structure: the atoms true of its elements. -/
def positiveDiagram : Set (L.Atom M) := {a | a.Realize id}

@[simp] theorem mem_positiveDiagram {a : L.Atom M} : a ∈ positiveDiagram L M ↔ a.Realize id := .rfl

section IsRelational

variable [L.IsRelational] {N : Type*} [L.Structure N]

/-- The diagram lemma: the homomorphisms out of a relational structure are the assignments
realizing its positive diagram. -/
def positiveDiagramHomEquiv : (M →[L] N) ≃ realizers N (positiveDiagram L M) where
  toFun φ := ⟨φ, fun a h ↦ φ.map_rel a.rel _ h⟩
  invFun v := ⟨v.1, fun f ↦ isEmptyElim f, fun r x h ↦ v.2 (a := ⟨r, x⟩) h⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem coe_positiveDiagramHomEquiv (φ : M →[L] N) :
    (positiveDiagramHomEquiv φ : M → N) = φ := rfl

@[simp] theorem coe_positiveDiagramHomEquiv_symm (v : realizers N (positiveDiagram L M)) :
    ⇑(positiveDiagramHomEquiv.symm v) = v := rfl

end IsRelational

/-- The structure a set of atoms presents on its variables. -/
def Canonical (_ : Set (L.Atom α)) : Type w := α

namespace Canonical

/-- A variable, as an element of the canonical structure. -/
def of (T : Set (L.Atom α)) : α → Canonical T := id

variable [L.IsRelational]

instance (T : Set (L.Atom α)) : L.Structure (Canonical T) where
  funMap f := isEmptyElim f
  RelMap R xs := ⟨R, xs⟩ ∈ T

end Canonical

/-- A set of atoms is the positive diagram of its canonical structure. -/
@[simp] theorem positiveDiagram_canonical [L.IsRelational] (T : Set (L.Atom α)) :
    positiveDiagram L (Canonical T) = T := rfl

namespace Canonical

variable [L.IsRelational]

/-- The homomorphisms out of the canonical structure are the realizing assignments. -/
def homEquiv (T : Set (L.Atom α)) : (Canonical T →[L] M) ≃ realizers M T :=
  positiveDiagramHomEquiv

@[simp] theorem coe_homEquiv (φ : Canonical T →[L] M) : (homEquiv T φ : α → M) = φ ∘ of T := rfl

@[simp] theorem coe_homEquiv_symm (v : realizers M T) :
    ⇑((homEquiv T).symm v) = (v : α → M) := rfl

variable (L M) in
/-- A relational structure is the canonical structure of its positive diagram. -/
def positiveDiagramEquiv : Canonical (positiveDiagram L M) ≃[L] M where
  toEquiv := .refl M
  map_fun' f := isEmptyElim f
  map_rel' _ _ := .rfl

@[simp] theorem coe_positiveDiagramEquiv :
    ⇑(positiveDiagramEquiv L M) = (id : M → M) := rfl

theorem of_mem_realizers (T : Set (L.Atom α)) : of T ∈ realizers (Canonical T) T :=
  fun _ ↦ id

theorem of_comp_mem_realizers_iff {B : Set (L.Atom β)} {f : α → β} :
    of B ∘ f ∈ realizers (Canonical B) T ↔ map f '' T ⊆ B := by
  simp only [mem_realizers, Set.image_subset_iff]
  rfl

end Canonical

section Containment

variable [L.IsRelational] {B : Set (L.Atom β)}

/-- One set of atoms entails another along a map of variables in every structure exactly when the
map carries the atoms of the second into the first. -/
theorem forall_realizers_subset_preimage_iff {f : α → β} :
    (∀ (M : Type x) [L.Structure M], realizers M B ⊆ (· ∘ f) ⁻¹' realizers M T) ↔
      map f '' T ⊆ B :=
  ⟨fun h ↦ Canonical.of_comp_mem_realizers_iff.1 (h _ (Canonical.of_mem_realizers B)),
    fun h _ _ _ hv ↦ mem_realizers_image_map.1 (realizers_anti h hv)⟩

/-- The answers of the conjunctive query `B` with head `g` lie among those of `T` with head `h` in
every structure exactly when a map of variables carries the atoms of `T` into `B` and the head
of `T` to that of `B`. -/
theorem forall_image_realizers_subset_iff {γ : Type*} {h : γ → α} {g : γ → β} :
    (∀ (M : Type x) [L.Structure M], (· ∘ g) '' realizers M B ⊆ (· ∘ h) '' realizers M T) ↔
      ∃ f : α → β, f ∘ h = g ∧ map f '' T ⊆ B := by
  refine ⟨fun H ↦ ?_, fun ⟨f, hf, hfT⟩ M _ ↦ ?_⟩
  · obtain ⟨f, hf, e⟩ := H _ ⟨_, Canonical.of_mem_realizers B, rfl⟩
    exact ⟨f, e, Canonical.of_comp_mem_realizers_iff.1 hf⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v ∘ f, mem_realizers_image_map.1 (realizers_anti hfT hv), by rw [← hf]; rfl⟩

end Containment

end Atom

end FirstOrder.Language
