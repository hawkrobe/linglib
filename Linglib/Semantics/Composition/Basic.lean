module

public import Linglib.Core.ModelTheory.ManySorted.Simulation
public import Mathlib.Data.Nat.Notation

/-!
# Rules and derivations

The rules by which meanings combine are the symbols of a many-sorted language over the semantic
types: its binary symbols are the modes of combination and its unary symbols the type shifts. A
derivation is a term of the language over typed lexical items, and a structure for the language
gives each derivation a value.

A derivation is all the semantics is given, and nothing is assumed of where it comes from: a
syntactic theory says which derivations its objects have.

## Main definitions

* `ManySorted.Language.Deriv`: the derivations of a type over typed lexical items.
* `ManySorted.Language.LocallyFinite.unaryRules`, `binaryRules`: the rules that apply to given
  daughters, and `ManySorted.Language.motherTypes`, the types they give the mother.

## Implementation notes

The node operations match on the values of the daughters and do not project from them:
a projection is unfolded again wherever it is inspected, which made checking a sentence's value
some fifty times dearer. A lexicon gives each word typed items and their values separately. With
the values inside the items, a statement over a model with variables in it is still slow to
check. A language has more than one structure on the same domains, values at an index and values
that depend on it, so a structure is an argument and not an instance.

## References

* [bumford-charlow-2026]
* [klein-sag-1985]
* [montague-1970]
-/

@[expose] public section

universe u v w x

open ManySorted

namespace ManySorted.Language

section LocallyFinite

variable {S : Type u} {L L' : Language.{u, v} S} {U : S → S → Type v} {B : S → S → S → Type v}

/-! ### Listing the symbols that apply -/

/-- A language is locally finite when the symbols that take arguments of a given shape can be
listed. -/
class LocallyFinite (L : Language.{u, v} S) where
  /-- The symbols that take arguments of shape `σ`. -/
  symbols : (σ : Signature S) → List (Σ t, L.Functions σ t)
  /-- Every symbol is listed. -/
  mem_symbols {σ : Signature S} {t : S} (f : L.Functions σ t) : ⟨t, f⟩ ∈ symbols σ

/-- A language of unary and binary symbols is locally finite when the symbols of each family
that apply can be listed. -/
@[instance_reducible] def LocallyFinite.mk₂ (us : ∀ a, List (Σ b, U a b))
    (bs : ∀ a b, List (Σ c, B a b c)) (hu : ∀ {a b} (f : U a b), ⟨b, f⟩ ∈ us a)
    (hb : ∀ {a b c} (f : B a b c), ⟨c, f⟩ ∈ bs a b) : (Language.mk₂ U B).LocallyFinite :=
  let symbols : (σ : Signature S) → List (Σ t, (Language.mk₂ U B).Functions σ t)
    | .of a => us a
    | .prod (.of a) (.of b) => bs a b
    | _ => []
  ⟨symbols, fun f ↦ mk₂Cases (motive := fun σ _ f ↦ (⟨_, f⟩ : Sigma _) ∈ symbols σ) hu hb f⟩

instance [L.LocallyFinite] [L'.LocallyFinite] : (L.sum L').LocallyFinite where
  symbols σ := ((LocallyFinite.symbols (L := L) σ).map fun ⟨t, f⟩ ↦ ⟨t, .inl f⟩) ++
    (LocallyFinite.symbols (L := L') σ).map fun ⟨t, f⟩ ↦ ⟨t, .inr f⟩
  mem_symbols
    | .inl f => List.mem_append_left _ (List.mem_map.2 ⟨_, LocallyFinite.mem_symbols f, rfl⟩)
    | .inr f => List.mem_append_right _ (List.mem_map.2 ⟨_, LocallyFinite.mem_symbols f, rfl⟩)

@[simp] theorem LocallyFinite.symbols_sum [L.LocallyFinite] [L'.LocallyFinite]
    (σ : Signature S) :
    LocallyFinite.symbols (L := L.sum L') σ =
      ((LocallyFinite.symbols (L := L) σ).map fun ⟨t, f⟩ ↦ ⟨t, .inl f⟩) ++
        (LocallyFinite.symbols (L := L') σ).map fun ⟨t, f⟩ ↦ ⟨t, .inr f⟩ := rfl

end LocallyFinite

variable {T : Type u} {L : Language.{u, v} T} {W : T → Type w} {D : T → Type x}

/-- The unary rules that apply to a daughter of type `a`. -/
abbrev LocallyFinite.unaryRules [L.LocallyFinite] (a : T) : List (Sigma (L.Unary a)) :=
  LocallyFinite.symbols (.of a)

/-- The binary rules that apply to daughters of types `l` and `r`. -/
abbrev LocallyFinite.binaryRules [L.LocallyFinite] (l r : T) : List (Sigma (L.Binary l r)) :=
  LocallyFinite.symbols (.prod (.of l) (.of r))

/-- A derivation of a type from lexical items of the types `W` supplies. -/
abbrev Deriv (L : Language.{u, v} T) (W : T → Type w) (a : T) : Type (max u v w) :=
  L.Term W (.of a)

namespace Deriv

/-- A lexical item. -/
abbrev leaf {a : T} (x : W a) : Deriv L W a := .var x

/-- A unary rule applied to a derivation. -/
abbrev unary {a b : T} (s : L.Unary a b) (d : Deriv L W a) : Deriv L W b := .func s d

/-- A binary rule applied to two derivations. -/
abbrev binary {a b c : T} (m : L.Binary a b c) (d₁ : Deriv L W a) (d₂ : Deriv L W b) :
    Deriv L W c :=
  .func m (.prod d₁ d₂)

variable (M : L.Structure D) (ρ : ∀ {a : T}, W a → D a)

@[simp] theorem realize_leaf {a : T} (x : W a) : (leaf x : Deriv L W a).realize M ρ = ρ x := rfl

@[simp] theorem realize_unary {a b : T} (s : L.Unary a b) (d : Deriv L W a) :
    (unary s d).realize M ρ = M.funMap s (d.realize M ρ) := rfl

@[simp] theorem realize_binary {a b c : T} (m : L.Binary a b c) (d₁ : Deriv L W a)
    (d₂ : Deriv L W b) :
    (binary m d₁ d₂).realize M ρ = M.funMap m (d₁.realize M ρ, d₂.realize M ρ) := rfl

end Deriv

end ManySorted.Language
