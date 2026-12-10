module

public import Linglib.Core.ModelTheory.ManySorted.Signature

/-!
# Many-sorted algebraic languages and structures

A many-sorted language has function symbols typed by the sorts of their arguments and the sort of
their result, where a first-order language of mathlib has symbols of each arity. The arguments of
a symbol have a shape, a `Signature`: none, one of a sort, or a pair of shapes, and a structure
gives each symbol a function from the product of domains that its shape describes.

## Main definitions

* `ManySorted.Language`: function symbols by argument shape and result sort.
* `ManySorted.Language.Structure`: a function for each symbol, over a family of domains.
* `ManySorted.Language.mk₂`: the language of a family of unary and a family of binary symbols.
* `ManySorted.Language.sum`: the sum of two languages, with
  [the function a symbol of one denotes in it](##ManySorted.Language.Structure.funMap_sum_inl).
* `ManySorted.Language.Structure.pi`: the structure on values that depend on a parameter.

## Main results

* `ManySorted.Language.mk₂Cases`: a statement about the symbols of a language of unary and binary
  symbols holds when it holds of each family.

## Implementation notes

The definitions follow the many-sorted generalization of `FirstOrder.Language` being developed
outside mathlib, in which a shape is a binary tree of sorts read as a nested product, so that a
binary symbol takes a pair. Only function symbols are defined: a language here is what that
development calls algebraic. The domains are a parameter of a structure.
-/

@[expose] public section

universe u v w x

namespace ManySorted

variable {S : Type u}

/-- A many-sorted algebraic language over sorts `S`: the function symbols with arguments of a
given shape and a result of a given sort. -/
structure Language (S : Type u) where
  /-- The function symbols with arguments of shape `σ` and result of sort `t`. -/
  Functions : Signature S → S → Type v

/-- A structure for a language over the domains `D`: a function for each symbol. -/
class Language.Structure (L : Language.{u, v} S) (D : S → Type w) where
  /-- The function a symbol denotes. -/
  funMap {σ : Signature S} {t : S} : L.Functions σ t → σ.Interpret D → D t

namespace Language

variable {L L' : Language.{u, v} S} {D : S → Type w}

/-- The symbols of a language with one argument. -/
abbrev Unary (L : Language.{u, v} S) (a b : S) : Type v := L.Functions (.of a) b

/-- The symbols of a language with two arguments. -/
abbrev Binary (L : Language.{u, v} S) (a b c : S) : Type v :=
  L.Functions (.prod (.of a) (.of b)) c

/-! ### Languages of unary and binary symbols -/

/-- The language whose symbols are those of two families, of one argument and of two. -/
@[reducible] def mk₂ (U : S → S → Type v) (B : S → S → S → Type v) : Language.{u, v} S where
  Functions
    | .of a, b => U a b
    | .prod (.of a) (.of b), c => B a b c
    | _, _ => PEmpty

variable {U : S → S → Type v} {B : S → S → S → Type v}

/-- A language of unary and binary symbols has no others: what is given for each symbol of the
two families is given for every symbol. -/
@[elab_as_elim] def mk₂Cases {motive : ∀ σ t, (Language.mk₂ U B).Functions σ t → Sort x}
    (unary : ∀ {a b : S} (f : U a b), motive (.of a) b f)
    (binary : ∀ {a b c : S} (f : B a b c), motive (.prod (.of a) (.of b)) c f) :
    ∀ {σ : Signature S} {t : S} (f : (Language.mk₂ U B).Functions σ t), motive σ t f
  | .of _, _, f => unary f
  | .prod (.of _) (.of _), _, f => binary f
  | .nil, _, f => nomatch f
  | .prod .nil _, _, f => nomatch f
  | .prod (.prod _ _) _, _, f => nomatch f
  | .prod (.of _) .nil, _, f => nomatch f
  | .prod (.of _) (.prod _ _), _, f => nomatch f

section

variable {motive : ∀ σ t, (Language.mk₂ U B).Functions σ t → Sort x}
  (unary : ∀ {a b : S} (f : U a b), motive (.of a) b f)
  (binary : ∀ {a b c : S} (f : B a b c), motive (.prod (.of a) (.of b)) c f)

@[simp] theorem mk₂Cases_unary {a b : S} (f : U a b) :
    mk₂Cases (motive := motive) unary binary (σ := .of a) (t := b) f = unary f := rfl

@[simp] theorem mk₂Cases_binary {a b c : S} (f : B a b c) :
    mk₂Cases (motive := motive) unary binary (σ := .prod (.of a) (.of b)) (t := c) f =
      binary f := rfl

end

/-- A structure for a language of unary and binary symbols, from a function for each. -/
@[instance_reducible] def Structure.mk₂ (unary : ∀ {a b : S}, U a b → D a → D b)
    (binary : ∀ {a b c : S}, B a b c → D a → D b → D c) : (Language.mk₂ U B).Structure D where
  funMap f := mk₂Cases (motive := fun σ t _ ↦ σ.Interpret D → D t) (fun f x ↦ unary f x)
    (fun f x ↦ binary f x.1 x.2) f

@[simp] theorem Structure.funMap_mk₂_unary (unary : ∀ {a b : S}, U a b → D a → D b)
    (binary : ∀ {a b c : S}, B a b c → D a → D b → D c) {a b : S} (f : U a b) (x : D a) :
    (Structure.mk₂ (U := U) (B := B) (D := D) unary binary).funMap (σ := .of a) (t := b) f x =
      unary f x := rfl

@[simp] theorem Structure.funMap_mk₂_binary (unary : ∀ {a b : S}, U a b → D a → D b)
    (binary : ∀ {a b c : S}, B a b c → D a → D b → D c) {a b c : S} (f : B a b c)
    (p : D a × D b) :
    (Structure.mk₂ (U := U) (B := B) (D := D) unary binary).funMap
      (σ := .prod (.of a) (.of b)) (t := c) f p = binary f p.1 p.2 := rfl

/-! ### Replacing the binary symbols -/

/-- The language whose symbols of two arguments are those of a family, and whose other symbols
are those of `L`. -/
@[reducible] def withBinary (L : Language.{u, v} S) (B : S → S → S → Type v) :
    Language.{u, v} S where
  Functions
    | .prod (.of a) (.of b), c => B a b c
    | σ, c => L.Functions σ c

/-- A structure for a language with its binary symbols replaced, from a structure for the
language and a function for each new symbol. -/
@[instance_reducible] def Structure.withBinary {B : S → S → S → Type v} (M : L.Structure D)
    (binary : ∀ {a b c : S}, B a b c → D a → D b → D c) : (L.withBinary B).Structure D where
  funMap {σ _} f x :=
    match σ, f, x with
    | .prod (.of _) (.of _), f, x => binary f x.1 x.2
    | .nil, f, x => M.funMap f x
    | .of _, f, x => M.funMap f x
    | .prod .nil _, f, x => M.funMap f x
    | .prod (.prod _ _) _, f, x => M.funMap f x
    | .prod (.of _) .nil, f, x => M.funMap f x
    | .prod (.of _) (.prod _ _), f, x => M.funMap f x

/-! ### The sum of two languages -/

/-- A symbol of one of two languages. It is indexed by the languages, where `_root_.Sum` would
be indexed by their types of symbols, so that a statement about the symbols of any two languages
applies to two given ones whatever their types of symbols unfold to. -/
inductive Sum (L L' : Language.{u, v} S) (σ : Signature S) (t : S) : Type v
  /-- A symbol of the first language. -/
  | inl (f : L.Functions σ t) : Sum L L' σ t
  /-- A symbol of the second language. -/
  | inr (f : L'.Functions σ t) : Sum L L' σ t

/-- The sum of two languages, with the symbols of both. -/
@[reducible] protected def sum (L L' : Language.{u, v} S) : Language.{u, v} S := ⟨Sum L L'⟩

/-- A structure for the sum of two languages, from a structure for each. -/
@[instance_reducible] def Structure.sum (M : L.Structure D) (M' : L'.Structure D) :
    (L.sum L').Structure D where
  funMap f x :=
    match f with
    | .inl f => M.funMap f x
    | .inr f => M'.funMap f x

instance [M : L.Structure D] [M' : L'.Structure D] : (L.sum L').Structure D := M.sum M'

@[simp] theorem Structure.funMap_sum_inl (M : L.Structure D) (M' : L'.Structure D)
    {σ : Signature S} {t : S} (f : L.Functions σ t) (x : σ.Interpret D) :
    (M.sum M').funMap (Sum.inl f : (L.sum L').Functions σ t) x = M.funMap f x := rfl

@[simp] theorem Structure.funMap_sum_inr (M : L.Structure D) (M' : L'.Structure D)
    {σ : Signature S} {t : S} (f : L'.Functions σ t) (x : σ.Interpret D) :
    (M.sum M').funMap (Sum.inr f : (L.sum L').Functions σ t) x = M'.funMap f x := rfl

/-! ### Structures over a parameter -/

/-- The structure on values that depend on a parameter: each symbol applies at one value of the
parameter. -/
@[instance_reducible] def Structure.pi (A : Type x) (M : L.Structure D) :
    L.Structure fun s ↦ A → D s where
  funMap f p := fun g ↦ M.funMap f (Signature.Interpret.app p g)

@[simp] theorem Structure.funMap_pi_unary {A : Type x} (M : L.Structure D) {a b : S}
    (f : L.Unary a b) (x : A → D a) :
    (M.pi A).funMap (σ := .of a) f x = fun g ↦ M.funMap f (x g) := rfl

@[simp] theorem Structure.funMap_pi_binary {A : Type x} (M : L.Structure D) {a b c : S}
    (f : L.Binary a b c) (p : (A → D a) × (A → D b)) :
    (M.pi A).funMap (σ := .prod (.of a) (.of b)) f p = fun g ↦ M.funMap f (p.1 g, p.2 g) := rfl

end Language

end ManySorted
