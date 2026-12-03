module

/-!
# Shapes of arguments

The arguments of a symbol of a many-sorted language have a shape, a `Signature`: none, one of a
sort, or a pair of shapes. Over a family of domains a shape is read as a nested product, and the
arguments of a shape are determined by the argument at each of its places.

## Main definitions

* `ManySorted.Signature`: the shape of a symbol's arguments.
* `ManySorted.Signature.Interpret`: the arguments of a shape, over a family of domains.
* `ManySorted.Signature.Place`: the argument places of a sort in a shape, with
  `ManySorted.Signature.Place.val`, the argument at a place.
* `ManySorted.Signature.LiftRel`: a relation between two families of domains, between the
  arguments of a shape.
* `ManySorted.Signature.Interpret.app`: the arguments of a shape at one value of a parameter.

## Main results

* `ManySorted.Signature.Interpret.ext`: the arguments of a shape are determined by the argument
  at each place.
* `ManySorted.Signature.liftRel_iff`: a lifted relation holds between the arguments of a shape
  exactly when the relation holds at each place.

## Implementation notes

A shape is a binary tree of sorts read as a nested product, so that a binary symbol takes a pair.
-/

@[expose] public section

universe u w w' x

namespace ManySorted

/-- The shape of a symbol's arguments over sorts `S`: none, one of a sort, or a pair of shapes. -/
inductive Signature (S : Type u) where
  /-- No arguments. -/
  | nil : Signature S
  /-- One argument of a sort. -/
  | of (s : S) : Signature S
  /-- The arguments of one shape paired with those of another. -/
  | prod (σ τ : Signature S) : Signature S

variable {S : Type u}

/-- The arguments of a shape over the domains `X`: a nested product. -/
abbrev Signature.Interpret (X : S → Type w) : Signature S → Type w
  | .nil => PUnit
  | .of s => X s
  | .prod σ τ => Interpret X σ × Interpret X τ

/-! ### Argument places -/

/-- The argument places of sort `s` in a shape. -/
inductive Signature.Place : Signature S → S → Type u
  /-- The place of a single argument. -/
  | here {s : S} : Place (.of s) s
  /-- A place in the left component. -/
  | left {σ τ : Signature S} {s : S} (p : Place σ s) : Place (.prod σ τ) s
  /-- A place in the right component. -/
  | right {σ τ : Signature S} {s : S} (p : Place τ s) : Place (.prod σ τ) s

namespace Signature

variable {X : S → Type w} {Y : S → Type w'}

/-- The argument at a place, among the arguments of a shape. -/
def Place.val : {σ : Signature S} → {s : S} → σ.Place s → σ.Interpret X → X s
  | _, _, .here, x => x
  | _, _, .left p, x => p.val x.1
  | _, _, .right p, x => p.val x.2

/-- The arguments of a shape are determined by the argument at each place. -/
theorem Interpret.ext : ∀ {σ : Signature S} {a b : σ.Interpret X},
    (∀ {s : S} (p : σ.Place s), p.val a = p.val b) → a = b
  | .nil, _, _, _ => rfl
  | .of _, _, _, h => h .here
  | .prod _ _, _, _, h => Prod.ext (ext fun p ↦ h (.left p)) (ext fun p ↦ h (.right p))

/-- A relation between two families of domains holds between the arguments of a shape when it
holds between them place by place. -/
def LiftRel (R : ∀ s, X s → Y s → Prop) : (σ : Signature S) → σ.Interpret X → σ.Interpret Y → Prop
  | .nil, _, _ => True
  | .of s, a, b => R s a b
  | .prod σ τ, a, b => LiftRel R σ a.1 b.1 ∧ LiftRel R τ a.2 b.2

theorem liftRel_iff {R : ∀ s, X s → Y s → Prop} : ∀ {σ : Signature S} {a : σ.Interpret X}
    {b : σ.Interpret Y}, σ.LiftRel R a b ↔ ∀ {s : S} (p : σ.Place s), R s (p.val a) (p.val b)
  | .nil, _, _ => ⟨fun _ _ p ↦ (nomatch p), fun _ ↦ trivial⟩
  | .of _, _, _ => ⟨fun h _ p ↦ (match p with | .here => h), fun h ↦ h .here⟩
  | .prod _ _, _, _ => by
    refine (and_congr liftRel_iff liftRel_iff).trans
      ⟨fun h _ p ↦ ?_, fun h ↦ ⟨fun p ↦ h (.left p), fun p ↦ h (.right p)⟩⟩
    cases p with
    | left p => exact h.1 p
    | right p => exact h.2 p

/-! ### Arguments over a parameter -/

variable {D : S → Type w}

/-- The arguments of a shape at one value of a parameter. -/
def Interpret.app {A : Type x} :
    {σ : Signature S} → σ.Interpret (fun s ↦ A → D s) → A → σ.Interpret D
  | .nil, _, _ => ⟨⟩
  | .of _, f, g => f g
  | .prod _ _, p, g => (Signature.Interpret.app p.1 g, Signature.Interpret.app p.2 g)

@[simp] theorem Interpret.app_of {A : Type x} {s : S}
    (f : A → D s) (g : A) : Signature.Interpret.app (σ := .of s) f g = f g := rfl

theorem Place.val_app {A : Type x} :
    ∀ {σ : Signature S} {s : S} (p : σ.Place s) (x : σ.Interpret fun s ↦ A → D s) (g : A),
      p.val (Signature.Interpret.app x g) = p.val x g
  | _, _, .here, _, _ => rfl
  | _, _, .left p, x, g => p.val_app x.1 g
  | _, _, .right p, x, g => p.val_app x.2 g

end Signature

end ManySorted
