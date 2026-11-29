/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Semantics
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Contexts

A *frame* from a sort `s` to a sort `t` is a function symbol with result of sort `t`, one of its
argument places of sort `s` left open, and terms at its other places. The frames are the arrows
of a quiver on the sorts, and a *context* is a path in it: frame upon frame from the hole
outwards. Contexts compose as paths do.

A context makes a term of the term put in its hole, and in a structure it denotes a function
from the domain of the sort of the hole to that of its result. Both respect composition, and the
value of the term a context makes is the function at the value of what was put in.

The terms with one occurrence of a hole are the contexts: each context is such a term, and each
such term is a context in exactly one way. The constituents of the term that contain the hole
are the terms made by the initial segments of the path.

## Main definitions

* `ManySorted.Signature.Place.Others`: the arguments of a shape at every place but one.
* `ManySorted.Language.Frame`, `ManySorted.Language.Context`: frames, and paths of frames.
* `ManySorted.Language.Context.plug`, `ManySorted.Language.Context.realize`: the term a context
  makes, and the function it denotes.
* `ManySorted.Language.Context.toTerm`: a context as a term with a hole.
* `ManySorted.Language.Term.leafContexts`: the leaves of a term with their contexts.
* `ManySorted.Language.Context.prefixes`: the initial segments of a context.

## Main results

* `ManySorted.Language.Context.realize_comp`, `ManySorted.Language.Context.realize_plug`: a
  composite denotes the composite, and a filled context has the value of its function at the
  value of the filler.
* `ManySorted.Language.Context.exists_toTerm_eq`,
  `ManySorted.Language.Context.toTerm_injective`: a term with one occurrence of the hole is a
  context, in one way.

## Implementation notes

* The quiver is on a synonym of the sorts that records the language and the variables. A match
  on a path gives vertices of the synonym, so each step is stated for a frame between sorts and
  the statement about paths follows by composing.
-/

@[expose] public section

universe u v w x y u' v' w' x'

namespace ManySorted

variable {S : Type u}

/-- The leaves of a term with a hole of sort `s`: a variable, or the hole. -/
inductive HoleVar (D : S → Type x) (s : S) : S → Type (max u x)
  /-- A variable. -/
  | param {s' : S} (d : D s') : HoleVar D s s'
  /-- The hole. -/
  | hole : HoleVar D s s

namespace Signature

variable {X : S → Type w} {Y : S → Type x}

/-- The arguments of a shape under a map of the domains. -/
def Interpret.map (g : ∀ s, X s → Y s) : (σ : Signature S) → σ.Interpret X → σ.Interpret Y
  | .nil, _ => ⟨⟩
  | .of s, a => g s a
  | .prod σ τ, a => (map g σ a.1, map g τ a.2)

/-- The arguments of a shape at every place but one. -/
def Place.Others (X : S → Type w) : {σ : Signature S} → {s : S} → σ.Place s → Type w
  | _, _, .here => PUnit
  | _, _, .left (τ := τ) p => p.Others X × τ.Interpret X
  | _, _, .right (σ := σ) p => σ.Interpret X × p.Others X

/-- The arguments of a shape, from the argument at a place and those at the others. -/
def Place.fill : {σ : Signature S} → {s : S} → (p : σ.Place s) → p.Others X → X s → σ.Interpret X
  | _, _, .here, _, a => a
  | _, _, .left p, o, a => (p.fill o.1 a, o.2)
  | _, _, .right p, o, a => (o.1, p.fill o.2 a)

/-- The arguments at the other places under a map of the domains. -/
def Place.Others.map (g : ∀ s, X s → Y s) :
    {σ : Signature S} → {s : S} → (p : σ.Place s) → p.Others X → p.Others Y
  | _, _, .here, _ => ⟨⟩
  | _, _, .left p, o => (Others.map g p o.1, Interpret.map g _ o.2)
  | _, _, .right p, o => (Interpret.map g _ o.1, Others.map g p o.2)

theorem Interpret.map_map {Z : S → Type y} (g : ∀ s, X s → Y s) (g' : ∀ s, Y s → Z s) :
    ∀ (σ : Signature S) (a : σ.Interpret X),
      Interpret.map g' σ (Interpret.map g σ a) = Interpret.map (fun s x ↦ g' s (g s x)) σ a
  | .nil, _ => rfl
  | .of _, _ => rfl
  | .prod σ τ, a => Prod.ext (map_map g g' σ a.1) (map_map g g' τ a.2)

theorem Place.Others.map_map {Z : S → Type y} (g : ∀ s, X s → Y s) (g' : ∀ s, Y s → Z s) :
    ∀ {σ : Signature S} {s : S} (p : σ.Place s) (o : p.Others X),
      Others.map g' p (Others.map g p o) = Others.map (fun s x ↦ g' s (g s x)) p o
  | _, _, .here, _ => rfl
  | _, _, .left p, o => Prod.ext (map_map g g' p o.1) (Interpret.map_map g g' _ o.2)
  | _, _, .right p, o => Prod.ext (Interpret.map_map g g' _ o.1) (map_map g g' p o.2)

theorem Place.map_fill (g : ∀ s, X s → Y s) : ∀ {σ : Signature S} {s : S} (p : σ.Place s)
    (o : p.Others X) (a : X s), Interpret.map g σ (p.fill o a) = p.fill (Others.map g p o) (g s a)
  | _, _, .here, _, _ => rfl
  | _, _, .left p, o, a => by simp only [fill, Interpret.map, Others.map, map_fill g p]
  | _, _, .right p, o, a => by simp only [fill, Interpret.map, Others.map, map_fill g p]

theorem Place.val_fill : ∀ {σ : Signature S} {s : S} (p : σ.Place s) (o : p.Others X) (a : X s),
    p.val (p.fill o a) = a
  | _, _, .here, _, _ => rfl
  | _, _, .left p, o, a => val_fill p o.1 a
  | _, _, .right p, o, a => val_fill p o.2 a

end Signature

namespace Language

variable {L : Language.{u, v} S} {α : S → Type w} {D : S → Type x}

theorem Term.realize_ofArgs (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) :
    ∀ (σ : Signature S) (a : σ.Interpret fun s ↦ L.Term α (.of s)),
      (Term.ofArgs σ a).realize M ρ = Signature.Interpret.map (fun _ t ↦ t.realize M ρ) σ a
  | .nil, _ => rfl
  | .of _, _ => rfl
  | .prod σ τ, a => Prod.ext (realize_ofArgs M ρ σ a.1) (realize_ofArgs M ρ τ a.2)

/-- A frame from sort `s` to sort `t`: a symbol with result of sort `t`, an argument place of
sort `s`, and terms at its other places. -/
structure Frame (L : Language.{u, v} S) (α : S → Type w) (s t : S) : Type (max u v w) where
  /-- The shape of the arguments of the symbol. -/
  {σ : Signature S}
  /-- The symbol. -/
  func : L.Functions σ t
  /-- The open place. -/
  place : σ.Place s
  /-- The terms at the other places. -/
  others : place.Others fun s ↦ L.Term α (.of s)

/-- The sorts of a language, as the vertices of its quiver of frames. -/
def Frames (_L : Language.{u, v} S) (_α : S → Type w) : Type u := S

instance : Quiver (L.Frames α) := ⟨Frame L α⟩

/-- A context with a hole of sort `s` and a result of sort `t`: a path of frames. -/
abbrev Context (L : Language.{u, v} S) (α : S → Type w) (s t : S) : Type (max u v w) :=
  Quiver.Path (V := L.Frames α) s t

variable {s t r : S}

/-- The term a frame makes of the term at its open place. -/
def Frame.plug (F : Frame L α s t) (d : L.Term α (.of s)) : L.Term α (.of t) :=
  .func F.func (.ofArgs _ (F.place.fill F.others d))

/-- The function a frame denotes: the value of its result in the value at its open place. -/
def Frame.realize (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (F : Frame L α s t) (x : D s) :
    D t :=
  M.funMap F.func (F.place.fill (.map (fun _ t ↦ t.realize M ρ) F.place F.others) x)

theorem Frame.realize_plug (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (F : Frame L α s t)
    (d : L.Term α (.of s)) : (F.plug d).realize M ρ = F.realize M ρ (d.realize M ρ) := by
  simp only [plug, Term.realize, Term.realize_ofArgs, Signature.Place.map_fill, realize]

namespace Context

/-- The term a context makes of the term in its hole. -/
def plug : {t : S} → Context L α s t → L.Term α (.of s) → L.Term α (.of t)
  | _, .nil, d => d
  | _, .cons C F, d => F.plug (plug C d)

/-- The function a context denotes. -/
def realize (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) : {t : S} → Context L α s t → D s → D t
  | _, .nil => id
  | _, .cons C F => F.realize M ρ ∘ realize M ρ C

theorem plug_comp (C : Context L α s t) : ∀ {r : S} (C' : Context L α t r) (d : L.Term α (.of s)),
    plug (C.comp C') d = plug C' (plug C d)
  | _, .nil, _ => rfl
  | _, .cons C' F, d => congrArg F.plug (plug_comp C C' d)

theorem realize_comp (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (C : Context L α s t) :
    ∀ {r : S} (C' : Context L α t r), realize M ρ (C.comp C') = realize M ρ C' ∘ realize M ρ C
  | _, .nil => rfl
  | _, .cons C' F => congrArg (F.realize M ρ ∘ ·) (realize_comp M ρ C C')

theorem realize_plug (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) :
    ∀ {t : S} (C : Context L α s t) (d : L.Term α (.of s)),
      (plug C d).realize M ρ = realize M ρ C (d.realize M ρ)
  | _, .nil, _ => rfl
  | _, .cons C F, d =>
    (Frame.realize_plug M ρ F _).trans (congrArg (F.realize M ρ) (realize_plug M ρ C d))

/-- The constituents that contain the hole, innermost first. -/
def constituents : {t : S} → Context L α s t → L.Term α (.of s) → List (Σ a, L.Term α (.of a))
  | _, .nil, d => [⟨s, d⟩]
  | t, .cons C F, d => constituents C d ++ [⟨t, F.plug (plug C d)⟩]

end Context

/-! ### Terms with one hole -/

variable (s) in
/-- A term over the variables, among the terms with a hole of sort `s`. -/
def Term.param {σ : Signature S} (t : L.Term α σ) : L.Term (HoleVar α s) σ :=
  t.bind fun x ↦ .var (.param x)

/-- The number of occurrences of the hole in a term. -/
def Term.holes : {σ : Signature S} → L.Term (HoleVar α s) σ → ℕ
  | _, .var v => match v with
    | .param _ => 0
    | .hole => 1
  | _, .func _ r => holes r
  | _, .prod a b => holes a + holes b
  | _, .nil => 0

/-- The term with one hole that a context is. -/
def Context.toTerm : {t : S} → Context L α s t → L.Term (HoleVar α s) (.of t)
  | _, .nil => .var .hole
  | _, .cons C F => .func F.func
      (.ofArgs _ (F.place.fill (.map (fun _ t ↦ t.param s) F.place F.others) (toTerm C)))

theorem Term.holes_param : ∀ {σ : Signature S} (t : L.Term α σ), (t.param s).holes = 0
  | _, .var _ => rfl
  | _, .func _ r => holes_param r
  | _, .prod a b => by
    show (a.param s).holes + (b.param s).holes = 0
    rw [holes_param a, holes_param b]
  | _, .nil => rfl

theorem Term.holes_ofArgs_map_param : ∀ (σ : Signature S)
    (a : σ.Interpret fun s ↦ L.Term α (.of s)),
    (Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a)).holes = 0
  | .nil, _ => rfl
  | .of _, a => holes_param a
  | .prod σ τ, a =>
    Nat.add_eq_zero_iff.2 ⟨holes_ofArgs_map_param σ a.1, holes_ofArgs_map_param τ a.2⟩

theorem Term.holes_ofArgs_fill : ∀ {σ : Signature S} {u : S} (p : σ.Place u)
    (o : p.Others fun s ↦ L.Term α (.of s)) (T : L.Term (HoleVar α s) (.of u)),
    (Term.ofArgs σ (p.fill (.map (fun _ t ↦ t.param s) p o) T)).holes = T.holes
  | _, _, .here, _, _ => rfl
  | _, _, .left p, o, T =>
    (congrArg₂ (· + ·) (holes_ofArgs_fill p o.1 T) (holes_ofArgs_map_param _ o.2)).trans
      (Nat.add_zero _)
  | _, _, .right p, o, T =>
    (congrArg₂ (· + ·) (holes_ofArgs_map_param _ o.1) (holes_ofArgs_fill p o.2 T)).trans
      (Nat.zero_add _)

/-- A context has one occurrence of its hole. -/
theorem Context.holes_toTerm : ∀ {t : S} (C : Context L α s t), (toTerm C).holes = 1
  | _, .nil => rfl
  | _, .cons C F => (Term.holes_ofArgs_fill F.place F.others (toTerm C)).trans (holes_toTerm C)

theorem Term.param_ofArgs : ∀ (σ : Signature S) (a : σ.Interpret fun s ↦ L.Term α (.of s)),
    (Term.ofArgs σ a).param s = Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a)
  | .nil, _ => rfl
  | .of _, _ => rfl
  | .prod σ τ, a => by
    show Term.prod ((Term.ofArgs σ a.1).param s) ((Term.ofArgs τ a.2).param s) = _
    rw [param_ofArgs σ a.1, param_ofArgs τ a.2]; rfl

/-- A term without the hole is a term over the variables. -/
theorem Term.exists_eq_param_of_holes_eq_zero {σ : Signature S} (T : L.Term (HoleVar α s) σ)
    (h : T.holes = 0) : ∃ a : σ.Interpret fun s ↦ L.Term α (.of s),
      T = Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a) := by
  induction T with
  | var v =>
    cases v with
    | param x => exact ⟨.var x, rfl⟩
    | hole => exact absurd h Nat.one_ne_zero
  | func f r ih =>
    obtain ⟨a, rfl⟩ := ih h
    exact ⟨.func f (Term.ofArgs _ a), by
      show _ = Term.func f ((Term.ofArgs _ a).param s)
      rw [param_ofArgs]⟩
  | prod a b iha ihb =>
    obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.1 h
    obtain ⟨x, rfl⟩ := iha ha
    obtain ⟨y, rfl⟩ := ihb hb
    exact ⟨(x, y), rfl⟩
  | nil => exact ⟨⟨⟩, rfl⟩

/-- A term with one occurrence of the hole is a context at one place of its shape, with terms over
the variables at the others. -/
theorem Term.exists_context_of_holes_eq_one {σ : Signature S} (T : L.Term (HoleVar α s) σ)
    (h : T.holes = 1) : ∃ (u : S) (p : σ.Place u) (o : p.Others fun s ↦ L.Term α (.of s))
      (C : Context L α s u),
      T = Term.ofArgs σ (p.fill (.map (fun _ t ↦ t.param s) p o) (Context.toTerm C)) := by
  induction T with
  | var v =>
    cases v with
    | param x => exact absurd h Nat.zero_ne_one
    | hole => exact ⟨s, .here, ⟨⟩, .nil, rfl⟩
  | @func σ t f r ih =>
    obtain ⟨u, p, o, C, rfl⟩ := ih h
    exact ⟨t, .here, ⟨⟩, C.cons ⟨f, p, o⟩, rfl⟩
  | prod a b iha ihb =>
    rcases Nat.add_eq_one_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨x, rfl⟩ := exists_eq_param_of_holes_eq_zero a ha
      obtain ⟨u, p, o, C, rfl⟩ := ihb hb
      exact ⟨u, .right p, (x, o), C, rfl⟩
    · obtain ⟨y, rfl⟩ := exists_eq_param_of_holes_eq_zero b hb
      obtain ⟨u, p, o, C, rfl⟩ := iha ha
      exact ⟨u, .left p, (o, y), C, rfl⟩
  | nil => exact absurd h Nat.zero_ne_one

/-- The terms with one occurrence of the hole are the contexts. -/
theorem Context.exists_toTerm_eq (T : L.Term (HoleVar α s) (.of t)) (h : T.holes = 1) :
    ∃ C : Context L α s t, C.toTerm = T := by
  obtain ⟨u, p, o, C, rfl⟩ := T.exists_context_of_holes_eq_one h
  cases p
  exact ⟨C, rfl⟩

/-! ### Uniqueness -/

theorem Term.param_injective : ∀ {σ : Signature S} (t t' : L.Term α σ),
    t.param s = t'.param s → t = t'
  | _, .var _, .var _, h => by cases h; rfl
  | _, .var _, .func _ _, h => by cases h
  | _, .func _ _, .var _, h => by cases h
  | _, .func f r, .func f' r', h => by
    have h' : Term.func f (r.param s) = Term.func f' (r'.param s) := h
    obtain ⟨rfl, hf, hr⟩ := Term.func.inj h'
    cases hf
    rw [param_injective r r' (eq_of_heq hr)]
  | _, .prod a b, .prod a' b', h => by
    have h' : Term.prod (a.param s) (b.param s) = Term.prod (a'.param s) (b'.param s) := h
    injection h' with _ _ ha hb
    rw [param_injective a a' ha, param_injective b b' hb]
  | _, .nil, .nil, _ => rfl

theorem Term.ofArgs_map_param_injective : ∀ (σ : Signature S)
    (a a' : σ.Interpret fun s ↦ L.Term α (.of s)),
    Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a) =
      Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a') → a = a'
  | .nil, _, _, _ => rfl
  | .of _, a, a', h => param_injective a a' h
  | .prod σ τ, a, a', h => by
    have h' : Term.prod (Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a.1))
        (Term.ofArgs τ (Signature.Interpret.map (fun _ t ↦ t.param s) τ a.2)) =
      Term.prod (Term.ofArgs σ (Signature.Interpret.map (fun _ t ↦ t.param s) σ a'.1))
        (Term.ofArgs τ (Signature.Interpret.map (fun _ t ↦ t.param s) τ a'.2)) := h
    injection h' with _ _ h1 h2
    exact Prod.ext (ofArgs_map_param_injective σ _ _ h1) (ofArgs_map_param_injective τ _ _ h2)

/-- A place of a shape with terms over the variables at the others and a term at the place. -/
abbrev Pointed (L : Language.{u, v} S) (α : S → Type w) (s : S) (σ : Signature S) :=
  Σ (u : S) (p : σ.Place u), p.Others (fun s ↦ L.Term α (.of s)) × L.Term (HoleVar α s) (.of u)

/-- The term of a shape that a pointed place is. -/
def Pointed.toTerm {σ : Signature S} (P : Pointed L α s σ) : L.Term (HoleVar α s) σ :=
  Term.ofArgs σ (P.2.1.fill (.map (fun _ t ↦ t.param s) P.2.1 P.2.2.1) P.2.2.2)

theorem Pointed.toTerm_injective : ∀ {σ : Signature S} (P P' : Pointed L α s σ),
    P.2.2.2.holes = 1 → P'.2.2.2.holes = 1 → P.toTerm = P'.toTerm → P = P'
  | _, ⟨_, .here, _, T⟩, ⟨_, .here, _, T'⟩, _, _, h => by
    have h' : T = T' := h
    subst h'; rfl
  | _, ⟨u, .left p, o, T⟩, ⟨u', .left p', o', T'⟩, hT, hT', h => by
    have h' : Term.prod (toTerm ⟨u, p, o.1, T⟩) (Term.ofArgs _ (Signature.Interpret.map _ _ o.2)) =
        Term.prod (toTerm ⟨u', p', o'.1, T'⟩)
          (Term.ofArgs _ (Signature.Interpret.map _ _ o'.2)) := h
    injection h' with _ _ h1 h2
    have e := toTerm_injective ⟨u, p, o.1, T⟩ ⟨u', p', o'.1, T'⟩ hT hT' h1
    have e2 := Term.ofArgs_map_param_injective _ _ _ h2
    obtain ⟨o1, o2⟩ := o
    obtain ⟨o1', o2'⟩ := o'
    cases e
    cases e2
    rfl
  | _, ⟨u, .right p, o, T⟩, ⟨u', .right p', o', T'⟩, hT, hT', h => by
    have h' : Term.prod (Term.ofArgs _ (Signature.Interpret.map _ _ o.1)) (toTerm ⟨u, p, o.2, T⟩) =
        Term.prod (Term.ofArgs _ (Signature.Interpret.map _ _ o'.1))
          (toTerm ⟨u', p', o'.2, T'⟩) := h
    injection h' with _ _ h1 h2
    have e := toTerm_injective ⟨u, p, o.2, T⟩ ⟨u', p', o'.2, T'⟩ hT hT' h2
    have e1 := Term.ofArgs_map_param_injective _ _ _ h1
    obtain ⟨o1, o2⟩ := o
    obtain ⟨o1', o2'⟩ := o'
    cases e
    cases e1
    rfl
  | _, ⟨u, .left p, o, T⟩, ⟨u', .right p', o', T'⟩, hT, _, h => by
    have h' : Term.prod (toTerm ⟨u, p, o.1, T⟩) (Term.ofArgs _ (Signature.Interpret.map _ _ o.2)) =
        Term.prod (Term.ofArgs _ (Signature.Interpret.map _ _ o'.1))
          (toTerm ⟨u', p', o'.2, T'⟩) := h
    injection h' with _ _ h1 _
    have := congrArg Term.holes h1
    rw [show (toTerm ⟨u, p, o.1, T⟩).holes = T.holes from Term.holes_ofArgs_fill p o.1 T, hT,
      Term.holes_ofArgs_map_param] at this
    exact absurd this Nat.one_ne_zero
  | _, ⟨u, .right p, o, T⟩, ⟨u', .left p', o', T'⟩, _, hT', h => by
    have h' : Term.prod (Term.ofArgs _ (Signature.Interpret.map _ _ o.1)) (toTerm ⟨u, p, o.2, T⟩) =
        Term.prod (toTerm ⟨u', p', o'.1, T'⟩)
          (Term.ofArgs _ (Signature.Interpret.map _ _ o'.2)) := h
    injection h' with _ _ h1 _
    have := congrArg Term.holes h1
    rw [show (toTerm ⟨u', p', o'.1, T'⟩).holes = T'.holes from Term.holes_ofArgs_fill p' o'.1 T',
      hT', Term.holes_ofArgs_map_param] at this
    exact absurd this Nat.zero_ne_one

/-- Distinct contexts are distinct terms: a term with one hole is a context in one way. -/
theorem Context.toTerm_injective : ∀ {t : S} (C C' : Context L α s t),
    toTerm C = toTerm C' → C = C'
  | _, .nil, .nil, _ => rfl
  | _, .nil, .cons _ _, h => by cases h
  | _, .cons _ _, .nil, h => by cases h
  | _, .cons (b := b) C ⟨f, p, o⟩, .cons (b := b') C' ⟨f', p', o'⟩, h => by
    have h' : Term.func f (Pointed.toTerm ⟨b, p, o, toTerm C⟩) =
        Term.func f' (Pointed.toTerm ⟨b', p', o', toTerm C'⟩) := h
    obtain ⟨rfl, hf, hr⟩ := Term.func.inj h'
    cases hf
    have e := Pointed.toTerm_injective ⟨b, p, o, toTerm C⟩ ⟨b', p', o', toTerm C'⟩
      (holes_toTerm C) (holes_toTerm C') (eq_of_heq hr)
    injection e with hb e'
    subst hb
    injection (eq_of_heq e') with hp e''
    subst hp
    obtain ⟨rfl, hC⟩ := Prod.mk.inj (eq_of_heq e'')
    rw [toTerm_injective C C' hC]

/-- The values of the leaves of a term with a hole, from the values of the variables and a value
for the hole. -/
def HoleVar.elim (ρ : ∀ {s : S}, α s → D s) (a : D s) : {s' : S} → HoleVar α s s' → D s'
  | _, .param x => ρ x
  | _, .hole => a

theorem Term.realize_param (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (a : D s)
    {σ : Signature S} (t : L.Term α σ) :
    (t.param s).realize M (HoleVar.elim (α := α) (D := D) (s := s) ρ a) = t.realize M ρ :=
  Term.realize_bind M _ t _

theorem Frame.realize_toTerm (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (a : D s) {u : S}
    (F : Frame L α u t) (T : L.Term (HoleVar α s) (.of u)) :
    (Term.func F.func (.ofArgs _ (F.place.fill (.map (fun _ t ↦ t.param s) F.place F.others)
      T))).realize M (HoleVar.elim (α := α) (D := D) (s := s) ρ a) =
      F.realize M ρ (T.realize M (HoleVar.elim (α := α) (D := D) (s := s) ρ a)) := by
  refine congrArg (M.funMap F.func) ?_
  rw [Term.realize_ofArgs, Signature.Place.map_fill, Signature.Place.Others.map_map]
  exact congrArg (fun g ↦ F.place.fill (Signature.Place.Others.map g F.place F.others) _)
    (funext fun _ ↦ funext fun t ↦ Term.realize_param M ρ a t)

/-- The value of a context as a term with one hole is the function the context denotes. -/
theorem Context.realize_toTerm (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) (a : D s) :
    ∀ {t : S} (C : Context L α s t),
      (toTerm C).realize M (HoleVar.elim (α := α) (D := D) (s := s) ρ a) = realize M ρ C a
  | _, .nil => rfl
  | _, .cons C F => (Frame.realize_toTerm M ρ a F (toTerm C)).trans
      (congrArg (F.realize M ρ) (realize_toTerm M ρ a C))

/-! ### The leaves of a term and their contexts -/

/-- The terms at the argument places of a term of a shape. -/
def Term.toArgs : {σ : Signature S} → L.Term α σ → σ.Interpret fun s ↦ L.Term α (.of s)
  | _, .var x => .var x
  | _, .func f r => .func f r
  | _, .prod a b => (toArgs a, toArgs b)
  | _, .nil => ⟨⟩

@[simp]
theorem Term.ofArgs_toArgs : ∀ {σ : Signature S} (t : L.Term α σ), Term.ofArgs σ t.toArgs = t
  | _, .var _ => rfl
  | _, .func _ _ => rfl
  | _, .prod a b => congrArg₂ Term.prod (ofArgs_toArgs a) (ofArgs_toArgs b)
  | _, .nil => rfl

/-- An occurrence of a leaf in a term of a shape: the leaf, its context up to an argument place
of the shape, and the terms at the other places. -/
structure Occurrence (L : Language.{u, v} S) (α : S → Type w) (σ : Signature S) where
  /-- The sort of the leaf. -/
  sort : S
  /-- The leaf. -/
  leaf : α sort
  /-- The sort of the place. -/
  top : S
  /-- The place of the shape in which the leaf occurs. -/
  place : σ.Place top
  /-- The terms at the other places. -/
  others : place.Others fun s ↦ L.Term α (.of s)
  /-- The context of the leaf in the term at the place. -/
  context : Context L α sort top

/-- The term in which a leaf occurs. -/
def Occurrence.toTerm {σ : Signature S} (o : Occurrence L α σ) : L.Term α σ :=
  Term.ofArgs σ (o.place.fill o.others (o.context.plug (.var o.leaf)))

/-- The occurrences of the leaves of a term, left to right. -/
def Term.occurrences : {σ : Signature S} → L.Term α σ → List (Occurrence L α σ)
  | _, .var x => [⟨_, x, _, .here, ⟨⟩, .nil⟩]
  | _, .func (t := t) f r => (occurrences r).map fun o ↦
      ⟨o.sort, o.leaf, t, .here, ⟨⟩,
        Quiver.Path.cons o.context (⟨f, o.place, o.others⟩ : Frame L α o.top t)⟩
  | _, .prod a b =>
    ((occurrences a).map fun o ↦
      ⟨o.sort, o.leaf, o.top, .left o.place, (o.others, b.toArgs), o.context⟩) ++
    (occurrences b).map fun o ↦
      ⟨o.sort, o.leaf, o.top, .right o.place, (a.toArgs, o.others), o.context⟩
  | _, .nil => []

/-- Each occurrence listed for a term is an occurrence in it. -/
theorem Term.toTerm_of_mem_occurrences : ∀ {σ : Signature S} (t : L.Term α σ)
    (o : Occurrence L α σ), o ∈ t.occurrences → o.toTerm = t
  | _, .var _, _, h => by
    obtain rfl := List.mem_singleton.1 h
    rfl
  | _, .func f r, _, h => by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
    exact congrArg (Term.func f) (toTerm_of_mem_occurrences r o ho)
  | _, .prod a b, _, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
      exact congrArg₂ Term.prod (toTerm_of_mem_occurrences a o ho) (ofArgs_toArgs b)
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 h
      exact congrArg₂ Term.prod (ofArgs_toArgs a) (toTerm_of_mem_occurrences b o ho)
  | _, .nil, _, h => absurd h List.not_mem_nil

/-- The leaves of a term of a sort with their contexts, left to right. -/
def Term.leafContexts (d : L.Term α (.of t)) : List (Σ s, α s × Context L α s t) :=
  d.occurrences.map fun
    | ⟨s, x, _, .here, _, C⟩ => ⟨s, x, C⟩

/-- A term is the context of each of its leaves filled with the leaf. -/
theorem Term.plug_of_mem_leafContexts {d : L.Term α (.of t)} {x : α s} {C : Context L α s t}
    (h : (⟨s, x, C⟩ : Σ s, α s × Context L α s t) ∈ d.leafContexts) :
    Context.plug C (.var x) = d := by
  obtain ⟨⟨_, _, _, p, _, _⟩, ho, he⟩ := List.mem_map.1 h
  cases p
  cases he
  exact toTerm_of_mem_occurrences d _ ho

/-- The initial segments of a context, from the hole outwards: the contexts of the hole in the
constituents that contain it. -/
def Context.prefixes : {t : S} → Context L α s t → List (Σ u, Context L α s u)
  | _, .nil => [⟨s, .nil⟩]
  | t, .cons C F => prefixes C ++ [(⟨t, Quiver.Path.cons C F⟩ : Σ u : S, Context L α s u)]

/-! ### Maps of contexts -/

section Map

variable {S' : Type u'} {L' : Language.{u', v'} S'} {α' : S' → Type w'} {D' : S' → Type x'}
  (F : L.Frames α ⥤q L'.Frames α')

/-- A map of frames that commutes with filling, along a map of terms, gives a map of contexts
that does. -/
theorem Context.plug_mapPath (g : ∀ {s : S}, L.Term α (.of s) → L'.Term α' (.of (F.obj s)))
    (hg : ∀ {s t : S} (e : Frame L α s t) (d : L.Term α (.of s)),
      g (e.plug d) = Frame.plug (F.map e) (g d)) :
    ∀ {t : S} (C : Context L α s t) (d : L.Term α (.of s)),
      g (Context.plug C d) = Context.plug (F.mapPath C) (g d)
  | _, .nil, _ => rfl
  | _, .cons C e, d => (hg e _).trans (congrArg (Frame.plug (F.map e)) (plug_mapPath g hg C d))

/-- A map of frames that commutes with the functions they denote, along a map of the domains,
gives a map of contexts that does. -/
theorem Context.realize_mapPath (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s)
    (M' : L'.Structure D') (ρ' : ∀ {s : S'}, α' s → D' s) (k : ∀ {s : S}, D s → D' (F.obj s))
    (hk : ∀ {s t : S} (e : Frame L α s t) (x : D s),
      k (e.realize M ρ x) = Frame.realize M' ρ' (F.map e) (k x)) :
    ∀ {t : S} (C : Context L α s t) (x : D s),
      k (Context.realize M ρ C x) = Context.realize M' ρ' (F.mapPath C) (k x)
  | _, .nil, _ => rfl
  | _, .cons C e, x => (hk e _).trans
      (congrArg (Frame.realize M' ρ' (F.map e)) (realize_mapPath M ρ M' ρ' k hk C x))

/-- The initial segments of the image of a context are the images of its initial segments. -/
theorem Context.prefixes_mapPath : ∀ {t : S} (C : Context L α s t),
    Context.prefixes (F.mapPath C) =
      (Context.prefixes C).map fun p ↦ (⟨F.obj p.1, F.mapPath p.2⟩ : Σ u, Context L' α' (F.obj s) u)
  | _, .nil => rfl
  | t, .cons C e => (congrArg (· ++ [_]) (prefixes_mapPath C)).trans
      (List.map_append (l₁ := Context.prefixes C)
        (l₂ := [(⟨t, Quiver.Path.cons C e⟩ : Σ u : S, Context L α s u)])).symm

end Map

end Language

end ManySorted
