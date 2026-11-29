/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Sublanguage
public import Mathlib.Order.Closure

/-!
# The operations of a structure

Over given domains there is a largest language: its symbols with arguments of a shape and a
result of a sort are all the operations from the arguments to the result. A structure for a
language on the domains is a map of the language into it, and the image of the map is the set of
operations the structure uses.

A term over the argument places of a shape denotes an operation, and the operations that terms
denote are the *derived* operations of the structure, its clone when the terms have no other
variables. Each operation of the structure is derived, an expansion has more derived operations,
and on the sets of operations the derived operations of a set are a closure: the derived
operations of the derived operations are derived. Two structures with the same derived operations
build the same functions from their rules, whatever their rules are.

## Main definitions

* `ManySorted.Language.full`: the language of all operations on given domains.
* `ManySorted.Language.Structure.equivLHom`: structures as maps into it.
* `ManySorted.Language.Structure.operations`, `ManySorted.Language.Structure.derived`: the
  operations a structure uses, and those its terms denote.
* `ManySorted.Language.Sublanguage.derivedClosure`: the derived operations of a set of
  operations, as a closure operator.

## Main results

* `ManySorted.Language.Structure.operations_le_derived`: the operations are derived.
* `ManySorted.Language.Structure.derived_le_of_isExpansionOn`: an expansion has more derived
  operations.
* `ManySorted.Language.Sublanguage.derived_le_derived`: a set of operations derived from another
  has its derived operations derived from it.
-/

@[expose] public section

universe u v w x

namespace ManySorted.Language

variable {S : Type u} {D : S → Type x}

theorem Term.realize_congr {L : Language.{u, v} S} {α : S → Type w} (M : L.Structure D)
    {ρ ρ' : ∀ {s : S}, α s → D s} (h : ∀ {s : S} (a : α s), ρ a = ρ' a) {σ : Signature S}
    (t : L.Term α σ) : t.realize M ρ = t.realize M ρ' := by
  induction t with
  | var a => exact h a
  | func f r ih => simp only [realize, ih]
  | prod a b iha ihb => simp only [realize, iha, ihb]
  | nil => rfl

/-- The language of all operations on the domains `D`. -/
@[reducible] def full (D : S → Type x) : Language.{u, x} S where
  Functions σ t := σ.Interpret D → D t

/-- The structure of the language of all operations: an operation denotes itself. -/
@[instance_reducible] def full.structure (D : S → Type x) : (full D).Structure D where
  funMap f x := f x

section Hom

variable {L : Language.{u, x} S}

/-- A structure, as the map of its language into the language of all operations. -/
def Structure.toLHom (M : L.Structure D) : L →ᴸ full D where
  onFunction _ _ f := M.funMap f

/-- The structures for a language on given domains are the maps of the language into the
language of all operations on them. -/
def Structure.equivLHom : L.Structure D ≃ (L →ᴸ full D) where
  toFun := Structure.toLHom
  invFun φ := φ.reduct (full.structure D)
  left_inv _ := rfl
  right_inv _ := rfl

theorem Structure.toLHom_isExpansionOn (M : L.Structure D) :
    M.toLHom.IsExpansionOn M (full.structure D) :=
  ⟨fun _ _ _ _ ↦ rfl⟩

end Hom

variable {L L' : Language.{u, v} S} (M : L.Structure D) {α : S → Type w}
  (ρ : ∀ {s : S}, α s → D s)

/-- The values of the variables and of the argument places of a shape, at given arguments. -/
def Signature.argEnv {σ : Signature S} (x : σ.Interpret D) {s : S} :
    α s ⊕ σ.Place s → D s
  | .inl a => ρ a
  | .inr p => p.val x

/-- The operation that a term over variables and the argument places of a shape denotes. -/
def Term.toOperation {σ : Signature S} {t : S} (T : L.Term (fun s ↦ α s ⊕ σ.Place s) (.of t)) :
    σ.Interpret D → D t :=
  fun x ↦ T.realize M (Signature.argEnv ρ x)

namespace Structure

/-- The operations a structure uses: those its symbols denote. -/
def operations : Sublanguage (full D) :=
  fun σ t ↦ Set.range (M.funMap (σ := σ) (t := t))

/-- The derived operations of a structure: those its terms denote, the variables having given
values. -/
def derived : Sublanguage (full D) :=
  fun σ t ↦ Set.range (Term.toOperation M ρ (σ := σ) (t := t))

/-- The operations of a structure are derived. -/
theorem operations_le_derived : M.operations ≤ M.derived ρ := by
  rintro σ t _ ⟨f, rfl⟩
  refine ⟨.func f ((Term.places σ).bind fun p ↦ .var (.inr p)), funext fun x ↦ ?_⟩
  simp only [Term.toOperation, Term.realize, Term.realize_bind]
  exact congrArg (M.funMap f) (Term.realize_places M σ x)

variable {M ρ}

/-- An expansion has the derived operations of what it expands. -/
theorem derived_le_of_isExpansionOn {M' : L'.Structure D} {φ : L →ᴸ L'}
    (h : φ.IsExpansionOn M M') : M.derived ρ ≤ M'.derived ρ := by
  rintro σ t _ ⟨T, rfl⟩
  exact ⟨φ.onTerm T, funext fun x ↦ LHom.realize_onTerm h _ T⟩

end Structure

namespace Sublanguage

variable (K K' : Sublanguage (full D)) {α : S → Type w} (ρ : ∀ {s : S}, α s → D s)

/-- The structure of a set of operations: an operation denotes itself. -/
@[instance_reducible] def «structure» : K.toLanguage.Structure D :=
  K.incl.reduct (full.structure D)

/-- The operations derived from a set of operations: those that terms over the set denote. -/
def derived : Sublanguage (full D) :=
  K.structure.derived ρ

/-- A set of operations is among the operations derived from it. -/
theorem le_derived : K ≤ K.derived ρ := by
  refine le_trans ?_ (K.structure.operations_le_derived ρ)
  intro σ t f hf
  exact ⟨⟨f, hf⟩, rfl⟩

variable {K K' ρ}

private theorem exists_term_of_le {L : Language.{u, v} S} {M : L.Structure D}
    (h : K ≤ M.derived ρ) {σ : Signature S} :
    ∀ {σ' : Signature S} (T : K.toLanguage.Term (fun s ↦ α s ⊕ σ.Place s) σ'),
      ∃ T' : L.Term (fun s ↦ α s ⊕ σ.Place s) σ', ∀ x : σ.Interpret D,
        T'.realize M (Signature.argEnv ρ x) =
          T.realize K.structure (Signature.argEnv ρ x)
  | _, .var v => ⟨.var v, fun _ ↦ rfl⟩
  | _, .func (σ := σ') ⟨g, hg⟩ r => by
    obtain ⟨r', hr'⟩ := exists_term_of_le h r
    obtain ⟨Tg, hTg⟩ := h _ _ hg
    refine ⟨Tg.bind fun {s} v ↦
      match v with
      | .inl a => .var (.inl a)
      | .inr p => Term.proj p r', fun x ↦ ?_⟩
    rw [Term.realize_bind]
    show _ = g (r.realize K.structure (Signature.argEnv ρ x))
    rw [← hTg, ← hr' x]
    exact Term.realize_congr _ (fun v ↦ by
      cases v with
      | inl a => rfl
      | inr p => exact Term.realize_proj _ _ r' p) Tg
  | _, .prod a b => by
    obtain ⟨a', ha⟩ := exists_term_of_le h a
    obtain ⟨b', hb⟩ := exists_term_of_le h b
    exact ⟨.prod a' b', fun x ↦ Prod.ext (ha x) (hb x)⟩
  | _, .nil => ⟨.nil, fun _ ↦ rfl⟩

/-- The operations derived from a set of derived operations of a structure are derived
operations of the structure. -/
theorem derived_le_structure_derived {L : Language.{u, v} S} {M : L.Structure D}
    (h : K ≤ M.derived ρ) : K.derived ρ ≤ M.derived ρ := by
  rintro σ t _ ⟨T, rfl⟩
  obtain ⟨T', hT'⟩ := exists_term_of_le h T
  exact ⟨T', funext hT'⟩

/-- The operations derived from a set that is derived from another are derived from the
other. -/
theorem derived_le_derived (h : K ≤ K'.derived ρ) : K.derived ρ ≤ K'.derived ρ :=
  derived_le_structure_derived h

variable (ρ) in
/-- The derived operations of a set of operations, as a closure operator on the sets of
operations: its closed sets are the sets closed under derivation, the clones when the terms have
no variables of their own. -/
def derivedClosure : ClosureOperator (Sublanguage (full D)) :=
  .mk₂ (fun K ↦ K.derived ρ) (fun K ↦ K.le_derived ρ) fun _ _ h ↦ derived_le_derived h

@[simp]
theorem derivedClosure_apply : derivedClosure ρ K = K.derived ρ :=
  rfl

end Sublanguage

namespace Structure

variable {L : Language.{u, v} S} (M : L.Structure D) {α : S → Type w}

/-- A term of a language, as a term over the operations its symbols denote. -/
def operationsTerm {V : S → Type w} : {σ : Signature S} → L.Term V σ →
    M.operations.toLanguage.Term V σ
  | _, .var v => .var v
  | _, .func f r => .func ⟨M.funMap f, f, rfl⟩ (operationsTerm r)
  | _, .prod a b => .prod (operationsTerm a) (operationsTerm b)
  | _, .nil => .nil

theorem realize_operationsTerm {V : S → Type w} (η : ∀ {s : S}, V s → D s) :
    ∀ {σ : Signature S} (T : L.Term V σ),
      (M.operationsTerm T).realize M.operations.structure η = T.realize M η
  | _, .var _ => rfl
  | _, .func f r => congrArg (M.funMap f) (realize_operationsTerm η r)
  | _, .prod a b => Prod.ext (realize_operationsTerm η a) (realize_operationsTerm η b)
  | _, .nil => rfl

/-- The derived operations of a structure are those derived from its operations: they depend on
the operations the structure uses and not on its language. -/
theorem derived_operations (ρ : ∀ {s : S}, α s → D s) :
    M.operations.derived ρ = M.derived ρ :=
  le_antisymm (Sublanguage.derived_le_structure_derived (M.operations_le_derived ρ)) (by
    rintro σ t _ ⟨T, rfl⟩
    exact ⟨M.operationsTerm T, funext fun x ↦ M.realize_operationsTerm _ T⟩)

/-- Two structures that use the same operations have the same derived operations. -/
theorem derived_eq_of_operations_eq {L' : Language.{u, v} S} {M' : L'.Structure D}
    (h : M.operations = M'.operations) (ρ : ∀ {s : S}, α s → D s) :
    M.derived ρ = M'.derived ρ := by
  rw [← derived_operations, ← derived_operations, h]

end Structure

end ManySorted.Language
