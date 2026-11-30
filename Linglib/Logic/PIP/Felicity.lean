module

public import Linglib.Logic.PIP.Semantics
public import Linglib.Logic.Trivalent.Quantifier

/-!
# Felicity of PIP formulas

This file defines the felicity operator `F` on the terms and formulas of PIP. Felicity is
independent of truth, and the truth of a first conjunct may satisfy the presuppositions of the
second. Read as one trivalent value, undefined where a formula is infelicitous, truth and felicity
compose by Peters' Middle Kleene connectives and the Weak Kleene quantifiers. Two formulas are
intersubstitutable when they agree in truth and felicity in every model and have the same local
variables and label definitions.

## Main definitions

* `PIP.Expr.Felicitous`: the felicity operator `F`.
* `PIP.Formula.toTrivalent`: truth and felicity as one trivalent value.
* `PIP.Formula.Intersubstitutable`: sameness of meaning.

## Main statements

* `PIP.Expr.felicitous_of_presupFree`: every infelicity traces to a presupposition.
* `PIP.Expr.dependsOn_felicitous`: felicity depends only on the variables occurring in an
  expression.
* `PIP.Formula.toTrivalent_conj`, `PIP.Formula.toTrivalent_ex`: conjunction is Middle Kleene
  and existential quantification Weak Kleene.

## Implementation notes

`Expr.Felicitous` is the presuppositional condition on the felicity of a discourse. PIP also
requires a discourse to have a translation, `Formula.HasDiscourseTranslation` in `Syntax.lean`, and
the translation to have no free variables, which is not modelled here. A label is interpreted by
expanding it (`Formula.expand`) before evaluation, and a label left unexpanded is false and
infelicitous. A meaning in PIP takes a label assignment as an argument, which plays no role on
formulas without label uses, so intersubstitutability quantifies over models and assignments only.

## References

* [keshet-abney-2024]
* [abney-keshet-2025]
* [karttunen-1974-presupposition]
* [peters-1979]
* [blamey-1986]
-/

@[expose] public section

namespace PIP

universe u v w

variable {V : Type u} {L : Type v} {P : ℕ → Type w} {α : Type*}

section Felicity

variable [DecidableEq V]

/-- The felicity operator ((33)–(37) and (39d)–(39f) of [abney-keshet-2025]): `e|ψ` needs `e`
and `ψ` felicitous and `ψ` true, and a conjunction its first conjunct felicitous and, where that
conjunct is true, its second; abstraction, summation and quantification need their bodies
felicitous for every value of the variables they bind, and the other constructions their
parts. -/
def Expr.Felicitous (M : Model P α) (g : V → Set α) : ∀ {k : Kind}, Expr V L P k → Prop
  | _, .var _ => True
  | _, .bvar _ => True
  | _, .abs x φ => ∀ X, φ.Felicitous M (Function.update g x X)
  | _, .sigma x φ => ∀ X, ¬ (φ.locals.filter (· ≠ x)).foldr CylindricAlgebra.cyl
      (fun g' ↦ ¬ φ.Felicitous M g') (Function.update g x X)
  | _, .inter s t => s.Felicitous M g ∧ t.Felicitous M g
  | _, .empty => True
  | _, .top => True
  | _, .atom _ w ts => w.Felicitous M g ∧ ∀ i, (ts i).Felicitous M g
  | _, .rel _ ts => ∀ i, (ts i).Felicitous M g
  | _, .neg φ => φ.Felicitous M g
  | _, .conj φ ψ => φ.Felicitous M g ∧ (Formula.Realize M g φ → ψ.Felicitous M g)
  | _, .ex x φ => ∀ X, φ.Felicitous M (Function.update g x X)
  | _, .labelDef _ _ => True
  | _, .label _ => False
  | _, .presup e ψ => e.Felicitous M g ∧ ψ.Felicitous M g ∧ Formula.Realize M g ψ

variable (M : Model P α) (g : V → Set α)

@[simp] theorem Term.felicitous_var (x : V) : Expr.Felicitous M g (.var x : Term V L P) :=
  trivial

@[simp] theorem Term.felicitous_bvar (x : V) : Expr.Felicitous M g (.bvar x : Term V L P) :=
  trivial

@[simp] theorem Term.felicitous_empty : Expr.Felicitous M g (.empty : Term V L P) := trivial

@[simp] theorem Term.felicitous_inter (s t : Term V L P) :
    Expr.Felicitous M g (.inter s t) ↔ s.Felicitous M g ∧ t.Felicitous M g := Iff.rfl

@[simp] theorem Expr.felicitous_presup {k : Kind} (e : Expr V L P k) (ψ : Formula V L P) :
    Expr.Felicitous M g (.presup e ψ) ↔
      e.Felicitous M g ∧ ψ.Felicitous M g ∧ Formula.Realize M g ψ := Iff.rfl

@[simp] theorem Term.felicitous_abs (x : V) (φ : Formula V L P) :
    Expr.Felicitous M g (.abs x φ) ↔ ∀ X, φ.Felicitous M (Function.update g x X) :=
  Iff.rfl

theorem Term.felicitous_sigma (x : V) (φ : Formula V L P) :
    Expr.Felicitous M g (.sigma x φ) ↔
      ∀ g', Set.EqOn g' g {y | y ∉ φ.locals ∧ y ≠ x} → φ.Felicitous M g' := by
  rw [show {y | y ∉ φ.locals ∧ y ≠ x} = {y | y ∉ x :: φ.locals.filter (· ≠ x)} by
    ext y; simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_filter]; grind]
  have := (CylindricAlgebra.exists_and_foldr_cyl_update_iff (g := g) (q := fun _ ↦ True)
    (p := fun g' ↦ ¬ φ.Felicitous M g') (i := x) (l := φ.locals.filter (· ≠ x)) (by simp)).not
  simpa only [Expr.Felicitous, true_and, not_exists, not_and, not_not] using this

theorem Term.felicitous_sigma_of_forall {x : V} {φ : Formula V L P}
    (h : ∀ g, φ.Felicitous M g) : Expr.Felicitous M g (.sigma x φ) :=
  (Term.felicitous_sigma M g x φ).2 fun _ _ ↦ h _

@[simp] theorem Term.felicitous_sgPronoun (x : V) (φ : Formula V L P) :
    Expr.Felicitous M g (Term.sgPronoun x φ) ↔
      Expr.Felicitous M g (.sigma x φ) ∧ ∃ a, Term.realize M g (.sigma x φ) = {a} :=
  ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨a, Fin.forall_fin_one.2 a, c⟩⟩

@[simp] theorem Term.felicitous_modalBase (acc : P 1) (w u : V) :
    Expr.Felicitous M g (Term.modalBase acc w u : Term V L P) :=
  Term.felicitous_sigma_of_forall M g fun _ ↦ ⟨trivial, Fin.forall_fin_one.2 trivial⟩

@[simp] theorem Formula.felicitous_top : Expr.Felicitous M g (.top : Formula V L P) := trivial

@[simp] theorem Formula.felicitous_atom {n : ℕ} (r : P n) (w : Term V L P)
    (ts : Fin n → Term V L P) :
    Expr.Felicitous M g (.atom r w ts) ↔ w.Felicitous M g ∧ ∀ i, (ts i).Felicitous M g :=
  Iff.rfl

theorem Formula.felicitous_rel {n : ℕ} (R : LogicalRel n) (ts : Fin n → Term V L P) :
    Expr.Felicitous M g (.rel R ts) ↔ ∀ i, (ts i).Felicitous M g := Iff.rfl

@[simp] theorem Formula.felicitous_eq (s t : Term V L P) :
    Expr.Felicitous M g (.eq s t) ↔ s.Felicitous M g ∧ t.Felicitous M g := Fin.forall_fin_two

@[simp] theorem Formula.felicitous_subset (s t : Term V L P) :
    Expr.Felicitous M g (.subset s t) ↔ s.Felicitous M g ∧ t.Felicitous M g := Fin.forall_fin_two

@[simp] theorem Formula.felicitous_mem (s t : Term V L P) :
    Expr.Felicitous M g (.mem s t) ↔ s.Felicitous M g ∧ t.Felicitous M g := Fin.forall_fin_two

@[simp] theorem Formula.felicitous_sg (t : Term V L P) :
    Expr.Felicitous M g (.sg t) ↔ t.Felicitous M g := Fin.forall_fin_one

@[simp] theorem Formula.felicitous_pl (t : Term V L P) :
    Expr.Felicitous M g (.pl t) ↔ t.Felicitous M g := Fin.forall_fin_one

@[simp] theorem Formula.felicitous_neg (φ : Formula V L P) :
    Expr.Felicitous M g (.neg φ) ↔ φ.Felicitous M g := Iff.rfl

@[simp] theorem Formula.felicitous_conj (φ ψ : Formula V L P) :
    Expr.Felicitous M g (.conj φ ψ) ↔
      φ.Felicitous M g ∧ (Formula.Realize M g φ → ψ.Felicitous M g) := Iff.rfl

@[simp] theorem Formula.felicitous_ex (x : V) (φ : Formula V L P) :
    Expr.Felicitous M g (.ex x φ) ↔ ∀ X, φ.Felicitous M (Function.update g x X) :=
  Iff.rfl

@[simp] theorem Formula.felicitous_labelDef (X : L) (φ : Formula V L P) :
    Expr.Felicitous M g (.labelDef X φ) := trivial

@[simp] theorem Formula.felicitous_label (X : L) :
    Expr.Felicitous M g (.label X : Formula V L P) ↔ False := Iff.rfl

/-- Every infelicity traces to a presupposition: an expression without
presuppositions is felicitous. -/
theorem Expr.felicitous_of_presupFree :
    ∀ {k : Kind} (e : Expr V L P k), e.PresupFree → ∀ g, e.Felicitous M g
  | _, .var _, _, _ => trivial
  | _, .bvar _, _, _ => trivial
  | _, .abs _ φ, h, _ => fun _ ↦ Expr.felicitous_of_presupFree φ h _
  | _, .sigma _ φ, h, _ => fun _ hc ↦
      have ⟨g', _, hn⟩ := CylindricAlgebra.foldr_cyl_apply.1 hc
      hn (Expr.felicitous_of_presupFree φ h g')
  | _, .inter s t, h, g =>
      ⟨Expr.felicitous_of_presupFree s h.1 g, Expr.felicitous_of_presupFree t h.2 g⟩
  | _, .empty, _, _ => trivial
  | _, .top, _, _ => trivial
  | _, .atom _ w ts, h, g =>
      ⟨Expr.felicitous_of_presupFree w h.1 g,
        fun i => Expr.felicitous_of_presupFree (ts i) (h.2 i) g⟩
  | _, .rel _ ts, h, g => fun i => Expr.felicitous_of_presupFree (ts i) (h i) g
  | _, .neg φ, h, g => Expr.felicitous_of_presupFree φ h g
  | _, .conj φ ψ, h, g =>
      ⟨Expr.felicitous_of_presupFree φ h.1 g, fun _ => Expr.felicitous_of_presupFree ψ h.2 g⟩
  | _, .ex _ φ, h, _ => fun _ ↦ Expr.felicitous_of_presupFree φ h _
  | _, .labelDef _ _, _, _ => trivial
  | _, .label _, h, _ => h.elim
  | _, .presup _ _, h, _ => h.elim

/-- Felicity depends only on the variables occurring in an expression. -/
theorem Expr.dependsOn_felicitous :
    ∀ {k : Kind} (e : Expr V L P k),
      _root_.DependsOn (fun g : V → Set α ↦ e.Felicitous M g) e.vars
  | _, .var _ => fun _ _ _ ↦ rfl
  | _, .bvar _ => fun _ _ _ ↦ rfl
  | _, .abs x φ => fun _ _ h ↦ forall_congr fun X ↦
      (Expr.dependsOn_felicitous φ).comp_update x X fun i hi ↦ h i (Set.mem_insert_of_mem x hi.1)
  | _, .sigma x φ => fun _ _ h ↦ forall_congr fun X ↦ congrArg Not <|
      (DependsOn.foldr_cyl (fun _ _ h' ↦ congrArg Not (Expr.dependsOn_felicitous φ h'))
        _).comp_update x X fun i hi ↦ h i (Set.mem_insert_of_mem x hi.1.1)
  | _, .inter s t => fun _ _ h ↦ congrArg₂ And
      (Expr.dependsOn_felicitous s fun i hi ↦ h i (.inl hi))
      (Expr.dependsOn_felicitous t fun i hi ↦ h i (.inr hi))
  | _, .empty => fun _ _ _ ↦ rfl
  | _, .top => fun _ _ _ ↦ rfl
  | _, .atom _ w ts => fun _ _ h ↦ congrArg₂ And
      (Expr.dependsOn_felicitous w fun i hi ↦ h i (.inl hi))
      (forall_congr fun j ↦ Expr.dependsOn_felicitous (ts j) fun i hi ↦
        h i (.inr (Set.mem_iUnion.2 ⟨j, hi⟩)))
  | _, .rel _ ts => fun _ _ h ↦ forall_congr fun j ↦
      Expr.dependsOn_felicitous (ts j) fun i hi ↦ h i (Set.mem_iUnion.2 ⟨j, hi⟩)
  | _, .neg φ => Expr.dependsOn_felicitous φ
  | _, .conj φ ψ => fun _ _ h ↦ congrArg₂ And
      (Expr.dependsOn_felicitous φ fun i hi ↦ h i (.inl hi))
      (implies_congr (Expr.dependsOn_realize M φ .unit fun i hi ↦ h i (.inl hi))
        (Expr.dependsOn_felicitous ψ fun i hi ↦ h i (.inr hi)))
  | _, .ex x φ => fun _ _ h ↦ forall_congr fun X ↦
      (Expr.dependsOn_felicitous φ).comp_update x X fun i hi ↦ h i (Set.mem_insert_of_mem x hi.1)
  | _, .labelDef _ _ => fun _ _ _ ↦ rfl
  | _, .label _ => fun _ _ _ ↦ rfl
  | _, .presup e ψ => fun _ _ h ↦ congrArg₂ And
      (Expr.dependsOn_felicitous e fun i hi ↦ h i (.inl hi))
      (congrArg₂ And (Expr.dependsOn_felicitous ψ fun i hi ↦ h i (.inr hi))
        (Expr.dependsOn_realize M ψ .unit fun i hi ↦ h i (.inr hi)))

/-- With a presupposition-free presupposition, `e|ψ` is felicitous iff `e` is and `ψ` is true,
the clause (41) of [keshet-abney-2024]. -/
theorem Expr.felicitous_presup_of_presupFree {k : Kind} (e : Expr V L P k) {ψ : Formula V L P}
    (hψ : ψ.PresupFree) :
    Expr.Felicitous M g (.presup e ψ) ↔ e.Felicitous M g ∧ Formula.Realize M g ψ :=
  and_congr_right' <| and_iff_right <| ψ.felicitous_of_presupFree M hψ g

/-! ### Derived clauses -/

@[simp] theorem Formula.felicitous_disj (φ ψ : Formula V L P) :
    Expr.Felicitous M g (φ.disj ψ) ↔
      φ.Felicitous M g ∧ (¬ Formula.Realize M g φ → ψ.Felicitous M g) := Iff.rfl

@[simp] theorem Formula.felicitous_impl (φ ψ : Formula V L P) :
    Expr.Felicitous M g (φ.impl ψ) ↔
      φ.Felicitous M g ∧ (Formula.Realize M g φ → ψ.Felicitous M g) := Iff.rfl

@[simp] theorem Formula.felicitous_iff (φ ψ : Formula V L P) :
    Expr.Felicitous M g (φ.iff ψ) ↔ φ.Felicitous M g ∧ ψ.Felicitous M g := by
  show Expr.Felicitous M g ((φ.impl ψ).conj (ψ.impl φ)) ↔ _
  simp only [felicitous_conj, felicitous_impl, realize_impl]
  tauto

@[simp] theorem Formula.felicitous_all (x : V) (φ : Formula V L P) :
    Expr.Felicitous M g (Formula.all x φ) ↔ ∀ X, φ.Felicitous M (Function.update g x X) :=
  Formula.felicitous_ex M g x (.neg φ)

@[simp] theorem Formula.felicitous_some (s t : Term V L P) :
    Expr.Felicitous M g (Formula.some s t) ↔ s.Felicitous M g ∧ t.Felicitous M g :=
  show Expr.Felicitous M g (.eq (.inter s t) .empty) ↔ _ from
    Fin.forall_fin_two.trans (and_true _).to_iff

/-! ### Truth and felicity as one trivalent value -/

open Classical in
/-- The trivalent value of a formula: undefined where it is infelicitous, and its truth value
elsewhere. -/
noncomputable def Formula.toTrivalent (φ : Formula V L P) : Trivalent :=
  if φ.Felicitous M g then Trivalent.ofProp (Formula.Realize M g φ) else .undefined

variable {M g} {φ ψ : Formula V L P}

@[simp] theorem Formula.toTrivalent_eq_undefined_iff :
    φ.toTrivalent M g = .undefined ↔ ¬ φ.Felicitous M g := by
  unfold toTrivalent; split_ifs <;> simp_all

@[simp] theorem Formula.toTrivalent_eq_true_iff :
    φ.toTrivalent M g = .true ↔ φ.Felicitous M g ∧ Formula.Realize M g φ := by
  unfold toTrivalent; split_ifs <;> simp_all

@[simp] theorem Formula.toTrivalent_eq_false_iff :
    φ.toTrivalent M g = .false ↔ φ.Felicitous M g ∧ ¬ Formula.Realize M g φ := by
  unfold toTrivalent; split_ifs <;> simp_all

variable (M g)

@[simp] theorem Formula.toTrivalent_top :
    Formula.toTrivalent M g (.top : Formula V L P) = .true := by
  simp

theorem Formula.toTrivalent_neg : Formula.toTrivalent M g (.neg φ) = (φ.toTrivalent M g)ᶜ :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

/-- Conjunction is Peters' Middle Kleene conjunction ([keshet-abney-2024], fn. 21). -/
theorem Formula.toTrivalent_conj :
    Formula.toTrivalent M g (.conj φ ψ) = (φ.toTrivalent M g).meetMiddle (ψ.toTrivalent M g) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp; tauto) (by simp; tauto)

theorem Formula.toTrivalent_disj :
    (φ.disj ψ).toTrivalent M g = (φ.toTrivalent M g).joinMiddle (ψ.toTrivalent M g) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp; tauto) (by simp; tauto)

theorem Formula.toTrivalent_impl :
    (φ.impl ψ).toTrivalent M g = ((φ.toTrivalent M g)ᶜ).joinMiddle (ψ.toTrivalent M g) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp; tauto) (by simp; tauto)

/-- A presupposition is the transplication of [blamey-1986]: `e|ψ` is undefined unless `ψ` is
true, and otherwise has the value of `e`. -/
theorem Formula.toTrivalent_presup :
    Formula.toTrivalent M g (.presup φ ψ) =
      (ψ.toTrivalent M g).transplication (φ.toTrivalent M g) := by
  rw [Trivalent.transplication_eq_ite]
  split_ifs with h
  · exact Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp_all) (by simp_all)
  · simp_all

/-- Existential quantification is Weak Kleene: a presupposition projects universally from its
scope. -/
theorem Formula.toTrivalent_ex (x : V) :
    Formula.toTrivalent M g (.ex x φ) =
      Trivalent.existsWeak fun X => φ.toTrivalent M (Function.update g x X) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) <| by
    simp only [toTrivalent_eq_true_iff, felicitous_ex, realize_ex,
      Trivalent.existsWeak_eq_true_iff, ne_eq, toTrivalent_eq_undefined_iff, not_not]
    exact ⟨fun ⟨hF, X, hX⟩ => ⟨hF, X, hF X, hX⟩, fun ⟨hF, X, _, hX⟩ => ⟨hF, X, hX⟩⟩

theorem Formula.toTrivalent_all (x : V) :
    (Formula.all x φ).toTrivalent M g =
      Trivalent.forallWeak fun X => φ.toTrivalent M (Function.update g x X) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) <| by
    simp only [toTrivalent_eq_true_iff, felicitous_all, realize_all,
      Trivalent.forallWeak_eq_true_iff]
    exact ⟨fun ⟨hF, hT⟩ X => ⟨hF X, hT X⟩, fun h => ⟨fun X => (h X).1, fun X => (h X).2⟩⟩

theorem Formula.toTrivalent_surjective :
    Function.Surjective (Formula.toTrivalent M g : Formula V L P → Trivalent)
  | .undefined => ⟨.presup .top (.neg .top), by simp⟩
  | .false => ⟨.neg .top, by simp⟩
  | .true => ⟨.top, by simp⟩

end Felicity

/-! ### Meanings -/

section Meanings

variable [DecidableEq V]

variable (α) in
/-- Two formulas are intersubstitutable, having the same meaning ((40)–(41) of
[abney-keshet-2025]), when they agree in truth and felicity in every model with atoms `α` under
every assignment and have the same local variables and label definitions. -/
def Formula.Intersubstitutable (φ ψ : Formula V L P) : Prop :=
  (∀ (M : Model P α) g, (Formula.Realize M g φ ↔ Formula.Realize M g ψ) ∧
    (φ.Felicitous M g ↔ ψ.Felicitous M g)) ∧
  (∀ x, x ∈ φ.locals ↔ x ∈ ψ.locals) ∧ ∀ d, d ∈ φ.defs ↔ d ∈ ψ.defs

namespace Formula.Intersubstitutable

variable {φ ψ χ : Formula V L P}

@[refl] protected theorem refl (φ : Formula V L P) : φ.Intersubstitutable α φ :=
  ⟨fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

@[symm] protected theorem symm (h : φ.Intersubstitutable α ψ) : ψ.Intersubstitutable α φ :=
  ⟨fun M g => ⟨(h.1 M g).1.symm, (h.1 M g).2.symm⟩, fun x => (h.2.1 x).symm,
    fun d => (h.2.2 d).symm⟩

@[trans] protected theorem trans (h : φ.Intersubstitutable α ψ) (h' : ψ.Intersubstitutable α χ) :
    φ.Intersubstitutable α χ :=
  ⟨fun M g => ⟨(h.1 M g).1.trans (h'.1 M g).1, (h.1 M g).2.trans (h'.1 M g).2⟩,
    fun x => (h.2.1 x).trans (h'.2.1 x), fun d => (h.2.2 d).trans (h'.2.2 d)⟩

end Formula.Intersubstitutable

end Meanings

end PIP
