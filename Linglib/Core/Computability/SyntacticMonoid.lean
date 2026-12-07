/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.SyntacticMonoid`, extending
`Mathlib.Computability.MyhillNerode`'s residual program to the two-sided
congruence.
-/
module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Data.Set.Finite.Range
public import Linglib.Core.Computability.TransitionMonoid
public import Linglib.Core.GroupTheory.Congruence.Syntactic
public import Linglib.Core.Algebra.Group.Subquotient
public import Linglib.Core.Algebra.FreeMonoid.Basic
public import Linglib.Core.Computability.Language
public import Linglib.Core.Computability.MyhillNerode

/-!
# The syntactic monoid of a language

The *syntactic congruence* of a language `L` over `α` relates two words `u` and `v` of the free
monoid when no two-sided context distinguishes them, that is when
`x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L` for all words `x` and `y`. The *syntactic monoid* of `L` is the
quotient of `FreeMonoid α` by this congruence. A homomorphism `φ` from the free monoid *recognizes*
`L` when `L` is the inverse image of a set under `φ`.

This file shows that the syntactic monoid is the smallest monoid recognizing `L`, that it is the
transition monoid of the automaton of left quotients of `L`, and that it is finite exactly when
`L` is regular.

A congruence `c` of the free monoid *saturates* `L` when `L` is a union of classes of `c`. The
languages that `c` saturates form a Boolean algebra closed under quotients by words.

## Main definitions

* `Language.syntacticCon`: the syntactic congruence of a language.
* `Language.SyntacticMonoid`, `Language.toSyntacticMonoid`: the syntactic monoid and the
  homomorphism from the free monoid onto it.
* `Language.syntacticClass`: the class of a word in the syntactic monoid.
* `Language.Recognizes`: a homomorphism from the free monoid recognizes a language.
* `Language.syntacticMonoidEquivTransitionMonoid`: the syntactic monoid of `L` is the transition
  monoid of the automaton of left quotients of `L`.
* `Con.languages`: the Boolean algebra of languages that a congruence saturates.

## Main results

* `Language.syntacticCon_iff`: two words are syntactically congruent exactly when no two-sided
  context distinguishes them.
* `Language.recognizes_iff_ker_le`: a homomorphism recognizes `L` exactly when its kernel is
  contained in the syntactic congruence of `L`.
* `Language.exists_recognizes_iff_isSubquotient`: a monoid recognizes `L` exactly when the
  syntactic monoid of `L` is a subquotient of it.
* `Language.syntacticCon_accepts_eq_ker_transitionHom`: in a DFA whose states are all reachable
  and pairwise distinguishable, two words are syntactically congruent exactly when they induce the
  same transformation of the states.
* `Language.isRegular_iff_finite_syntacticMonoid`: a language is regular exactly when its
  syntactic monoid is finite.
* `Language.subsingleton_syntacticMonoid_iff`: the syntactic monoid is trivial exactly when the
  language is empty or full.
* `Con.isRegular_of_mem_languages`: a language saturated by a congruence of finite index is
  regular.
* `FreeMonoid.mem_languages_kerCon`: the congruence of a test map `g` saturates a language exactly
  when two words with the same value under `g` are both in it or both outside it.
* `Con.languages_inf`: when `c` has finite index, the languages saturated by `c ⊓ d` are the
  Boolean combinations of the languages saturated by `c` and those saturated by `d`.

## References

* [pin-mfa]
-/

@[expose] public section

namespace Language

variable {α : Type*} {L : Language α}

/-! ### The syntactic congruence and monoid -/

/-- The *syntactic congruence* of `L` is the syntactic congruence of its words in the free
monoid. -/
def syntacticCon (L : Language α) : Con (FreeMonoid α) := Con.syntactic (FreeMonoid.toList ⁻¹' L)

theorem syntacticCon_iff {u v : FreeMonoid α} :
    L.syntacticCon u v ↔ ∀ x y : List α, x ++ u.toList ++ y ∈ L ↔ x ++ v.toList ++ y ∈ L :=
  (Con.syntactic_iff (M := FreeMonoid α)).trans
    ⟨fun h x y ↦ by simpa using h (.ofList x) (.ofList y),
      fun h x y ↦ by simpa using h x.toList y.toList⟩

theorem syntacticCon_iff_leftQuotient {u v : FreeMonoid α} :
    L.syntacticCon u v ↔
      ∀ x, L.leftQuotient (x ++ u.toList) = L.leftQuotient (x ++ v.toList) :=
  syntacticCon_iff.trans <| forall_congr' fun _ ↦
    (Set.ext_iff (a := L.leftQuotient _) (b := L.leftQuotient _)).symm

/-- The *syntactic monoid* of `L` is the quotient of `FreeMonoid α` by the syntactic congruence. -/
abbrev SyntacticMonoid (L : Language α) := (syntacticCon L).Quotient

/-- The *syntactic morphism* of `L` projects `FreeMonoid α` onto the syntactic monoid. -/
def toSyntacticMonoid (L : Language α) : FreeMonoid α →* L.SyntacticMonoid := (syntacticCon L).mk'

theorem toSyntacticMonoid_eq_iff {u v : FreeMonoid α} :
    L.toSyntacticMonoid u = L.toSyntacticMonoid v ↔ L.syntacticCon u v :=
  Con.eq _

theorem ker_toSyntacticMonoid (L : Language α) : Con.ker L.toSyntacticMonoid = L.syntacticCon :=
  Con.mk'_ker _

/-! ### The syntactic class of a word -/

/-- The *syntactic class* of a word `w` is its image in the syntactic monoid. -/
def syntacticClass (L : Language α) (w : List α) : L.SyntacticMonoid :=
  L.toSyntacticMonoid (FreeMonoid.ofList w)

@[simp] theorem syntacticClass_nil (L : Language α) : L.syntacticClass [] = 1 := map_one _

@[simp] theorem syntacticClass_append (L : Language α) (u v : List α) :
    L.syntacticClass (u ++ v) = L.syntacticClass u * L.syntacticClass v := map_mul _ _ _

theorem syntacticClass_flatten (L : Language α) (ws : List (List α)) :
    L.syntacticClass ws.flatten = (ws.map L.syntacticClass).prod := by
  induction ws <;> simp [*]

theorem syntacticClass_surjective (L : Language α) : Function.Surjective L.syntacticClass :=
  Con.mk'_surjective.comp fun x ↦ ⟨x.toList, rfl⟩

theorem syntacticClass_eq_iff {u v : List α} :
    L.syntacticClass u = L.syntacticClass v ↔ ∀ x y : List α, x ++ u ++ y ∈ L ↔ x ++ v ++ y ∈ L :=
  toSyntacticMonoid_eq_iff.trans syntacticCon_iff

theorem syntacticClass_eq_one_iff {u : List α} :
    L.syntacticClass u = 1 ↔ ∀ x y : List α, x ++ u ++ y ∈ L ↔ x ++ y ∈ L := by
  rw [← syntacticClass_nil L, syntacticClass_eq_iff]
  simp

/-- Erasing letters whose syntactic class is the identity preserves the syntactic class. -/
theorem syntacticClass_filter {p : α → Prop} [DecidablePred p]
    (h : ∀ a, ¬ p a → L.syntacticClass [a] = 1) (w : List α) :
    L.syntacticClass (w.filter p) = L.syntacticClass w :=
  DFunLike.congr_fun (FreeMonoid.hom_eq (f := L.toSyntacticMonoid.comp (FreeMonoid.filter p))
    (g := L.toSyntacticMonoid) fun a ↦ by
      by_cases ha : p a
      · simp [ha]
      · simpa [ha, syntacticClass] using (h a ha).symm) (.ofList w)

theorem mem_iff_of_syntacticClass_eq {u v : List α}
    (h : L.syntacticClass u = L.syntacticClass v) : u ∈ L ↔ v ∈ L :=
  Con.mem_iff_of_syntactic (M := FreeMonoid α) (toSyntacticMonoid_eq_iff.mp h)

theorem syntacticClass_reverse_eq_iff {u v : List α} :
    L.reverse.syntacticClass u = L.reverse.syntacticClass v ↔
      L.syntacticClass u.reverse = L.syntacticClass v.reverse := by
  rw [syntacticClass_eq_iff, syntacticClass_eq_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ <;> simpa using h y.reverse x.reverse

/-! ### Universal property -/

/-- `φ` *recognizes* `L` when `L` is the inverse image of a set under `φ`. -/
def Recognizes {M : Type*} [Monoid M] (φ : FreeMonoid α →* M) (L : Language α) : Prop :=
  ∃ S : Set M, FreeMonoid.toList ⁻¹' L = φ ⁻¹' S

section

variable {M : Type*} [Monoid M] {φ : FreeMonoid α →* M}

theorem recognizes_iff_ker_le : Recognizes φ L ↔ Con.ker φ ≤ syntacticCon L :=
  Con.ker_le_syntactic_iff.symm

theorem Recognizes.comap {β : Type*} (hrec : Recognizes φ L) (ψ : FreeMonoid β →* FreeMonoid α) :
    Recognizes (φ.comp ψ) (stringComap ψ L) :=
  let ⟨S, hS⟩ := hrec
  ⟨S, congrArg (ψ ⁻¹' ·) hS⟩

theorem Recognizes.syntacticMonoid_isSubquotient (hrec : Recognizes φ L) :
    Monoid.IsSubquotient L.SyntacticMonoid M :=
  Con.isSubquotient_quotient_of_ker_le (recognizes_iff_ker_le.1 hrec)

end

theorem recognizes_toSyntacticMonoid (L : Language α) : Recognizes L.toSyntacticMonoid L :=
  recognizes_iff_ker_le.2 L.ker_toSyntacticMonoid.le

/-- A monoid recognizes `L` exactly when the syntactic monoid of `L` divides it. A division lifts
to a recognizing homomorphism because the monoid of words is free. -/
theorem exists_recognizes_iff_isSubquotient {M : Type*} [Monoid M] :
    (∃ φ : FreeMonoid α →* M, Recognizes φ L) ↔ Monoid.IsSubquotient L.SyntacticMonoid M := by
  refine ⟨fun ⟨_, h⟩ ↦ h.syntacticMonoid_isSubquotient, fun ⟨N, β, hβ⟩ ↦ ?_⟩
  let ψ : FreeMonoid α →* N :=
    FreeMonoid.lift fun a ↦ Function.surjInv hβ (L.toSyntacticMonoid (.of a))
  have hψ : β.comp ψ = L.toSyntacticMonoid :=
    FreeMonoid.hom_eq fun a ↦ by simp [ψ, Function.surjInv_eq]
  refine ⟨N.subtype.comp ψ, recognizes_iff_ker_le.2 fun u v h ↦ ?_⟩
  rw [← toSyntacticMonoid_eq_iff, ← hψ]
  exact congrArg β (N.subtype_injective h)

/-! ### Connection to the minimal DFA -/

section DFA

variable {σ : Type*} {M : DFA α σ}

theorem recognizes_transitionHom (M : DFA α σ) : Recognizes M.transitionHom M.accepts :=
  ⟨{t | t.unop M.start ∈ M.accept}, rfl⟩

/-- In a DFA whose states are all reachable and pairwise distinguishable, two words are
syntactically congruent exactly when they induce the same transformation of the states. -/
theorem syntacticCon_accepts_eq_ker_transitionHom (hacc : Function.Surjective M.eval)
    (hred : Function.Injective M.acceptsFrom) :
    M.accepts.syntacticCon = Con.ker M.transitionHom :=
  Con.ext fun u v ↦ by
    simp only [syntacticCon_iff_leftQuotient, leftQuotient_accepts_apply, hred.eq_iff, DFA.eval,
      DFA.evalFrom_of_append, Con.ker_rel, DFA.transitionHom_eq_iff]
    exact ⟨fun h s ↦ by obtain ⟨x, rfl⟩ := hacc s; exact h x, fun h x ↦ h _⟩

theorem syntacticClass_accepts_eq_one_iff (hacc : Function.Surjective M.eval)
    (hred : Function.Injective M.acceptsFrom) {w : List α} :
    M.accepts.syntacticClass w = 1 ↔ ∀ s, M.evalFrom s w = s := by
  rw [← syntacticClass_nil, syntacticClass, syntacticClass, toSyntacticMonoid_eq_iff,
    syntacticCon_accepts_eq_ker_transitionHom hacc hred, Con.ker_rel, DFA.transitionHom_eq_iff]
  rfl

end DFA

theorem syntacticCon_eq_ker_transitionHom : L.syntacticCon = Con.ker L.toDFA.transitionHom := by
  simpa using syntacticCon_accepts_eq_ker_transitionHom L.eval_toDFA_surjective
    fun s t h ↦ Subtype.ext (by simpa only [acceptsFrom_toDFA] using h)

/-- The syntactic monoid of `L` is the transition monoid of its minimal DFA. -/
noncomputable def syntacticMonoidEquivTransitionMonoid (L : Language α) :
    L.SyntacticMonoid ≃* L.toDFA.transitionMonoid :=
  (Con.congr (.refl _) syntacticCon_eq_ker_transitionHom).trans (Con.quotientKerEquivRange _)

@[simp] theorem coe_syntacticMonoidEquivTransitionMonoid_apply (L : Language α)
    (w : FreeMonoid α) :
    (L.syntacticMonoidEquivTransitionMonoid (L.toSyntacticMonoid w) : (Function.End _)ᵐᵒᵖ) =
      L.toDFA.transitionHom w := rfl

/-! ### Myhill–Nerode -/

theorem IsRegular.finite_syntacticMonoid (h : L.IsRegular) : Finite L.SyntacticMonoid :=
  have := h.finite_range_leftQuotient.to_subtype
  .of_equiv _ L.syntacticMonoidEquivTransitionMonoid.symm.toEquiv

theorem IsRegular.of_finite_syntacticMonoid (h : Finite L.SyntacticMonoid) : L.IsRegular :=
  .of_factorsThrough_leftQuotient (g := L.syntacticClass)
    (fun _ _ e ↦ Set.ext (syntacticClass_eq_iff.mp e [] ·)) (Set.toFinite _)

/-- `L` is regular iff `L.SyntacticMonoid` is finite. -/
theorem isRegular_iff_finite_syntacticMonoid : L.IsRegular ↔ Finite L.SyntacticMonoid :=
  ⟨IsRegular.finite_syntacticMonoid, IsRegular.of_finite_syntacticMonoid⟩

/-! ### The trivial syntactic monoid -/

/-- The syntactic monoid of `L` is trivial exactly when `L` is empty or full. -/
theorem subsingleton_syntacticMonoid_iff : Subsingleton L.SyntacticMonoid ↔ L = ⊥ ∨ L = ⊤ := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · have h (w : List α) : w ∈ L ↔ [] ∈ L := mem_iff_of_syntacticClass_eq (Subsingleton.elim _ _)
    by_cases hnil : [] ∈ L
    exacts [.inr (eq_top_iff.2 fun w _ ↦ (h w).2 hnil),
      .inl (eq_bot_iff.2 fun w hw ↦ hnil ((h w).1 hw))]
  · have h (hL : L = ⊥ ∨ L = ⊤) (u v : List α) : L.syntacticClass u = L.syntacticClass v :=
      syntacticClass_eq_iff.2 fun _ _ ↦ by rcases hL with rfl | rfl <;> exact Iff.rfl
    exact fun hL ↦ ⟨fun a b ↦ by
      obtain ⟨u, rfl⟩ := L.syntacticClass_surjective a
      obtain ⟨v, rfl⟩ := L.syntacticClass_surjective b
      exact h hL u v⟩

/-! ### Quotients -/

theorem syntacticCon_le_leftQuotient (L : Language α) (u : List α) :
    L.syntacticCon ≤ (L.leftQuotient u).syntacticCon :=
  Con.syntactic_le_syntactic_preimage_mul_left (FreeMonoid.ofList u)

theorem syntacticCon_le_rightQuotient (L : Language α) (u : List α) :
    L.syntacticCon ≤ (L.rightQuotient u).syntacticCon :=
  Con.syntactic_le_syntactic_preimage_mul_right (FreeMonoid.ofList u)

end Language

/-! ### The languages a congruence saturates -/

namespace Con

open Language

variable {α β : Type*} {c d : Con (FreeMonoid α)} {L : Language α}

/-- The languages a congruence `c` of the free monoid saturates, the unions of classes of `c`.
They form a Boolean subalgebra of `Language α`. -/
def languages (c : Con (FreeMonoid α)) : BooleanSubalgebra (Language α) :=
  (saturated (.principal c)).comap
    (CompleteLatticeHom.setPreimage FreeMonoid.toList).toBoundedLatticeHom

@[simp] theorem mem_languages : L ∈ c.languages ↔ c ≤ L.syntacticCon := .rfl

/-- A congruence saturates a language exactly when congruent words are both in it or both out. -/
theorem mem_languages_iff_forall :
    L ∈ c.languages ↔ ∀ ⦃u v : FreeMonoid α⦄, c u v → (u.toList ∈ L ↔ v.toList ∈ L) :=
  le_syntactic_iff

/-- A congruence saturates a language exactly when its quotient map recognizes the language. -/
theorem mem_languages_iff_recognizes : L ∈ c.languages ↔ Recognizes c.mk' L := by
  rw [recognizes_iff_ker_le, mk'_ker, mem_languages]

/-- A language is saturated by its syntactic congruence, the coarsest that saturates it. -/
theorem _root_.Language.mem_languages_syntacticCon (L : Language α) :
    L ∈ L.syntacticCon.languages :=
  mem_languages.2 le_rfl

/-- A finer congruence saturates more languages. -/
theorem languages_antitone : Antitone (languages (α := α)) := fun _ _ h _ hL ↦ h.trans hL

theorem leftQuotient_mem_languages (h : L ∈ c.languages) (u : List α) :
    L.leftQuotient u ∈ c.languages :=
  h.trans (L.syntacticCon_le_leftQuotient u)

theorem rightQuotient_mem_languages (h : L ∈ c.languages) (u : List α) :
    L.rightQuotient u ∈ c.languages :=
  h.trans (L.syntacticCon_le_rightQuotient u)

/-- The inverse image of a language a congruence saturates, under a homomorphism of free monoids,
is saturated by the inverse image of the congruence. -/
theorem comap_mem_languages {d : Con (FreeMonoid β)} {L : Language β} (h : L ∈ d.languages)
    (φ : FreeMonoid α →* FreeMonoid β) :
    stringComap φ L ∈ (d.comap φ (map_mul φ)).languages :=
  mem_languages_iff_forall.2 fun _ _ huv ↦ mem_languages_iff_forall.1 h huv

/-- A language saturated by a congruence of finite index is regular. -/
theorem isRegular_of_mem_languages [Finite c.Quotient] (h : L ∈ c.languages) : L.IsRegular :=
  .of_factorsThrough (g := fun w ↦ c.mk' (FreeMonoid.ofList w))
    (fun _ _ e ↦ mem_languages_iff_forall.1 h ((Con.eq c).1 e))
    (fun _ _ x e ↦ by
      simp only [FreeMonoid.ofList_append, map_mul]
      rw [e])
    (Set.toFinite _)

/-- A class of a congruence is a language it saturates. -/
theorem setOf_mk'_eq_mem_languages (c : Con (FreeMonoid α)) (q : c.Quotient) :
    {w : List α | c.mk' (FreeMonoid.ofList w) = q} ∈ c.languages :=
  mem_languages_iff_forall.2 fun u v h ↦
    show c.mk' u = q ↔ c.mk' v = q from (congrArg (· = q) ((Con.eq c).2 h)).to_iff

/-- When `c` has finite index, the languages saturated by `c ⊓ d` are the Boolean combinations of
the languages saturated by `c` and those saturated by `d`. -/
theorem languages_inf [Finite c.Quotient] : (c ⊓ d).languages = c.languages ⊔ d.languages := by
  refine le_antisymm (fun L hL ↦ ?_)
    (sup_le (languages_antitone inf_le_left) (languages_antitone inf_le_right))
  have hd (q : c.Quotient) :
      {w | ∃ w' ∈ L, c.mk' (.ofList w') = q ∧ d (.ofList w) (.ofList w')} ∈ d.languages :=
    mem_languages_iff_forall.2 fun _ _ h ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨d.trans (d.symm h), d.trans h⟩
  have e : L = ⨆ q : c.Quotient, ({w | c.mk' (.ofList w) = q} ⊓
      {w | ∃ w' ∈ L, c.mk' (.ofList w') = q ∧ d (.ofList w) (.ofList w')} : Language α) := by
    ext w
    rw [Language.mem_iSup]
    refine ⟨fun hw ↦ ⟨_, rfl, w, hw, rfl, d.refl _⟩, ?_⟩
    rintro ⟨_, rfl, w', hw', hc, hd⟩
    exact (mem_languages_iff_forall.1 hL (u := .ofList w) (v := .ofList w')
      (inf_iff_and.2 ⟨(Con.eq c).1 hc.symm, hd⟩)).2 hw'
  rw [e]
  exact BooleanSubalgebra.iSup_mem fun q ↦ BooleanSubalgebra.inf_mem
    (le_sup_left (a := c.languages) (setOf_mk'_eq_mem_languages c q))
    (le_sup_right (b := d.languages) (hd q))

end Con

/-! ### The congruence of a test map -/

namespace FreeMonoid

variable {α β : Type*} {g : List α → β}
  {hg : ∀ {u u' v v' : List α}, g u = g u' → g v = g v' → g (u ++ v) = g (u' ++ v')}
  {u v : FreeMonoid α} {L : Language α}

/-- The congruence of the free monoid relating two words with the same value under `g`, for a map
`g` whose value at a concatenation is determined by its values at the two parts. -/
def kerCon (g : List α → β)
    (hg : ∀ {u u' v v' : List α}, g u = g u' → g v = g v' → g (u ++ v) = g (u' ++ v')) :
    Con (FreeMonoid α) where
  toSetoid := Setoid.ker fun u : FreeMonoid α ↦ g u.toList
  mul' h₁ h₂ := hg h₁ h₂

@[simp] theorem kerCon_iff : kerCon g hg u v ↔ g u.toList = g v.toList := .rfl

/-- The congruence of a map with finite range has finite index. -/
theorem finite_quotient_kerCon (h : (Set.range g).Finite) : Finite (kerCon g hg).Quotient :=
  have : Finite (Set.range fun u : FreeMonoid α ↦ g u.toList) :=
    (h.subset (Set.range_comp_subset_range toList g)).to_subtype
  .of_equiv _ (Setoid.quotientKerEquivRange fun u : FreeMonoid α ↦ g u.toList).symm

/-- The congruence of `g` saturates a language exactly when two words with the same value under
`g` are both in it or both outside it. -/
theorem mem_languages_kerCon :
    L ∈ (kerCon g hg).languages ↔ ∀ ⦃a b : List α⦄, g a = g b → (a ∈ L ↔ b ∈ L) :=
  Con.mem_languages_iff_forall.trans
    ⟨fun h _ _ e ↦ h (u := .ofList _) (v := .ofList _) e, fun h _ _ e ↦ h e⟩

end FreeMonoid
