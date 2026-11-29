/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Algebra.FreeCommMagma
public import Linglib.Syntax.CCG.TreeModel

/-!
# The bracketing of a derivation, and the object it leaves when order is forgotten

A derivation pairs its words two at a time, so it has a bracketing: an element of the free magma
on its words, a planar syntactic object. Forgetting the brackets gives the string, the image in
the free semigroup. Forgetting the order of the two parts of each pair gives an element of the
free commutative magma, a syntactic object built by Merge.

For derivations by application the second step loses nothing. The category of each word says on
which side it looks for each argument, so the order of every pair is read off the categories:
two derivations by application with the same unordered object are the same derivation. The
unordered objects have no section that respects the product, yet a categorial lexicon orders
each object it derives.

## Main definitions

* `CCG.Derivation.bracketing`: the bracketing of a derivation.
* `CCG.Derivation.unordered`: its bracketing with the order of each pair forgotten.
* `CCG.WellTyped`: an unordered object is well typed at a category, by application that takes no
  account of order.

## Main results

* `CCG.Derivation.toFreeSemigroup_bracketing`: the bracketing with the brackets forgotten is the
  words in order.
* `CCG.Derivation.unordered_injective`: a derivation by application is determined by its
  unordered object.
* `CCG.Derivation.leaves_eq_of_unordered_eq`: so is the order of its words.
* `CCG.Derivation.equivWellTyped`: the derivations by application of a category are the
  unordered objects well typed at it.

## References

* [marcolli-chomsky-berwick-2025]
* [steedman-2000]
-/

@[expose] public section

namespace CCG

variable {α : Type} {W : Cat α → Type} {R : RuleSystem α}

namespace Derivation

/-- The bracketing of a derivation: its words, paired as its rules pair them. -/
def bracketing : {c : Cat α} → Derivation W R c → FreeMagma (Σ c, W c)
  | _, .lex c w => .of ⟨c, w⟩
  | _, .node _ d₁ d₂ => bracketing d₁ * bracketing d₂

@[simp] theorem bracketing_lex (c : Cat α) (w : W c) :
    (lex c w : Derivation W R c).bracketing = .of ⟨c, w⟩ := rfl

@[simp] theorem bracketing_node {l r c : Cat α} (ru : Rule R l r c) (d₁ : Derivation W R l)
    (d₂ : Derivation W R r) : (node ru d₁ d₂).bracketing = d₁.bracketing * d₂.bracketing := rfl

/-- The bracketing with the brackets forgotten is the words in order. -/
theorem toFreeSemigroup_bracketing : ∀ {c : Cat α} (d : Derivation W R c),
    (FreeMagma.toFreeSemigroup d.bracketing).head ::
      (FreeMagma.toFreeSemigroup d.bracketing).tail = d.leaves
  | _, .lex _ _ => rfl
  | _, .node _ d₁ d₂ => by
    rw [bracketing_node, map_mul, FreeSemigroup.head_mul, FreeSemigroup.tail_mul, leaves,
      ← toFreeSemigroup_bracketing d₁, ← toFreeSemigroup_bracketing d₂, List.cons_append]

/-- The bracketing of a derivation with the order of each pair forgotten. -/
def unordered {c : Cat α} (d : Derivation W R c) : FreeCommMagma (Σ c, W c) :=
  FreeMagma.toFreeCommMagma d.bracketing

@[simp] theorem unordered_lex (c : Cat α) (w : W c) :
    (lex c w : Derivation W R c).unordered = .of ⟨c, w⟩ := rfl

@[simp] theorem unordered_node {l r c : Cat α} (ru : Rule R l r c) (d₁ : Derivation W R l)
    (d₂ : Derivation W R r) : (node ru d₁ d₂).unordered = d₁.unordered * d₂.unordered :=
  map_mul FreeMagma.toFreeCommMagma _ _

/-- Two equations between sizes of categories that cannot both hold. -/
private theorem size_absurd {p q : Prop} (h₁ : p) (h₂ : q)
    (h : p → q → False := by simp only [Cat.slash.sizeOf_spec]; omega) : False :=
  h h₁ h₂

private theorem sigma_eq_of_unordered_eq :
    ∀ {c : Cat α} (d : Derivation W RuleSystem.application c) {c' : Cat α}
      (d' : Derivation W RuleSystem.application c'), d.unordered = d'.unordered →
      (⟨c, d⟩ : Σ c, Derivation W RuleSystem.application c) = ⟨c', d'⟩ := by
  intro c d
  induction d using appRec with
  | lex c w =>
    intro c' d' h
    rcases exists_cases d' with ⟨w', rfl⟩ | ⟨_, _, e₁, e₂, rfl⟩ | ⟨_, _, e₁, e₂, rfl⟩
    · obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.1 (FreeCommMagma.of_injective h)
      rw [eq_of_heq hw]
    · exact absurd h (by simpa using FreeCommMagma.of_ne_mul _ _ _)
    · exact absurd h (by simpa using FreeCommMagma.of_ne_mul _ _ _)
  | @fa x m y d₁ d₂ ih₁ ih₂ =>
    intro c' d' h
    rcases exists_cases d' with ⟨w', rfl⟩ | ⟨m', y', e₁, e₂, rfl⟩ | ⟨m', y', e₁, e₂, rfl⟩
    · exact absurd h.symm (by simpa using FreeCommMagma.of_ne_mul _ _ _)
    · simp only [unordered_node, FreeCommMagma.mul_eq_mul_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨hc, hd⟩ := Sigma.mk.inj_iff.1 (ih₁ e₁ h₁)
        injection hc with _ hx hm hy
        subst hx hm hy
        obtain rfl := eq_of_heq hd
        obtain ⟨-, hd₂⟩ := Sigma.mk.inj_iff.1 (ih₂ e₂ h₂)
        rw [eq_of_heq hd₂]
      · have h₁' := (Sigma.mk.inj_iff.1 (ih₁ e₂ h₁)).1
        have h₂' := (Sigma.mk.inj_iff.1 (ih₂ e₁ h₂)).1
        exact (size_absurd (congrArg sizeOf h₁') (congrArg sizeOf h₂')).elim
    · simp only [unordered_node, FreeCommMagma.mul_eq_mul_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have h₁' := (Sigma.mk.inj_iff.1 (ih₁ e₁ h₁)).1
        have h₂' := (Sigma.mk.inj_iff.1 (ih₂ e₂ h₂)).1
        exact (size_absurd (congrArg sizeOf h₁') (congrArg sizeOf h₂')).elim
      · have h₁' := (Sigma.mk.inj_iff.1 (ih₁ e₂ h₁)).1
        injection h₁' with hs
        exact absurd hs (by decide)
  | @ba x m y d₁ d₂ ih₁ ih₂ =>
    intro c' d' h
    rcases exists_cases d' with ⟨w', rfl⟩ | ⟨m', y', e₁, e₂, rfl⟩ | ⟨m', y', e₁, e₂, rfl⟩
    · exact absurd h.symm (by simpa using FreeCommMagma.of_ne_mul _ _ _)
    · simp only [unordered_node, FreeCommMagma.mul_eq_mul_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have h₁' := (Sigma.mk.inj_iff.1 (ih₁ e₁ h₁)).1
        have h₂' := (Sigma.mk.inj_iff.1 (ih₂ e₂ h₂)).1
        exact (size_absurd (congrArg sizeOf h₁') (congrArg sizeOf h₂')).elim
      · have h₂' := (Sigma.mk.inj_iff.1 (ih₂ e₁ h₂)).1
        injection h₂' with hs
        exact absurd hs (by decide)
    · simp only [unordered_node, FreeCommMagma.mul_eq_mul_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨hc, hd⟩ := Sigma.mk.inj_iff.1 (ih₂ e₂ h₂)
        injection hc with _ hx hm hy
        subst hx hm hy
        obtain rfl := eq_of_heq hd
        obtain ⟨-, hd₁⟩ := Sigma.mk.inj_iff.1 (ih₁ e₁ h₁)
        rw [eq_of_heq hd₁]
      · have h₁' := (Sigma.mk.inj_iff.1 (ih₁ e₂ h₁)).1
        have h₂' := (Sigma.mk.inj_iff.1 (ih₂ e₁ h₂)).1
        exact (size_absurd (congrArg sizeOf h₁') (congrArg sizeOf h₂')).elim

/-- A derivation by application is determined by its unordered object: the categories of the
words fix the order of every pair. -/
theorem unordered_injective {c : Cat α} :
    Function.Injective (unordered : Derivation W RuleSystem.application c → _) :=
  fun d d' h ↦ eq_of_heq (Sigma.mk.inj_iff.1 (sigma_eq_of_unordered_eq d d' h)).2

/-- Two derivations by application with the same unordered object have the same words in the
same order. -/
theorem leaves_eq_of_unordered_eq {c : Cat α} {d d' : Derivation W RuleSystem.application c}
    (h : d.unordered = d'.unordered) : d.leaves = d'.leaves :=
  unordered_injective h ▸ rfl

end Derivation

/-! ### The objects a lexicon derives -/

/-- An unordered object is well typed at a category when it is a word of that category, or a
pair of which one part is well typed at a category looking for a `y`, on either side, and the
other at `y`: application that takes no account of order. -/
inductive WellTyped : FreeCommMagma (Σ c, W c) → Cat α → Prop
  | of (c : Cat α) (w : W c) : WellTyped (.of ⟨c, w⟩) c
  | mul {s t : FreeCommMagma (Σ c, W c)} {side : Edge} {x y : Cat α} {m : Modality} :
      WellTyped s (.slash side x m y) → WellTyped t y → WellTyped (s * t) x

/-- A word is well typed at its own category and no other. -/
theorem wellTyped_of_iff {c c' : Cat α} {w : W c} :
    WellTyped (.of ⟨c, w⟩) c' ↔ c = c' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .of c w⟩
  generalize ho : FreeCommMagma.of (⟨c, w⟩ : Σ c, W c) = o at h
  cases h with
  | of c₂ w₂ => exact (Sigma.mk.inj_iff.1 (FreeCommMagma.of_injective ho)).1
  | mul _ _ => exact absurd ho (FreeCommMagma.of_ne_mul _ _ _)

namespace Derivation

/-- The unordered object of a derivation by application is well typed. -/
theorem wellTyped_unordered {c : Cat α} (d : Derivation W RuleSystem.application c) :
    WellTyped d.unordered c := by
  induction d using appRec with
  | lex c w => exact .of c w
  | fa d₁ d₂ ih₁ ih₂ => exact unordered_node .. ▸ .mul ih₁ ih₂
  | ba d₁ d₂ ih₁ ih₂ => exact unordered_node .. ▸ mul_comm d₂.unordered _ ▸ .mul ih₂ ih₁

end Derivation

/-- A well-typed unordered object is the object of a derivation by application. -/
theorem WellTyped.exists_derivation {o : FreeCommMagma (Σ c, W c)} {c : Cat α}
    (h : WellTyped o c) : ∃ d : Derivation W RuleSystem.application c, d.unordered = o := by
  induction h with
  | of c w => exact ⟨.lex c w, rfl⟩
  | @mul s t side x y m _ _ ih₁ ih₂ =>
    obtain ⟨d₁, rfl⟩ := ih₁
    obtain ⟨d₂, rfl⟩ := ih₂
    cases side with
    | right => exact ⟨.fa d₁ d₂, Derivation.unordered_node ..⟩
    | left => exact ⟨.ba d₂ d₁, (Derivation.unordered_node ..).trans (mul_comm ..)⟩

/-- An unordered object is well typed at a category exactly when it is the object of a
derivation by application of that category. -/
theorem wellTyped_iff {o : FreeCommMagma (Σ c, W c)} {c : Cat α} :
    WellTyped o c ↔ ∃ d : Derivation W RuleSystem.application c, d.unordered = o :=
  ⟨WellTyped.exists_derivation, fun ⟨d, h⟩ ↦ h ▸ d.wellTyped_unordered⟩

/-- The derivations by application of a category are the unordered objects well typed at it:
a derivation is an object built by pairing with no order, and the categories of its words
supply the order. -/
noncomputable def Derivation.equivWellTyped (c : Cat α) :
    Derivation W RuleSystem.application c ≃ {o : FreeCommMagma (Σ c, W c) // WellTyped o c} :=
  .ofBijective (fun d ↦ ⟨d.unordered, d.wellTyped_unordered⟩)
    ⟨fun _ _ h ↦ unordered_injective (congrArg Subtype.val h),
      fun ⟨_, h⟩ ↦ h.exists_derivation.imp fun _ hd ↦ Subtype.ext hd⟩

@[simp] theorem Derivation.coe_equivWellTyped {c : Cat α}
    (d : Derivation W RuleSystem.application c) :
    (equivWellTyped c d : FreeCommMagma (Σ c, W c)) = d.unordered := rfl

end CCG
