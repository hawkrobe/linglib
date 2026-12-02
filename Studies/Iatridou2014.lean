module

public import Linglib.Data.Examples.Iatridou2014
public import Linglib.Semantics.Aspect.Perfect
public import Linglib.Semantics.Polarity.Context.Clause
public import Linglib.Semantics.Reference.Description

/-!
# Iatridou (2014): the *since*-construction

*It has been five years since his cat died* is a perfect whose time span is measured. The clause
of *since* is a definite description of a time, the left boundary of the span, and the sentence
asserts that the span from that time to the evaluation time has the size of the measure phrase.
We define the construction as the perfect of the measure under the adverbial fixing the left
boundary, predicated of a definite over times, so that it is undefined where the clause has no
referent and true where its referent is the time the measure before the evaluation time.

With the clause a uniqueness definite, a true sentence has no other time of the clause, so the
span is empty of them; with an anaphoric definite, whose referent is a salient time, the span can
hold later ones. The uniqueness reading is true only where von Fintel's meaning for the
construction is true, and wherever both are defined both are true: the two differ in what they
presuppose. With the presupposition of the conclusion granted, the uniqueness reading reverses
entailment in the clause, as von Fintel's meaning does, and unlike von Fintel's it preserves
entailment as well.

## Implementation notes

The measure phrase is a function `ago` on times, as in `Tense.since`. The description is over
times and not events, and its restrictor may vary with the evaluation time.

## References

* [iatridou-2014]
* [von-fintel-1999]
-/

@[expose] public section

namespace Iatridou2014

open Aspect Definite Presupposition PolarityItem Tense

section Construction

variable {T Ctx : Type*} [LinearOrder T] {ago : T → T} {lb : Definite Ctx T T} {c : Ctx} {t : T}

/-- (47): the *since*-construction is the perfect of the measure phrase under the adverbial that
fixes the left boundary of the time span at the referent of the clause. -/
noncomputable def sinceConstruction (ago : T → T) (lb : Definite Ctx T T) : Ctx → T → Trivalent :=
  lb.toTrivalent fun u t ↦
    perfect ((fun pts ↦ pts.fst = u) ⊓ fun pts ↦ pts.fst = ago pts.snd) (.pure t)

@[simp] theorem sinceConstruction_eq_undefined_iff :
    sinceConstruction ago lb c t = .undefined ↔ ¬ (lb c t).Dom :=
  toTrivalent_eq_undefined_iff

theorem sinceConstruction_eq_true_iff :
    sinceConstruction ago lb c t = .true ↔ ago t ∈ lb c t ∧ ago t ≤ t := by
  simp only [sinceConstruction, toTrivalent_eq_true_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨_, rfl, hle, (rfl : _ = ago t)⟩ := (perfect_pure_inf_fst_iff (D := (· = u))).1 h
    exact ⟨hu, hle⟩
  · rintro ⟨hu, hle⟩
    exact ⟨_, hu, (perfect_pure_inf_fst_iff (D := (· = ago t))).2 ⟨_, rfl, hle, rfl⟩⟩

/-! ### The clause as a uniqueness definite -/

variable {R R' : Ctx → T → Set T}

/-- Where the construction is true of a uniqueness definite, the time the measure before the
evaluation time is the only time of the clause, so the time span holds no other. -/
theorem eq_singleton_of_sinceConstruction_unique
    (h : sinceConstruction ago (unique R) c t = .true) : R c t = {ago t} :=
  let ⟨hmem, huniq⟩ := mem_unique.1 (sinceConstruction_eq_true_iff.1 h).1
  Set.eq_singleton_iff_unique_mem.2 ⟨hmem, huniq⟩

theorem since_eq_true_of_sinceConstruction_unique
    (h : sinceConstruction ago (unique R) c t = .true) : since ago (R c t) t = .true := by
  rw [since_eq_true_iff, eq_singleton_of_sinceConstruction_unique h]
  simp

/-- Where the uniqueness reading and von Fintel's meaning are both defined, the uniqueness
reading is true, and so is von Fintel's. -/
theorem sinceConstruction_unique_eq_true_of_ne_undefined (hle : ago t ≤ t)
    (h₁ : since ago (R c t) t ≠ .undefined)
    (h₂ : sinceConstruction ago (unique R) c t ≠ .undefined) :
    sinceConstruction ago (unique R) c t = .true := by
  rw [ne_eq, since_eq_undefined_iff, not_not] at h₁
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 (not_not.1 (mt sinceConstruction_eq_undefined_iff.2 h₂))
  exact sinceConstruction_eq_true_iff.2 ⟨(mem_unique.1 hx).2 _ h₁ ▸ hx, hle⟩

-- (130)
theorem sinceConstruction_unique_eq_true_of_subset (hsub : R c t ⊆ R' c t)
    (h : sinceConstruction ago (unique R') c t = .true) (hmem : ago t ∈ R c t) :
    sinceConstruction ago (unique R) c t = .true :=
  sinceConstruction_eq_true_iff.2 ⟨mem_unique.2 ⟨hmem, fun _ hy ↦
    (eq_singleton_of_sinceConstruction_unique h).subset (hsub hy)⟩, (sinceConstruction_eq_true_iff.1 h).2⟩

variable (ago c) in
/-- The construction with the clause a uniqueness definite is Strawson downward entailing in the
clause and Strawson upward entailing as well. -/
theorem isStrawsonUE_and_isStrawsonDE_sinceConstruction_unique :
    IsStrawsonUE (fun R : Ctx → T → Set T ↦ sinceConstruction ago (unique R) c) ∧
      IsStrawsonDE fun R : Ctx → T → Set T ↦ sinceConstruction ago (unique R) c :=
  isStrawsonUE_and_isStrawsonDE_unique_toTrivalent _ c

end Construction

/-! ### Licensing -/

/-- The construction with the clause a uniqueness definite, as a function of the clause. -/
noncomputable abbrev sinceUnique (m : Context.Ago) : Set m.T → m.T → Trivalent :=
  fun p ↦ sinceConstruction m.ago (unique fun (_ : Unit) _ ↦ p) ()

-- (129)
theorem not_antitone_posExt_sinceUnique :
    ¬ Antitone fun p ↦ Trivalent.posExt (sinceUnique ⟨ℤ, (· - 2)⟩ p) :=
  not_antitone_posExt (p := ∅) (q := {-2}) (w := 0) (Set.empty_subset _)
    (sinceConstruction_eq_true_iff.2 ⟨mem_unique.2 (by simp), by simp⟩)
    (sinceConstruction_eq_undefined_iff.2 (by simp [unique_dom]))

/-- On every time line the uniqueness reading is Strawson downward entailing and Strawson upward
entailing in the clause, where von Fintel's meaning is Strawson downward entailing and on some
time line not Strawson upward entailing. -/
theorem isStrawsonDE_and_isStrawsonUE_sinceUnique :
    ((∀ m, IsStrawsonDE (sinceUnique m)) ∧ ∀ m, IsStrawsonUE (sinceUnique m)) ∧
      (∀ m, IsStrawsonDE (Context.sinceTemporal m)) ∧
        ¬ ∀ m, IsStrawsonUE (Context.sinceTemporal m) :=
  have h (m : Context.Ago) := isStrawsonUE_and_isStrawsonDE_sinceConstruction_unique m.ago ()
  have hm (T : Type) : Monotone fun (p : Set T) (_ : Unit) (_ : T) ↦ p := fun _ _ h _ _ ↦ h
  ⟨⟨fun m ↦ (h m).2.comp_monotone (hm _), fun m ↦ (h m).1.comp_monotone (hm _)⟩,
    Context.isStrawsonDE_sinceTemporal, Context.not_isStrawsonUE_sinceTemporal⟩

/-! ### The examples -/

-- (35b): one wedding, five years back
theorem ex35b_iff :
    sinceUnique ⟨ℤ, (· - 5)⟩ {-5} 0 = .true ↔ Examples.ex35b.judgment = .acceptable := by
  simp [sinceConstruction_eq_true_iff, Examples.ex35b]

-- (26): seen a year back and again last week
theorem ex26_iff :
    sinceUnique ⟨ℤ, (· - 52)⟩ {-52, -1} 0 ≠ .undefined ↔
      Examples.ex26.judgment = .acceptable := by
  refine iff_of_false (fun h ↦ ?_) (by simp [Examples.ex26])
  obtain ⟨x, -, hx⟩ := unique_dom.1 (not_not.1 (mt sinceConstruction_eq_undefined_iff.2 h))
  have h₁ := hx (-52) (by simp)
  have h₂ := hx (-1) (by simp)
  exact absurd (h₁.trans h₂.symm : (-52 : ℤ) = -1) (by decide)

/-- (46): with the clause anaphoric to the haircut of two years back, the construction is true
though the time span holds a later haircut. -/
theorem ex46_iff :
    (sinceConstruction (· - 2) (anaphoric (fun _ _ ↦ ({-2, -1} : Set ℤ)) ()) (fun _ ↦ -2) 0
        = .true ∧ ¬ Disjoint (Set.Ioc (-2) 0) ({-2, -1} : Set ℤ)) ↔
      Examples.ex46.judgment = .acceptable := by
  simp only [sinceConstruction_eq_true_iff, mem_anaphoric, Examples.ex46, Set.disjoint_left]
  simpa using ⟨-1, by omega, by omega, fun _ ↦ rfl⟩

end Iatridou2014
