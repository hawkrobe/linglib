module

public import Linglib.Data.Examples.Sbardolini2026
public import Linglib.Logic.Trivalent.Modal
public import Linglib.Logic.Trivalent.Supervaluation
public import Linglib.Semantics.Polarity.Context.Attitude
public import Linglib.Semantics.Polarity.Context.Clause
public import Linglib.Semantics.Polarity.Context.Focus
public import Linglib.Semantics.Polarity.Context.Quantifier
public import Linglib.Semantics.Polarity.Licensing
public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Reference.Iota
public import Mathlib.Order.SupClosed

/-!
# Sbardolini (2026): Negative polarity, presuppositions, and the Harmony hypothesis

*Any* is taken to be disharmonious: `any x: F x` is the supervaluation of `F` over the
individuals, true when everything is `F`, false when nothing is, and neither otherwise. Its
negation is true exactly when nothing is `F`, and under a possibility modal it is true exactly
when everything is `F` at some accessible world, so that each thing is possibly `F`. A
consequence relation on a language contains truth preservation, validates contraposition and is
transitive. On classical propositions entailment is one. On a language that has `any x: F x`,
every consequence relation relates each instance of `F` to each other, as Prior's *tonk* relates
every sentence to every other.

An environment `f` is Strawson upward monotone (SUM) when `X₁, …, Xₙ ⊨ Y` makes
`f X₁ ∧ … ∧ f Xₙ`, together with the presupposition of `f Y`, entail `f Y`, and *any* is
grammatical only in an environment that is not SUM. Without presuppositions an environment is SUM
exactly when it sends meets to meets, which is to say when its inner negation is anti-additive,
and in general exactly when it can be given values where it is undefined that make it do so. With
one premise the condition is Strawson upward entailingness,
so a family of environments in which the Strawson condition licenses the weak items is not SUM.

Each row of the table of predictions is paired with the functions of its environment: *any* is
ungrammatical in the row exactly when they are all SUM. Necessity and the scope of *every* are SUM
because *deny* and *no*, their inner negations, are anti-additive, and a possibility modal is not
because *doubt* is not. The scope and the restrictor of *some*,
the scope of *most* and the restrictor of the singular definite are SUM for one premise and not
for two, and their rows are starred. A possibility modal is the scope of *some* over the
accessible worlds, and its row is not.

## Implementation notes

* An environment is a family of functions of the slot `F` of the table, one for each model, as
  the contexts of `PolarityItem.Context` are. An environment without presupposition is the
  trivalent proposition of its truth condition, over a single world.
* `IsSUM` takes at least one premise. With none, the cleft and a contradiction would fail it.
* The tautology and the contradiction are the determiners of the example sentences, *zero or
  more* and *at most one and at least three*.

## TODO

* Polar questions, imperatives, generics, plural definites, *both*, and the scope of *too* have
  no functions here.

## References

* [sbardolini-2026]
* [prior-1960]
* [von-fintel-1999]
* [gajewski-2011]
* [zwarts-1998]
-/

@[expose] public section

namespace Sbardolini2026

open Presupposition Trivalent Bilattice Quantifier Negation PolarityItem PolarityItem.Context

/-! ### Disharmony -/

section Disharmony

variable {E W : Type*} (F : E → W → Prop)

/-- Disharmonious *any*: `any x: F x` is the supervaluation of `F` over the individuals, true
where everything is `F`, false where nothing is, and neither where some things are `F` and
others are not. -/
noncomputable def any : W → Trivalent := fun w ↦ supervaluationOn Set.univ (F · w)

open Classical in
/-- The sentence that `x` is `F`. -/
noncomputable def atom (x : E) : W → Trivalent := fun w ↦ .ofProp (F x w)

-- (3a): *Mary drank anything* entails *Mary drank the Chianti*.
theorem posExt_any_subset (c : E) : posExt (any F) ⊆ posExt (atom F c) := fun w hw ↦ by
  simpa [atom] using supervaluationOn_eq_true_iff.1 hw c trivial

-- (3b): *Mary didn't drink anything* entails *Mary didn't drink the Barolo*.
theorem posExt_compl_any_subset (b : E) : posExt (any F)ᶜ ⊆ posExt (atom F b)ᶜ := fun w hw ↦ by
  simpa [atom] using (supervaluationOn_eq_false_iff.1 (compl_eq_true_iff.1 hw)).2 b trivial

-- (3c), the contrapositive of (3b), is not truth preserving: *Mary drank the Barolo* does not
-- entail *Mary drank anything* where she did not drink the Chianti.
theorem not_posExt_atom_subset {b c : E} {w : W} (hb : F b w) (hc : ¬ F c w) :
    ¬ posExt (atom F b) ⊆ posExt (any F) := fun h ↦
  hc (supervaluationOn_eq_true_iff.1 (h (show w ∈ posExt (atom F b) by simp [atom, hb])) c trivial)

-- (2a): *Mary didn't drink anything* is true exactly where she drank nothing.
theorem posExt_compl_any [Nonempty E] : posExt (any F)ᶜ = {w | ∀ x, ¬ F x w} := by
  ext w
  simp [any, supervaluationOn_eq_false_iff]

-- (2d): *Mary might drink anything* is true exactly where she drinks everything at some
-- accessible world.
theorem diamondStrong_any_eq_true_iff {R : SetRel W W} {w : W} :
    diamondStrong R (any F) w = .true ↔ ∃ v, (w, v) ∈ R ∧ ∀ x, F x v := by
  simp [ModalLogic.Diamond, any, supervaluationOn_eq_true_iff]

-- Then for each thing, she might drink it.
theorem diamondStrong_atom_of_any {R : SetRel W W} {w : W}
    (h : diamondStrong R (any F) w = .true) (x : E) : diamondStrong R (atom F x) w = .true := by
  obtain ⟨v, hv, hF⟩ := (diamondStrong_any_eq_true_iff F).1 h
  simpa [ModalLogic.Diamond, atom] using ⟨v, hv, hF x⟩

variable {S : Type*}

/-- A consequence relation on a language `S`, whose sentences denote trivalent propositions and
are negated by `neg`, contains truth preservation, validates contraposition and is transitive. -/
structure IsConsequence (v : S → W → Trivalent) (neg : S → S) (R : S → S → Prop) : Prop where
  /-- The negation of a sentence denotes the complement of what the sentence denotes. -/
  map_neg : ∀ s, v (neg s) = (v s)ᶜ
  /-- A sentence is related to every sentence true wherever it is. -/
  of_posExt_subset : ∀ ⦃s t⦄, posExt (v s) ⊆ posExt (v t) → R s t
  /-- If the negation of `s` is related to the negation of `t`, then `t` is related to `s`. -/
  contrapose : ∀ ⦃s t⦄, R (neg s) (neg t) → R t s
  /-- A consequence relation is transitive. -/
  trans : ∀ ⦃s t u⦄, R s t → R t u → R s u

open Classical in
-- Without *any* there is no triviality: on classical propositions entailment is a consequence
-- relation.
theorem isConsequence_le :
    IsConsequence (fun (p : W → Prop) w ↦ Trivalent.ofProp (p w)) compl (· ≤ ·) where
  map_neg _ := funext fun _ ↦ by simp
  of_posExt_subset _ _ h w hw := by simpa using h (show w ∈ posExt _ by simpa using hw)
  contrapose _ _ := compl_le_compl_iff_le.1
  trans _ _ _ := le_trans

variable {F}

/-- In a language with a sentence for `any x: F x`, every consequence relation relates each
instance of `F` to each other, as Prior's *tonk* relates every sentence to every other
([prior-1960]). -/
theorem triviality {v : S → W → Trivalent} {neg : S → S} {R : S → S → Prop}
    (h : IsConsequence v neg R) {a s t : S} {b c : E} (ha : v a = any F) (hs : v s = atom F b)
    (ht : v t = atom F c) : R s t :=
  h.trans (t := a) (h.contrapose (h.of_posExt_subset (by
      rw [h.map_neg, h.map_neg, ha, hs]; exact posExt_compl_any_subset F b)))
    (h.of_posExt_subset (by rw [ha, ht]; exact posExt_any_subset F c))

end Disharmony

/-! ### The licensing condition -/

section Licensing

variable {α W : Type*} [SemilatticeInf α] {f : α → W → Trivalent}

/-- An environment is Strawson upward monotone (SUM) when `X₁, …, Xₙ ⊨ Y` makes
`f X₁ ∧ … ∧ f Xₙ`, together with the presupposition of `f Y`, entail `f Y` ([sbardolini-2026],
§5). *Any* is grammatical only in an environment that is not SUM. -/
def IsSUM (f : α → W → Trivalent) : Prop :=
  ∀ (s : Finset α) (hs : s.Nonempty) (y : α), s.inf' hs id ≤ y →
    ∀ w, (∀ x ∈ s, f x w = .true) → f y w ≠ .undefined → f y w = .true

theorem IsSUM.isStrawsonUE (h : IsSUM f) : IsStrawsonUE f := fun p q hpq w hp hq ↦
  h {p} (Finset.singleton_nonempty p) q (by simpa using hpq) w (by simpa using hp) hq

open Classical in
/-- An environment is SUM exactly when its values have at most the information of some assertion
that sends meets to meets: where it is undefined, it can be given values that make it upward
monotone for any number of premises. -/
theorem isSUM_iff_exists_map_inf :
    IsSUM f ↔ ∃ a : α → W → Prop, (∀ x y, a (x ⊓ y) = a x ⊓ a y) ∧
      ∀ x w, f x w ≤ₖ ofProp (a x w) := by
  refine ⟨fun h ↦ ⟨fun y w ↦ ∃ x ∈ infClosure {x | f x w = .true}, x ≤ y, fun x y ↦ ?_,
    fun y w ↦ kLE_ofProp_iff.2 fun hd ↦ ⟨fun ht ↦ ⟨y, subset_infClosure ht, le_rfl⟩, ?_⟩⟩, ?_⟩
  · exact funext fun w ↦ propext
      ⟨fun ⟨z, hz, hle⟩ ↦ ⟨⟨z, hz, hle.trans inf_le_left⟩, z, hz, hle.trans inf_le_right⟩,
        fun ⟨⟨z, hz, hzx⟩, z', hz', hzy⟩ ↦
          ⟨z ⊓ z', infClosed_infClosure hz hz', inf_le_inf hzx hzy⟩⟩
  · rintro ⟨_, ⟨s, hs, hsub, rfl⟩, hle⟩
    exact h s hs y hle w (fun x hx ↦ hsub hx) hd
  · rintro ⟨a, ha, hf⟩ s hs y hy w hall hd
    have hm : a (s.inf' hs id) w := Finset.inf'_induction hs id (p := (a · w))
      (fun x hx z hz ↦ by rw [ha]; exact ⟨hx, hz⟩)
      fun x hx ↦ (kLE_ofProp_iff.1 (hf x w) (by simp [hall x hx])).1 (hall x hx)
    rw [← inf_eq_left.2 hy, ha] at hm
    exact (kLE_ofProp_iff.1 (hf y w) hd).2 hm.2

open Classical in
-- An environment whose truth sets send meets to meets is SUM, whatever its presupposition.
theorem IsSUM.of_posExt (h : ∀ x y, posExt (f (x ⊓ y)) = posExt (f x) ∩ posExt (f y)) :
    IsSUM f :=
  isSUM_iff_exists_map_inf.2 ⟨fun x w ↦ w ∈ posExt (f x), fun x y ↦ funext fun w ↦
    congrArg (w ∈ ·) (h x y), fun _ _ ↦ (@kLE_ofProp_iff _ _ (propDecidable _)).2 fun _ ↦ .rfl⟩

open Classical in
-- Without presuppositions, an environment is SUM exactly when it sends meets to meets, which is
-- upward monotonicity for any number of premises, §3.
theorem isSUM_ofProp_iff {g : α → W → Prop} :
    IsSUM (fun x w ↦ Trivalent.ofProp (g x w)) ↔ ∀ x y, g (x ⊓ y) = g x ⊓ g y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ .of_posExt fun x y ↦ by ext w; simp [h x y]⟩
  have hm := isStrawsonUE_ofProp_iff.1 h.isStrawsonUE
  refine le_antisymm (le_inf (hm inf_le_left) (hm inf_le_right)) fun w hw ↦ ?_
  simpa using h {x, y} (by simp) (x ⊓ y) (by simp [Finset.inf'_insert]) w
    (by simp [hw.1, hw.2]) (by simp)

open Classical in
/-- An environment without presupposition is SUM exactly when its inner negation, the environment
of the complement, is anti-additive ([zwarts-1998]). -/
theorem isSUM_ofProp_iff_hasStrength {α : Type*} [BooleanAlgebra α] {g : α → W → Prop} :
    IsSUM (fun x w ↦ Trivalent.ofProp (g x w)) ↔ HasStrength (g ∘ compl) .antiAdditive :=
  isSUM_ofProp_iff.trans hasStrength_comp_compl_antiAdditive.symm

/-- A family of environments in which the Strawson condition licenses the weak items is not SUM
([sbardolini-2026]'s footnote 7). -/
theorem not_forall_isSUM_of_strawsonLicensesWeak {P : Type*} {α W : P → Type*}
    [∀ p, BooleanAlgebra (α p)] {g : ∀ p, α p → W p → Trivalent} (h : StrawsonLicensesWeak g) :
    ¬ ∀ p, IsSUM (g p) :=
  fun hs ↦ h.2 fun p ↦ (hs p).isStrawsonUE

end Licensing

/-! ### Environments -/

section Environments

variable {ι W : Type*}

open Classical in
/-- The scope of a determiner over the restrictor `A`. -/
noncomputable def scope (d : Det ι) (A : Set ι) : Set ι → Unit → Trivalent :=
  fun F _ ↦ .ofProp (d A F)

open Classical in
/-- The restrictor of a determiner over the scope `B`. -/
noncomputable def restrictor (d : Det ι) (B : Set ι) : Set ι → Unit → Trivalent :=
  fun F _ ↦ .ofProp (d F B)

open Classical in
/-- A sentence, as a function of its predicate. -/
noncomputable def predication (g : (ι → Prop) → ι → Prop) : (ι → Prop) → ι → Trivalent :=
  fun F x ↦ .ofProp (g F x)

/-- The singular definite presupposes that its restrictor `F` has exactly one member and says
that it is in its scope `B`. -/
noncomputable def definite (F B : Set ι) : W → Trivalent :=
  presupOfReferent (fun _ ↦ iota F) fun e _ ↦ e ∈ B

/-- A modal, as a function of its prejacent, is the scope of a determiner over the worlds
accessible from the world of evaluation: of *every* for necessity and of *some* for possibility. -/
noncomputable abbrev modal (d : Det W) (R : SetRel W W) (w : W) : Set W → Unit → Trivalent :=
  scope d {v | (w, v) ∈ R}

theorem isSUM_scope_iff {d : Det ι} {A : Set ι} :
    IsSUM (scope d A) ↔ ∀ B C, d A (B ∩ C) ↔ d A B ∧ d A C :=
  isSUM_ofProp_iff.trans <| forall₂_congr fun _ _ ↦
    ⟨fun h ↦ iff_of_eq (congrFun h ()), fun h ↦ funext fun _ ↦ propext h⟩

-- The scope of a determiner is SUM exactly when its inner negation is anti-additive in its
-- scope, as *no* is, the inner negation of *every*.
theorem isSUM_scope_iff_hasStrength {d : Det ι} {A : Set ι} :
    IsSUM (scope d A) ↔ HasStrength (d.innerNeg A) .antiAdditive :=
  isSUM_scope_iff.trans <| (forall₂_congr fun _ _ ↦ eq_iff_iff.symm).trans
    (hasStrength_comp_compl_antiAdditive (g := d A)).symm

theorem isSUM_restrictor_iff {d : Det ι} {B : Set ι} :
    IsSUM (restrictor d B) ↔ ∀ A C, d (A ∩ C) B ↔ d A B ∧ d C B :=
  isSUM_ofProp_iff.trans <| forall₂_congr fun _ _ ↦
    ⟨fun h ↦ iff_of_eq (congrFun h ()), fun h ↦ funext fun _ ↦ propext h⟩

theorem isStrawsonUE_scope_iff {d : Det ι} {A : Set ι} :
    IsStrawsonUE (scope d A) ↔ Monotone (d A) :=
  isStrawsonUE_ofProp_iff.trans ⟨fun h _ _ hBC ↦ h hBC (), fun h _ _ hBC _ ↦ h hBC⟩

theorem isStrawsonUE_restrictor_iff {d : Det ι} {B : Set ι} :
    IsStrawsonUE (restrictor d B) ↔ Monotone (d · B) :=
  isStrawsonUE_ofProp_iff.trans ⟨fun h _ _ hAC ↦ h hAC (), fun h _ _ hAC _ ↦ h hAC⟩

-- With two premises, the scope of *some* over a restrictor with two members is not SUM, and
-- neither is a possibility modal over two accessible worlds, as (11a) shows.
theorem not_isSUM_scope_some {A : Set ι} {a b : ι} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ¬ IsSUM (scope Det.some A) := fun h ↦ by
  obtain ⟨x, -, rfl, hx⟩ := (isSUM_scope_iff.1 h {a} {b}).2 ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩
  exact hab hx

-- With two premises, the restrictor of *some* over a scope with two members is not SUM.
theorem not_isSUM_restrictor_some {B : Set ι} {a b : ι} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ¬ IsSUM (restrictor Det.some B) := fun h ↦ by
  obtain ⟨x, ⟨rfl, hx⟩, -⟩ := (isSUM_restrictor_iff.1 h {a} {b}).2 ⟨⟨a, rfl, ha⟩, b, rfl, hb⟩
  exact hab hx

-- With two premises, the scope of *most* over three professors is not SUM: *most* of them are
-- in `{0, 1}` and *most* in `{1, 2}`, but only one is in both.
theorem not_isSUM_scope_most : ¬ IsSUM (scope Det.most (Set.univ : Set (Fin 3))) := fun h ↦ by
  have := (isSUM_scope_iff.1 h {x | x ≠ 2} {x | x ≠ 0}).2
  revert this; decide

-- *\*If Mary got sick, she drank anything*: the consequent of a conditional is SUM.
theorem isSUM_consequent {I : Type*} (horizon : I → Set W) (p : Set W) :
    IsSUM (Conditional.horizonCounterfactual horizon p) :=
  .of_posExt fun x y ↦ by
    ext i
    simp only [mem_posExt, Conditional.horizonCounterfactual_eq_true_iff, Set.mem_inter_iff,
      Set.subset_inter_iff]
    tauto

-- *\*The student with any books sold them* has an environment SUM for one premise: *the novel
-- was long* and *there was exactly one book* entail *the book was long* (19).
theorem isStrawsonUE_definite_restrictor (B : Set ι) :
    IsStrawsonUE fun F ↦ definite (W := W) F B := by
  intro F G hFG w hF hG
  obtain ⟨e, he, heB⟩ := presupOfReferent_eq_true_iff.1 hF
  obtain ⟨e', he'⟩ := Part.dom_iff_mem.1 (not_not.1 (presupOfReferent_eq_undefined_iff.not.1 hG))
  obtain rfl := (mem_iota.1 he').2 e (hFG (mem_iota.1 he).1)
  exact presupOfReferent_eq_true_iff.2 ⟨_, he', heB⟩

-- With two premises, the restrictor of the singular definite is not SUM: *the novel* and *the
-- cookbook* can be long while *the poem* is not, though nothing is both a novel and a cookbook.
theorem not_isSUM_definite_restrictor [Nonempty W] {B : Set ι} {a b c : ι} (ha : a ∈ B)
    (hb : b ∈ B) (hc : c ∉ B) (hab : a ≠ b) : ¬ IsSUM fun F ↦ definite (W := W) F B := fun h ↦ by
  classical
  have := h {{a}, {b}} (by simp) {c} (by simp [Finset.inf'_insert, hab]) (Classical.arbitrary W)
  simp [definite, ha, hb, hc] at this

-- *\*The student sold any books*: the scope of the singular definite is SUM.
theorem isSUM_definite_scope (A : Set ι) : IsSUM (definite (W := W) A) :=
  .of_posExt fun B C ↦ by
    ext w
    simp only [mem_posExt, definite, presupOfReferent_eq_true_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨e, he, hB, hC⟩ ↦ ⟨⟨e, he, hB⟩, e, he, hC⟩,
      fun ⟨⟨e, he, hB⟩, e', he', hC⟩ ↦ ⟨e, he, hB, Part.mem_unique he' he ▸ hC⟩⟩

-- *\*It is Mary who sold any books*: the cleft, which presupposes that exactly one thing is `F`
-- and says that it is `x`, is SUM, being the singular definite with scope `{x}` (20a).
theorem isSUM_cleft (x : ι) : IsSUM fun F ↦ definite (W := W) F {x} := by
  intro s hs y hy w hall hdef
  have hx : ∀ F ∈ s, x ∈ F := fun F hF ↦ by
    obtain ⟨e, he, rfl⟩ := presupOfReferent_eq_true_iff.1 (hall F hF)
    exact (mem_iota.1 he).1
  obtain ⟨e, he⟩ :=
    Part.dom_iff_mem.1 (not_not.1 (presupOfReferent_eq_undefined_iff.not.1 hdef))
  exact presupOfReferent_eq_true_iff.2 ⟨e, he, ((mem_iota.1 he).2 x
    (hy (Finset.inf'_induction hs id (p := (x ∈ ·)) (fun _ ha _ hb ↦ ⟨ha, hb⟩) hx))).symm⟩

end Environments

/-! ### The table of predictions

Each row of the table is paired with the functions of its environment. *Any* is ungrammatical in
a row exactly when they are all SUM; where that fails, the row says which of the conditions, with
one premise or with any number, its judgment follows. -/

section Table

-- The inner negation of a possibility modal is the verb of doubting.
theorem innerNeg_some_accessible (p : Accessibility) :
    Det.some.innerNeg {v | (p.w, v) ∈ p.R} = doubtVerb p :=
  funext fun P ↦ propext
    ⟨fun ⟨_, hv, hvP⟩ hc ↦ hvP (hc hv), fun h ↦ by
      by_contra hne
      exact h fun v hv ↦ by_contra fun hvP ↦ hne ⟨v, hv, hvP⟩⟩

-- *\*Mary ate any pizza*
theorem judgment_episodic : (∀ ι : Type, IsSUM (predication (positiveAssertion ι))) ↔
    Examples.table1_episodic.judgment = .ungrammatical :=
  iff_of_true (fun ι ↦ isSUM_ofProp_iff_hasStrength.2 (hasStrength_negation .antiAdditive ι)) rfl

-- *Mary didn't eat any pizza*
theorem judgment_negation : (∀ ι : Type, IsSUM (predication (negation ι))) ↔
    Examples.table1_negation.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ not_monotone_negation fun ι ↦
    isStrawsonUE_ofProp_iff.1 (h ι).isStrawsonUE) (by decide)

-- *\*Everyone who left ate any pizza*
theorem judgment_everyScope : (∀ (ι : Type) (A : Set ι), IsSUM (scope Det.every A)) ↔
    Examples.table1_everyScope.judgment = .ungrammatical :=
  iff_of_true (fun ι A ↦ isSUM_scope_iff_hasStrength.2
    ((hasStrength_nobody_iff (s := .antiAdditive)).2 le_rfl ⟨ι, A⟩)) rfl

-- *Everyone who ate any pizza left*
theorem judgment_everyRestrictor : (∀ (ι : Type) (B : Set ι), IsSUM (restrictor Det.every B)) ↔
    Examples.table1_everyRestrictor.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ not_monotone_universalRestrictor fun p ↦
    isStrawsonUE_restrictor_iff.1 (h p.ι p.A).isStrawsonUE) (by decide)

-- *\*Someone who left ate any pizza*: the scope of *some* is SUM for one premise and not for two.
theorem judgment_someScope :
    ((∀ (ι : Type) (A : Set ι), IsStrawsonUE (scope Det.some A)) ↔
      Examples.table1_someScope.judgment = .ungrammatical) ∧
    ¬ ∀ (ι : Type) (A : Set ι), IsSUM (scope Det.some A) :=
  ⟨iff_of_true (fun _ A ↦ isStrawsonUE_scope_iff.2 (Det.monotone_some A)) rfl,
    fun h ↦ not_isSUM_scope_some (a := Bool.true) (b := Bool.false) trivial trivial (by decide)
      (h Bool Set.univ)⟩

-- *\*Someone who ate any pizza left*: so is its restrictor.
theorem judgment_someRestrictor :
    ((∀ (ι : Type) (B : Set ι), IsStrawsonUE (restrictor Det.some B)) ↔
      Examples.table1_someRestrictor.judgment = .ungrammatical) ∧
    ¬ ∀ (ι : Type) (B : Set ι), IsSUM (restrictor Det.some B) :=
  ⟨iff_of_true (fun _ B ↦ isStrawsonUE_restrictor_iff.2 (Det.restrictorMonotone_some B)) rfl,
    fun h ↦ not_isSUM_restrictor_some (a := Bool.true) (b := Bool.false) trivial trivial
      (by decide) (h Bool Set.univ)⟩

-- *\*Most professors ate any pizza*: so is the scope of *most*.
theorem judgment_mostScope :
    ((∀ (ι : Type) [Finite ι] (A : Set ι), IsStrawsonUE (scope Det.most A)) ↔
      Examples.table1_mostScope.judgment = .ungrammatical) ∧
    ¬ ∀ (ι : Type) [Finite ι] (A : Set ι), IsSUM (scope Det.most A) :=
  ⟨iff_of_true (fun _ _ A ↦ isStrawsonUE_scope_iff.2 (Det.scopeMonotone_most A)) rfl,
    fun h ↦ not_isSUM_scope_most (h (Fin 3) Set.univ)⟩

-- *Most professors who ate any pizza left*
theorem judgment_mostRestrictor :
    (∀ (ι : Type) [Finite ι] (B : Set ι), IsSUM (restrictor Det.most B)) ↔
      Examples.table1_mostRestrictor.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ Det.not_restrictorMonotone_most fun B ↦
    isStrawsonUE_restrictor_iff.1 (h (Fin 3) B).isStrawsonUE) (by decide)

-- *If Mary drank anything, she got sick*
theorem judgment_antecedent : (∀ p, IsSUM (conditionalAntecedent p)) ↔
    Examples.table1_antecedent.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ not_isStrawsonUE_conditionalAntecedent fun p ↦ (h p).isStrawsonUE)
    (by decide)

-- *\*If Mary got sick, she drank anything*
theorem judgment_consequent :
    (∀ (I W : Type) (horizon : I → Set W) (p : Set W),
      IsSUM (Conditional.horizonCounterfactual horizon p)) ↔
      Examples.table1_consequent.judgment = .ungrammatical :=
  iff_of_true (fun _ _ ↦ isSUM_consequent) rfl

/-- *Mary might drink anything*: a possibility modal is the scope of *some* over the accessible
worlds, in which *any* is ungrammatical. It is not SUM, and it is SUM for one premise. -/
theorem judgment_possibility :
    ((∀ (W : Type) (R : SetRel W W) (w : W), IsSUM (modal Det.some R w)) ↔
      Examples.table1_possibility.judgment = .ungrammatical) ∧
    ∀ (W : Type) (R : SetRel W W) (w : W), IsStrawsonUE (modal Det.some R w) :=
  ⟨iff_of_false (fun h ↦ absurd ((hasStrength_doubtVerb_iff (s := .antiAdditive)).1 fun p ↦
      innerNeg_some_accessible p ▸ isSUM_scope_iff_hasStrength.1 (h p.W p.R p.w)) (by decide))
      (by decide),
    fun _ _ _ ↦ isStrawsonUE_scope_iff.2 (Det.monotone_some _)⟩

-- *\*Mary must drink anything*
theorem judgment_necessity :
    (∀ (W : Type) (R : SetRel W W) (w : W), IsSUM (modal Det.every R w)) ↔
      Examples.table1_necessity.judgment = .ungrammatical :=
  iff_of_true (fun W R w ↦ isSUM_scope_iff_hasStrength.2
    ((hasStrength_denyVerb_iff (s := .antiAdditive)).2 le_rfl ⟨W, R, w⟩)) rfl

-- *\*Zero or more students read anything*: a tautology is SUM, and downward entailing as well.
theorem judgment_tautology :
    ((∀ (ι : Type) (A : Set ι), IsSUM (scope (Det.atLeast 0) A)) ↔
      Examples.table1_tautology.judgment = .ungrammatical) ∧
    ∀ (ι : Type) (A : Set ι), Antitone (Det.atLeast 0 A) :=
  ⟨iff_of_true (fun _ _ ↦ isSUM_scope_iff.2 fun _ _ ↦ by simp [Det.atLeast_apply]) rfl,
    fun _ _ _ _ _ _ ↦ Nat.zero_le _⟩

-- *\*At most 1 and at least 3 students read anything*
theorem judgment_contradiction :
    (∀ (ι : Type) (A : Set ι), IsSUM (scope (Det.atMost 1 ⊓ Det.atLeast 3) A)) ↔
      Examples.table1_contradiction.judgment = .ungrammatical :=
  iff_of_true (fun _ _ ↦ isSUM_scope_iff.2 fun _ _ ↦ by
    simp only [Det.inf_apply, Det.atLeast_apply, Det.atMost_apply]; omega) rfl

-- *\*The student with any books sold them*: the restrictor of the singular definite is SUM for
-- one premise and not for two.
theorem judgment_theRestrictor :
    ((∀ (ι W : Type) (B : Set ι), IsStrawsonUE fun F ↦ definite (W := W) F B) ↔
      Examples.table1_theRestrictor.judgment = .ungrammatical) ∧
    ¬ ∀ (ι W : Type) (B : Set ι), IsSUM fun F ↦ definite (W := W) F B :=
  ⟨iff_of_true (fun _ _ ↦ isStrawsonUE_definite_restrictor) rfl,
    fun h ↦ not_isSUM_definite_restrictor (B := {0, 1}) (a := 0) (b := 1) (c := 2) (by simp)
      (by simp) (by simp) (by decide) (h (Fin 3) Unit _)⟩

-- *\*The student sold any books*
theorem judgment_theScope : (∀ (ι W : Type) (A : Set ι), IsSUM (definite (W := W) A)) ↔
    Examples.table1_theScope.judgment = .ungrammatical :=
  iff_of_true (fun _ _ ↦ isSUM_definite_scope) rfl

-- *Only Mary sold any books*
theorem judgment_only : (∀ p, IsSUM (onlyFocus p)) ↔
    Examples.table1_only.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ not_isStrawsonUE_onlyFocus fun p ↦ (h p).isStrawsonUE) (by decide)

-- *\*It is Mary who sold any books*
theorem judgment_cleft : (∀ (ι W : Type) (x : ι), IsSUM fun F ↦ definite (W := W) F {x}) ↔
    Examples.table1_cleft.judgment = .ungrammatical :=
  iff_of_true (fun _ _ ↦ isSUM_cleft) rfl

-- *John is sorry that Mary sold any books*
theorem judgment_sorry : (∀ p, IsSUM (adversative p)) ↔
    Examples.table1_sorry.judgment = .ungrammatical :=
  iff_of_false (fun h ↦ not_isStrawsonUE_adversative fun p ↦ (h p).isStrawsonUE) (by decide)

-- *Most professors who understand anything are very appreciative* (7c): the restrictor of *most*
-- is not Strawson downward entailing either, so the Strawson condition does not license the weak
-- items in it.
theorem not_strawsonLicensesWeak_restrictor_most :
    ¬ StrawsonLicensesWeak fun p : FinitePredicate ↦ restrictor Det.most p.A :=
  fun h ↦ Det.not_restrictorAntitone_most fun B _ _ hFG hG ↦
    isStrawsonDE_ofProp_iff.1 (h.1 ⟨⟨Fin 3, B⟩⟩) hFG () hG

end Table

end Sbardolini2026
