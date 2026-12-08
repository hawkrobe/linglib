module

public import Linglib.Semantics.Presupposition.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Strawson monotonicity

This file defines monotonicity under Strawson entailment for operators into trivalent
propositions. An operator is Strawson downward entailing when shrinking its argument gives a
conclusion that the original Strawson-entails, the inference being checked only where the
presuppositions involved hold. Von Fintel introduces the notion to keep the Fauconnier–Ladusaw
theory of negative polarity licensing for operators that are not downward entailing, and Gajewski
adds Strawson anti-additivity. Each property holds as soon as the operator's values lie, in the
knowledge order, [below an assertion with the classical
property](##Presupposition.IsStrawsonDE.of_antitone), whatever the presupposition. For Strawson
monotonicity [there is always such an
assertion](##Presupposition.isStrawsonDE_iff_exists_antitone), and for Strawson anti-additivity
[there need not be](##Presupposition.isStrawsonAntiAdditive_not_exists_map_sup). [Without
presuppositions the Strawson notions are the classical
ones](##Presupposition.isStrawsonDE_ofProp_iff).

## Implementation notes

Strawson entailment takes the presuppositions of premise and conclusion alike as premises, as in
von Fintel's Strawson validity and Gajewski's own proofs, rather than the literal clause of
Gajewski's cross-categorial definition at type `t`.

## References

* [strawson-1952]
* [von-fintel-1999]
* [gajewski-2005]
* [gajewski-2011]
* [atlas-1996]
-/

@[expose] public section

namespace Presupposition

open Trivalent Bilattice

variable {α W : Type*}

/-! ### Strawson monotonicity -/

section Preorder

variable [Preorder α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson downward entailing if `p ≤ q` makes `f q`
Strawson-entail `f p` ([von-fintel-1999]'s (14)). -/
def IsStrawsonDE (f : α → W → Trivalent) : Prop :=
  ∀ ⦃p q⦄, p ≤ q → strawsonEntails (f q) (f p)

/-- An operator into trivalent propositions is Strawson upward entailing if `p ≤ q` makes `f p`
Strawson-entail `f q`. -/
def IsStrawsonUE (f : α → W → Trivalent) : Prop :=
  ∀ ⦃p q⦄, p ≤ q → strawsonEntails (f p) (f q)

theorem isStrawsonDE_iff :
    IsStrawsonDE f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w, f p w ≠ .undefined → f q w = .true → f p w = .true :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h a b ↦ h b a, fun h a b ↦ h b a⟩

/-- An operator whose values have at most the information of an antitone assertion is Strawson
downward entailing, whatever the presupposition. -/
theorem IsStrawsonDE.of_antitone {a : α → W → Prop} [∀ p w, Decidable (a p w)] (h : Antitone a)
    (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : IsStrawsonDE f :=
  fun _ _ hpq w hq hp ↦ (kLE_ofProp_iff.1 (hf _ w) hp).2
    (h hpq w ((kLE_ofProp_iff.1 (hf _ w) (by simp [hq])).1 hq))

/-- An operator whose values have at most the information of a monotone assertion is Strawson
upward entailing, whatever the presupposition. -/
theorem IsStrawsonUE.of_monotone {a : α → W → Prop} [∀ p w, Decidable (a p w)] (h : Monotone a)
    (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) : IsStrawsonUE f :=
  fun _ _ hpq w hp hq ↦ (kLE_ofProp_iff.1 (hf _ w) hq).2
    (h hpq w ((kLE_ofProp_iff.1 (hf _ w) (by simp [hp])).1 hp))

open Classical in
/-- An operator is Strawson downward entailing exactly when its values have at most the
information of some antitone assertion: where it is undefined, it can be given values that make
it downward entailing. -/
theorem isStrawsonDE_iff_exists_antitone :
    IsStrawsonDE f ↔ ∃ a : α → W → Prop, Antitone a ∧ ∀ p w, f p w ≤ₖ ofProp (a p w) := by
  refine ⟨fun h ↦ ⟨fun p w ↦ ∃ q, p ≤ q ∧ f q w = .true,
    fun _ _ hpp' _ ⟨q, hq, hf⟩ ↦ ⟨q, hpp'.trans hq, hf⟩, fun p w ↦ kLE_ofProp_iff.2 fun hd ↦
      ⟨fun ht ↦ ⟨p, le_rfl, ht⟩, fun ⟨_, hq, hf⟩ ↦ h hq w hf hd⟩⟩,
    fun ⟨_, ha, hf⟩ ↦ .of_antitone ha hf⟩

open Classical in
/-- An operator is Strawson upward entailing exactly when its values have at most the information
of some monotone assertion. -/
theorem isStrawsonUE_iff_exists_monotone :
    IsStrawsonUE f ↔ ∃ a : α → W → Prop, Monotone a ∧ ∀ p w, f p w ≤ₖ ofProp (a p w) := by
  refine ⟨fun h ↦ ⟨fun p w ↦ ∃ q, q ≤ p ∧ f q w = .true,
    fun _ _ hpp' _ ⟨q, hq, hf⟩ ↦ ⟨q, hq.trans hpp', hf⟩, fun p w ↦ kLE_ofProp_iff.2 fun hd ↦
      ⟨fun ht ↦ ⟨p, le_rfl, ht⟩, fun ⟨_, hq, hf⟩ ↦ h hq w hf hd⟩⟩,
    fun ⟨_, ha, hf⟩ ↦ .of_monotone ha hf⟩

theorem IsStrawsonDE.comp_monotone {β : Type*} [Preorder β] {g : β → α} (hf : IsStrawsonDE f)
    (hg : Monotone g) : IsStrawsonDE (f ∘ g) :=
  fun _ _ h ↦ hf (hg h)

theorem IsStrawsonUE.comp_monotone {β : Type*} [Preorder β] {g : β → α} (hf : IsStrawsonUE f)
    (hg : Monotone g) : IsStrawsonUE (f ∘ g) :=
  fun _ _ h ↦ hf (hg h)

theorem IsStrawsonDE.of_antitone_posExt (h : Antitone fun p ↦ Trivalent.posExt (f p)) :
    IsStrawsonDE f :=
  fun _ _ hpq _ hq _ ↦ h hpq hq

open Classical in
/-- Without presuppositions, Strawson downward entailingness is antitonicity. -/
theorem isStrawsonDE_ofProp_iff {g : α → W → Prop} :
    IsStrawsonDE (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Antitone g :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by simp [strawsonEntails, Pi.le_def]

open Classical in
theorem isStrawsonUE_ofProp_iff {g : α → W → Prop} :
    IsStrawsonUE (fun p w ↦ Trivalent.ofProp (g p w)) ↔ Monotone g :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ by simp [strawsonEntails, Pi.le_def]

theorem not_antitone_posExt {p q : α} {w : W} (hpq : p ≤ q) (hq : f q w = .true)
    (hp : f p w = .undefined) :
    ¬ Antitone fun p ↦ Trivalent.posExt (f p) :=
  fun h ↦ by simpa [hp] using h hpq hq

theorem not_isStrawsonUE {p q : α} {w : W} (hpq : p ≤ q) (hp : f p w = .true)
    (hq : f q w = .false) :
    ¬ IsStrawsonUE f :=
  fun h ↦ by simpa [hq] using h hpq w hp (by simp [hq])

/-- An operator is Strawson upward and downward entailing exactly when it takes the same value at
comparable arguments wherever both values are defined. -/
theorem isStrawsonUE_and_isStrawsonDE_iff :
    IsStrawsonUE f ∧ IsStrawsonDE f ↔ ∀ ⦃p q⦄, p ≤ q → ∀ w,
      f p w ≠ .undefined → f q w ≠ .undefined → f p w = f q w := by
  refine ⟨fun ⟨hu, hd⟩ p q hpq w hp hq ↦ ?_, fun h ↦ ⟨fun p q hpq w hp hq ↦ ?_, ?_⟩⟩
  · cases hfp : f p w <;> cases hfq : f q w <;> simp_all
    · simpa [hfp] using hd hpq w hfq (by simp [hfp])
    · simpa [hfq] using hu hpq w hfp (by simp [hfq])
  · rw [← h hpq w (by simp [hp]) hq, hp]
  · exact fun p q hpq w hq hp ↦ by rw [h hpq w hp (by simp [hq]), hq]

end Preorder

/-! ### Strawson anti-additivity -/

section SemilatticeSup

variable [SemilatticeSup α] {f : α → W → Trivalent}

/-- An operator into trivalent propositions is Strawson anti-additive if `f (p ⊔ q)` is Strawson
equivalent to `f p` conjoined with `f q` ([gajewski-2011]'s (36)), the conjunction being the
classical one, defined where both conjuncts are. -/
def IsStrawsonAntiAdditive (f : α → W → Trivalent) : Prop :=
  ∀ p q, strawsonEntails (f (p ⊔ q)) (fun w ↦ (f p w).meetWeak (f q w)) ∧
    strawsonEntails (fun w ↦ (f p w).meetWeak (f q w)) (f (p ⊔ q))

/-- An operator whose values have at most the information of an anti-additive assertion is
Strawson anti-additive, whatever the presupposition. -/
theorem IsStrawsonAntiAdditive.of_map_sup {a : α → W → Prop} [∀ p w, Decidable (a p w)]
    (h : ∀ p q, a (p ⊔ q) = a p ⊓ a q) (hf : ∀ p w, f p w ≤ₖ ofProp (a p w)) :
    IsStrawsonAntiAdditive f := by
  replace hf := fun p w ↦ kLE_ofProp_iff.1 (hf p w)
  refine fun p q ↦ ⟨fun w h₁ h₂ ↦ ?_, fun w h₁ h₂ ↦ ?_⟩
  · have ha := (hf _ w (by simp [h₁])).1 h₁
    rw [h p q] at ha
    simp only [ne_eq, Trivalent.meetWeak_eq_undefined_iff, not_or] at h₂
    simp [(hf p w h₂.1).2 ha.1, (hf q w h₂.2).2 ha.2]
  · simp only [Trivalent.meetWeak_eq_true_iff] at h₁
    refine (hf _ w h₂).2 ?_
    rw [h p q]
    exact ⟨(hf p w (by simp [h₁.1])).1 h₁.1, (hf q w (by simp [h₁.2])).1 h₁.2⟩

/-- An operator whose truth sets send joins to meets is Strawson anti-additive: anti-additivity
on standard entailment, the presupposition counted, gives anti-additivity modulo presupposition. -/
theorem IsStrawsonAntiAdditive.of_posExt
    (h : ∀ p q, Trivalent.posExt (f (p ⊔ q)) = Trivalent.posExt (f p) ∩ Trivalent.posExt (f q)) :
    IsStrawsonAntiAdditive f := by
  refine fun p q ↦ ⟨fun w h₁ _ ↦ ?_, fun w h₁ _ ↦ ?_⟩
  · have : w ∈ Trivalent.posExt (f p) ∩ Trivalent.posExt (f q) := h p q ▸ h₁
    simp [Trivalent.mem_posExt.1 this.1, Trivalent.mem_posExt.1 this.2]
  · simp only [Trivalent.meetWeak_eq_true_iff] at h₁
    exact (h p q ▸ (⟨h₁.1, h₁.2⟩ : w ∈ Trivalent.posExt (f p) ∩ Trivalent.posExt (f q)) :
      w ∈ Trivalent.posExt (f (p ⊔ q)))

theorem IsStrawsonAntiAdditive.isStrawsonDE (h : IsStrawsonAntiAdditive f) : IsStrawsonDE f :=
  fun p q hpq w hq hp ↦ by
    rw [← sup_eq_right.2 hpq] at hq
    have := (h p q).1 w hq
    by_cases hq' : f q w = .undefined
    · simp_all
    · simp_all

/-- Strawson anti-additivity is Strawson downward entailingness plus the Strawson form of
[atlas-1996]'s pseudo-anti-additivity ([von-fintel-1999]'s (25); [gajewski-2011], Appendix 1). -/
theorem isStrawsonAntiAdditive_iff :
    IsStrawsonAntiAdditive f ↔
      IsStrawsonDE f ∧ ∀ p q, strawsonEntails (fun w ↦ (f p w).meetWeak (f q w)) (f (p ⊔ q)) := by
  refine ⟨fun h ↦ ⟨h.isStrawsonDE, fun p q ↦ (h p q).2⟩,
    fun ⟨h, h'⟩ p q ↦ ⟨fun w hs hpq ↦ ?_, h' p q⟩⟩
  simp only [ne_eq, Trivalent.meetWeak_eq_undefined_iff, not_or] at hpq
  simp [h le_sup_left w hs hpq.1, h le_sup_right w hs hpq.2]

open Classical in
/-- A Strawson anti-additive operator need not have values with at most the information of an
anti-additive assertion, as a Strawson downward entailing one has of an antitone assertion: where
it is true of two arguments and undefined of their join, nothing constrains it below the join. -/
theorem isStrawsonAntiAdditive_not_exists_map_sup :
    ¬ ∀ f : Fin 2 × Fin 2 × Fin 2 → Unit → Trivalent, IsStrawsonAntiAdditive f →
      ∃ a : Fin 2 × Fin 2 × Fin 2 → Unit → Prop, (∀ p q, a (p ⊔ q) = a p ⊓ a q) ∧
        ∀ p w, f p w ≤ₖ ofProp (a p w) := fun h ↦ by
  -- true of `{0, 1}` and of `{1, 2}`, false of `{0, 2}`, undefined elsewhere
  obtain ⟨a, ha, hf⟩ := h
    (fun x _ ↦ if x = (1, 1, 0) ∨ x = (0, 1, 1) then .true
      else if x = (1, 0, 1) then .false else .undefined)
    (by unfold IsStrawsonAntiAdditive strawsonEntails; decide +kernel)
  have h₁ := (kLE_ofProp_iff.1 (hf (1, 1, 0) ()) (by decide)).1 (by decide)
  have h₂ := (kLE_ofProp_iff.1 (hf (0, 1, 1) ()) (by decide)).1 (by decide)
  have hj : a (1, 1, 1) () :=
    (congrFun (ha (1, 1, 0) (0, 1, 1)) ()).mpr ⟨h₁, h₂⟩
  have hp : a (1, 0, 1) () :=
    ((congrFun (ha (1, 0, 1) (1, 1, 1)) ()).mp hj).1
  exact absurd ((kLE_ofProp_iff.1 (hf (1, 0, 1) ()) (by decide)).2 hp) (by decide)

open Classical in
/-- Without presuppositions, Strawson anti-additivity is anti-additivity. -/
theorem isStrawsonAntiAdditive_ofProp_iff {g : α → W → Prop} :
    IsStrawsonAntiAdditive (fun p w ↦ Trivalent.ofProp (g p w)) ↔
      ∀ p q, g (p ⊔ q) = g p ⊓ g q := by
  refine forall₂_congr fun p q ↦ ?_
  simp only [strawsonEntails, Trivalent.ofProp_eq_true_iff, ne_eq, Trivalent.ofProp_ne_undefined,
      not_false_eq_true, forall_const, Trivalent.meetWeak_eq_true_iff,
      Trivalent.meetWeak_eq_undefined_iff, or_self, funext_iff, Pi.inf_apply, inf_Prop_eq]
  exact ⟨fun h w ↦ propext ⟨h.1 w, h.2 w⟩, fun h ↦ ⟨fun w ↦ (h w).mp, fun w ↦ (h w).mpr⟩⟩

end SemilatticeSup

end Presupposition
