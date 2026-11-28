/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.WithBot

/-!
# Distributions of polarity items

A context is judged on three meanings of its operator, and its *negativity* records one fact
about each. Modulo presupposition, the operator is or is not downward entailing without being
upward entailing as well. With its presupposition counted, the meaning holds some greatest
strength of negation outright, or none. With its direct scalar implicature counted as well, the
enriched meaning holds some greatest strength, or none. The *distribution* of a polarity item is
the set of contexts in which it occurs, a context being given by its negativity and by whether it
licenses free choice.

Five families of distributions generate those of the literature. The *weak* negative polarity
items occur where the context is downward entailing modulo presupposition. The negative polarity
items of a strength `s` occur where it is so and its meaning, presupposition counted, holds `s`.
The *strong* items occur where it is so and its enriched meaning is still downward entailing.
The positive polarity items of `s` occur where the meaning does not hold `s`, and the free choice
items occur where the context licenses free choice. An item that is both a negative polarity item
and a free choice item, as English *any* is, has a join of these, and an item that a strength
licenses and a greater strength excludes, as Dutch *ooit* 'ever' is, has a meet.

## Main definitions

* `PolarityItem.Negativity`: what the three meanings of a context say of it.
* `PolarityItem.Distribution`: a set of contexts, each a negativity with a free choice status.
* `PolarityItem.Distribution.weak`, `PolarityItem.Distribution.npi`,
  `PolarityItem.Distribution.strong`, `PolarityItem.Distribution.ppi`,
  `PolarityItem.Distribution.fci`: the generating families.
* `PolarityItem.Distribution.IsNPI`, `PolarityItem.Distribution.IsPPI`.

## Main results

* `PolarityItem.Distribution.npi_le_weak`: the items of a strength occur only where the weak items
  do.
* `PolarityItem.Distribution.npi_antitone`: a stronger requirement gives a smaller distribution.
* `PolarityItem.Distribution.mem_ppi_iff_notMem_npi`: where a context is downward entailing
  modulo presupposition, the positive and the negative polarity items of a strength are in
  complementary distribution.

## Implementation notes

* The three meanings are three ways of measuring one operator. Entailment modulo presupposition
  is weaker than standard entailment, so a strength that the meaning holds with its presupposition
  counted also holds modulo presupposition. Enrichment is a different meaning and not a weaker
  comparison: it removes downward entailment from *few* and can add strength elsewhere, so the
  third component is not ordered against the second.
* Zwarts classifies operators on meanings without their presuppositions, and von Fintel makes
  that explicit as entailment modulo presupposition. Counting the presupposition is Gajewski's
  reading, on which *only* is not downward entailing, and counting the direct implicature as well
  is his condition on the strong items, which mentions no strength above the weakest.
* An operator that is upward entailing as well as downward entailing modulo presupposition, such
  as a constant one, licenses nothing, following Lahiri. The first component excludes it.
* A distribution is any set of contexts with decidable membership, so that a judgment about a
  named context is decided by evaluating the condition that defines the distribution. Which sets
  are the distributions of items is what the laws of polarity say, so those are statements about
  distributions and not conditions on the type.
* The names that authors give to distributions differ: the negative polarity items of the
  anti-additive strength are Zwarts's *strong* items and van der Wouden's items of *medium*
  strength. An author's terms are given in the study of that author.
* Free choice is not a degree of negativity, so it is a separate component of a context.

## References

* [zwarts-1998]
* [vanderwouden-1997]
* [von-fintel-1999]
* [gajewski-2007]
* [gajewski-2011]
* [szabolcsi-2004]
* [chierchia-2006]
-/

@[expose] public section

namespace PolarityItem

open Negation

/-- The degrees of negativity of a context: what each of the three meanings of its operator says
of it. -/
@[ext]
structure Negativity where
  /-- The operator is downward entailing and not upward entailing, modulo presupposition. -/
  strawsonDE : Bool
  /-- The greatest strength of negation that the meaning holds outright, its presupposition
  counted. -/
  plain : WithBot Strength
  /-- The greatest strength of negation that the meaning holds with its direct implicature
  counted as well. -/
  enriched : WithBot Strength
  deriving DecidableEq

namespace Negativity

/-- A context of no negativity. -/
instance : Bot Negativity := ⟨⟨false, ⊥, ⊥⟩⟩

@[simp] theorem bot_strawsonDE : (⊥ : Negativity).strawsonDE = false := rfl

@[simp] theorem bot_plain : (⊥ : Negativity).plain = ⊥ := rfl

@[simp] theorem bot_enriched : (⊥ : Negativity).enriched = ⊥ := rfl

/-- The negativity of a context with no presupposition and no implicature whose meaning holds
exactly the strengths up to `s`. -/
def ofStrength (s : Strength) : Negativity := ⟨true, s, s⟩

@[simp] theorem ofStrength_strawsonDE (s : Strength) : (ofStrength s).strawsonDE = true := rfl

@[simp] theorem ofStrength_plain (s : Strength) : (ofStrength s).plain = s := rfl

@[simp] theorem ofStrength_enriched (s : Strength) : (ofStrength s).enriched = s := rfl

end Negativity

/-- The distribution of a polarity item: the contexts in which it occurs, each given by its
negativity and by whether it licenses free choice. -/
structure Distribution where
  /-- The contexts in which the item occurs. -/
  carrier : Set (Negativity × Bool)
  /-- Whether a context is in the distribution is decidable. -/
  [decidableMem : DecidablePred (· ∈ carrier)]

namespace Distribution

instance : SetLike Distribution (Negativity × Bool) where
  coe := carrier
  coe_injective := fun a b h ↦ by
    cases a
    cases b
    cases h
    congr

instance : PartialOrder Distribution := .ofSetLike Distribution

instance (d : Distribution) (x : Negativity × Bool) : Decidable (x ∈ d) := d.decidableMem x

instance : Max Distribution :=
  ⟨fun d d' ↦ { carrier := {x | x ∈ d ∨ x ∈ d'}
                decidableMem := fun x ↦ inferInstanceAs (Decidable (x ∈ d ∨ x ∈ d')) }⟩

instance : Min Distribution :=
  ⟨fun d d' ↦ { carrier := {x | x ∈ d ∧ x ∈ d'}
                decidableMem := fun x ↦ inferInstanceAs (Decidable (x ∈ d ∧ x ∈ d')) }⟩

variable {s t : Strength} {n : Negativity} {fc : Bool} {d d' : Distribution}
  {x : Negativity × Bool}

@[simp] theorem mem_sup : x ∈ d ⊔ d' ↔ x ∈ d ∨ x ∈ d' := .rfl

@[simp] theorem mem_inf : x ∈ d ⊓ d' ↔ x ∈ d ∧ x ∈ d' := .rfl

/-- The distribution of the weak negative polarity items: the contexts that are downward
entailing modulo presupposition ([von-fintel-1999]). -/
def weak : Distribution where
  carrier := {x | x.1.strawsonDE = true}
  decidableMem := fun x ↦ inferInstanceAs (Decidable (x.1.strawsonDE = true))

/-- The distribution of the negative polarity items of strength `s`: the contexts that are
downward entailing modulo presupposition and whose meaning, presupposition counted, holds `s`
([zwarts-1998], on [gajewski-2007]'s standard entailment). -/
def npi (s : Strength) : Distribution where
  carrier := {x | x.1.strawsonDE = true ∧ (s : WithBot Strength) ≤ x.1.plain}
  decidableMem := fun x ↦
    inferInstanceAs (Decidable (x.1.strawsonDE = true ∧ (s : WithBot Strength) ≤ x.1.plain))

/-- The distribution of the strong negative polarity items: the contexts that are downward
entailing modulo presupposition and still downward entailing with presupposition and direct
implicature counted ([gajewski-2011]). -/
def strong : Distribution where
  carrier := {x | x.1.strawsonDE = true ∧
    ((Strength.monotoneDecreasing : Strength) : WithBot Strength) ≤ x.1.enriched}
  decidableMem := fun x ↦ inferInstanceAs (Decidable (x.1.strawsonDE = true ∧
    ((Strength.monotoneDecreasing : Strength) : WithBot Strength) ≤ x.1.enriched))

/-- The distribution of the positive polarity items of strength `s`: the contexts whose meaning
does not hold `s` outright. -/
def ppi (s : Strength) : Distribution where
  carrier := {x | ¬(s : WithBot Strength) ≤ x.1.plain}
  decidableMem := fun x ↦ inferInstanceAs (Decidable ¬(s : WithBot Strength) ≤ x.1.plain)

/-- The distribution of the free choice items: the contexts that license free choice. -/
def fci : Distribution where
  carrier := {x | x.2 = true}
  decidableMem := fun x ↦ inferInstanceAs (Decidable (x.2 = true))

@[simp] theorem mem_weak : (n, fc) ∈ weak ↔ n.strawsonDE = true := .rfl

@[simp] theorem mem_npi :
    (n, fc) ∈ npi s ↔ n.strawsonDE = true ∧ (s : WithBot Strength) ≤ n.plain := .rfl

@[simp] theorem mem_strong : (n, fc) ∈ strong ↔ n.strawsonDE = true ∧
    ((Strength.monotoneDecreasing : Strength) : WithBot Strength) ≤ n.enriched := .rfl

@[simp] theorem mem_ppi : (n, fc) ∈ ppi s ↔ ¬(s : WithBot Strength) ≤ n.plain := .rfl

@[simp] theorem mem_fci : (n, fc) ∈ fci ↔ fc = true := .rfl

/-- The items of a strength occur only where the weak items do. -/
theorem npi_le_weak (s : Strength) : npi s ≤ weak :=
  IsConcreteLE.le_iff.2 fun ⟨_, _⟩ h ↦ mem_weak.2 (mem_npi.1 h).1

/-- The strong items occur only where the weak items do. -/
theorem strong_le_weak : strong ≤ weak :=
  IsConcreteLE.le_iff.2 fun ⟨_, _⟩ h ↦ mem_weak.2 (mem_strong.1 h).1

/-- A stronger requirement gives a smaller distribution. -/
theorem npi_antitone : Antitone npi := fun _ _ h ↦ IsConcreteLE.le_iff.2 fun ⟨_, _⟩ hp ↦
  mem_npi.2 ⟨(mem_npi.1 hp).1, le_trans (WithBot.coe_le_coe.2 h) (mem_npi.1 hp).2⟩

/-- A stronger blocker gives a larger distribution. -/
theorem ppi_monotone : Monotone ppi := fun _ _ h ↦ IsConcreteLE.le_iff.2 fun ⟨_, _⟩ hp ↦
  mem_ppi.2 fun ht ↦ mem_ppi.1 hp (le_trans (WithBot.coe_le_coe.2 h) ht)

/-- The distributions of the negative polarity items, as an order embedding of the strengths in
reverse. -/
def npiOrderEmbedding : Strengthᵒᵈ ↪o Distribution :=
  .ofMapLEIff (fun s ↦ npi s.ofDual) fun s t ↦
    ⟨fun h ↦ show t.ofDual ≤ s.ofDual from WithBot.coe_le_coe.1 (mem_npi.1
        (IsConcreteLE.le_iff.1 h
          (mem_npi.2 ⟨rfl, le_refl _⟩ :
            (Negativity.ofStrength s.ofDual, false) ∈ npi s.ofDual))).2,
      fun h ↦ npi_antitone h⟩

@[simp] theorem npiOrderEmbedding_apply (s : Strengthᵒᵈ) : npiOrderEmbedding s = npi s.ofDual :=
  rfl

/-- Where a context is downward entailing modulo presupposition, the positive and the negative
polarity items of a strength are in complementary distribution. -/
theorem mem_ppi_iff_notMem_npi (h : n.strawsonDE = true) :
    (n, fc) ∈ ppi s ↔ (n, fc) ∉ npi s := by
  simp [h]

/-- The distribution of a negative polarity item: a context of no negativity that does not license
free choice is outside it. -/
def IsNPI (d : Distribution) : Prop := ((⊥ : Negativity), false) ∉ d

/-- The distribution of a positive polarity item: the context of clausal negation is outside
it. -/
def IsPPI (d : Distribution) : Prop := (Negativity.ofStrength .antimorphic, false) ∉ d

instance : DecidablePred IsNPI := fun d ↦ inferInstanceAs (Decidable (_ ∉ d))

instance : DecidablePred IsPPI := fun d ↦ inferInstanceAs (Decidable (_ ∉ d))

theorem isNPI_npi (s : Strength) : (npi s).IsNPI := by simp [IsNPI]

theorem isNPI_weak : weak.IsNPI := by simp [IsNPI]

theorem isNPI_strong : strong.IsNPI := by simp [IsNPI]

theorem isPPI_ppi (s : Strength) : (ppi s).IsPPI := by
  simp [IsPPI, WithBot.coe_le_coe]

theorem not_isPPI_npi (s : Strength) : ¬(npi s).IsPPI := by
  simp [IsPPI, WithBot.coe_le_coe]

theorem not_isNPI_ppi (s : Strength) : ¬(ppi s).IsNPI := by simp [IsNPI]

theorem isNPI_fci : fci.IsNPI := by simp [IsNPI]

end Distribution

end PolarityItem
