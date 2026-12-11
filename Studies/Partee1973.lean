module

public import Linglib.Logic.Temporal.IntervalAlgebra.Basic
public import Linglib.Semantics.Tense.Pronoun

/-!
# Partee (1973): Some Structural Analogies between Tenses and Pronouns in English

Partee argues that tenses have the uses of pronouns, deictic, anaphoric and bound, and so refer
to times as pronouns refer to individuals, where the tense operators of Prior quantify over
them. Uttered halfway down the turnpike, *I didn't turn off the stove* is about a definite
interval that the context makes salient, and says that the speaker did not turn off the stove
then. An existential past gives the sentence two readings, by the scope of the negation, and it
has neither: that the speaker never turned off the stove is too strong, and that there is a past
time at which the speaker did not is too weak. In *Sheila had a party last Friday and Sam got
drunk* the second tense picks up the time of the first, as an anaphoric pronoun picks up its
antecedent, which two existential pasts do not require. In *Richard always gave assignments that
were due the next day* the adverb binds the tenses, as a quantifier binds a pronoun, and they
range together over the past times. In *If you were king, you could cut off the heads of everyone
who offended you* the tense of *offended* is linked to the time of the modal and names no past
time: it is a pro-form, a variable that presupposes nothing.

## Implementation notes

* A time is an interval of a linear order, mathlib's `NonemptyInterval`, and the past tense is
  the pronominal tense of the relation of preceding: it denotes the time of its index where that
  time precedes the speech time, the time of the index `0`, and nothing elsewhere.
* A clause is a property of times, and a sentence is the trivalent proposition that predicates
  its clause of its tense. Negation is the complement of that proposition.

## References

* [partee-1973]
* [prior-1967]
-/

@[expose] public section

namespace Partee1973

open ModalLogic Tense
open scoped Assignment
open scoped SetRel

variable {W T : Type*} [LinearOrder T] {P Q : NonemptyInterval T → W → Prop}
  {g : ℕ → NonemptyInterval T} {w : W} {n : ℕ}

/-- The past tense with index `n` denotes the time of `n` where that time precedes the speech
time, the time of the index `0`, and nothing elsewhere. -/
abbrev Past (n : ℕ) : Definite (ℕ → NonemptyInterval T) W (NonemptyInterval T) :=
  pronoun (IntervalAlgebra.toSetRel .precedes) n 0

theorem past_eq_true_iff :
    (Past n).toTrivalent P g w = .true ↔ (g n).Precedes (g 0) ∧ P (g n) w := by
  rw [Definite.toTrivalent_eq_true_iff, exists_mem_pronoun_iff (P := (P · w)),
    IntervalAlgebra.mem_toSetRel_precedes]

-- with its index bound by an existential quantifier, the past tense is Prior's past
theorem exists_past_iff_sometime (hn : n ≠ 0) :
    (∃ t, Λ[n] (fun g ↦ ∃ s ∈ Past n g w, P s w) g t) ↔
      ◇[IntervalAlgebra.toSetRel .precedes] (P · w) (g 0) :=
  exists_pronoun_iff_diamond hn _

/-! ### The stove

*I didn't turn off the stove*, with `P` the times at which the speaker turns off the stove. -/

/-- Negation takes no scope with respect to the past tense: the negation of a sentence in the
past tense says that its clause fails at the time of the tense. -/
theorem compl_past :
    ((Past n).toTrivalent P g w)ᶜ = (Past n).toTrivalent (fun t w ↦ ¬ P t w) g w :=
  Definite.toTrivalent_not.symm

-- a speaker who never turned off the stove did not turn it off at the salient time
theorem never_entails_deictic (hn : g 0 ~[IntervalAlgebra.toSetRel .precedes] g n)
    (h : ¬ ◇[IntervalAlgebra.toSetRel .precedes] (P · w) (g 0)) :
    ((Past n).toTrivalent P g w)ᶜ = .true :=
  Trivalent.compl_eq_true_iff.2 <| Definite.toTrivalent_eq_false_iff.2
    ⟨_, mem_pronoun.2 ⟨hn, rfl⟩, fun hP ↦ h ⟨_, hn, hP⟩⟩

-- a speaker who did not turn off the stove at the salient time did not turn it off at some
-- past time
theorem deictic_entails_sometime_not (h : ((Past n).toTrivalent P g w)ᶜ = .true) :
    ◇[IntervalAlgebra.toSetRel .precedes] (fun t ↦ ¬ P t w) (g 0) := by
  obtain ⟨t, ht, hP⟩ := Definite.toTrivalent_eq_false_iff.1 (Trivalent.compl_eq_true_iff.1 h)
  obtain ⟨hR, rfl⟩ := mem_pronoun.1 ht
  exact ⟨_, hR, hP⟩

-- the sentence is true of a speaker who turned off the stove on an earlier occasion and not at
-- the salient time, so the reading on which the speaker never turned it off is too strong
theorem never_too_strong :
    ∃ (g : ℕ → NonemptyInterval ℤ) (P : NonemptyInterval ℤ → W → Prop), ∀ w,
      ((Past 1).toTrivalent P g w)ᶜ = .true ∧
        ◇[IntervalAlgebra.toSetRel .precedes] (P · w) (g 0) :=
  ⟨fun | 0 => .pure 10 | _ => .pure 5, fun t _ ↦ t = .pure 1, fun _ ↦
    ⟨Trivalent.compl_eq_true_iff.2 <| Definite.toTrivalent_eq_false_iff.2
      ⟨_, mem_pronoun.2 ⟨IntervalAlgebra.mem_toSetRel_precedes.2 (by decide), rfl⟩, by decide⟩,
    .pure 1, IntervalAlgebra.mem_toSetRel_precedes.2 (by decide), rfl⟩⟩

/-- The sentence is false of a speaker who turned off the stove at the salient time, although
there are past times at which the speaker did not, so that reading is too weak. -/
theorem sometime_not_too_weak :
    ∃ (g : ℕ → NonemptyInterval ℤ) (P : NonemptyInterval ℤ → W → Prop), ∀ w,
      ◇[IntervalAlgebra.toSetRel .precedes] (fun t ↦ ¬ P t w) (g 0) ∧
        ((Past 1).toTrivalent P g w)ᶜ = .false :=
  ⟨fun | 0 => .pure 10 | _ => .pure 5, fun t _ ↦ t = .pure 5, fun _ ↦
    ⟨⟨.pure 1, IntervalAlgebra.mem_toSetRel_precedes.2 (by decide),
      (by decide : NonemptyInterval.pure (1 : ℤ) ≠ .pure 5)⟩,
    Trivalent.compl_eq_false_iff.2 <| Definite.toTrivalent_eq_true_iff.2
      ⟨_, mem_pronoun.2 ⟨IntervalAlgebra.mem_toSetRel_precedes.2 (by decide), rfl⟩, rfl⟩⟩⟩

/-! ### Anaphora

*Sheila had a party last Friday and Sam got drunk*, with `P` the times of the party and `Q`
those of Sam's getting drunk. -/

/-- Two past tenses with one index locate their clauses at one time, as an anaphoric pronoun and
its antecedent pick out one individual. -/
theorem anaphoric_iff :
    (Past n).toTrivalent P g w = .true ∧ (Past n).toTrivalent Q g w = .true ↔
      (Past n).toTrivalent (fun t w ↦ P t w ∧ Q t w) g w = .true := by
  simp only [past_eq_true_iff]
  tauto

-- two existential pasts may be true of different times and of no common one
theorem existential_pasts_not_anaphoric :
    ∃ (σ : NonemptyInterval ℤ) (P Q : NonemptyInterval ℤ → Prop),
      ◇[IntervalAlgebra.toSetRel .precedes] P σ ∧ ◇[IntervalAlgebra.toSetRel .precedes] Q σ ∧
        ∀ t, ¬ (P t ∧ Q t) :=
  ⟨.pure 10, (· = .pure 1), (· = .pure 2), ⟨_,
    IntervalAlgebra.mem_toSetRel_precedes.2 (by decide), rfl⟩,
    ⟨_, IntervalAlgebra.mem_toSetRel_precedes.2 (by decide), rfl⟩,
    fun _ ⟨h₁, h₂⟩ ↦ absurd (h₁.symm.trans h₂) (by decide)⟩

/-! ### Binding

*Richard always gave assignments that were due the next day*, with `P` the times at which
Richard gives an assignment and `Q` those at which the assignment given is due the next day. -/

/-- An adverb of quantification binds the tenses in its scope: *always* over two past tenses of
one index says of every past time that the second clause holds at it if the first does. -/
theorem always_past_iff (hn : n ≠ 0) :
    (∀ t, Λ[n] (fun g ↦ ∀ s ∈ Past n g w, P s w → ∀ s' ∈ Past n g w, Q s' w) g t) ↔
      □[IntervalAlgebra.toSetRel .precedes] (fun t ↦ P t w → Q t w) (g 0) := by
  simp only [Box, mem_pronoun, Function.update_self, Function.update_of_ne hn.symm, and_imp,
    forall_apply_eq_imp_iff, IntervalAlgebra.mem_toSetRel_precedes]
  exact forall_congr' fun t ↦ ⟨fun h hR hP ↦ h hR hP hR, fun h hR hP _ ↦ h hR hP⟩

/-! ### Pro-forms

*If you were king, you could cut off the heads of everyone who offended you*, with `R` relating
the speech time to the times of the modal and `P` the times at which the people offend. On the
reading that links the offending to the cutting, the modal binds the index of the tense of
*offended*. -/

variable {R : SetRel (NonemptyInterval T) (NonemptyInterval T)} {t : NonemptyInterval T}

/-- The pro-form of an auxiliary denotes the time of its index and presupposes nothing. -/
abbrev Proform (n : ℕ) : Definite (ℕ → NonemptyInterval T) W (NonemptyInterval T) :=
  pronoun (IntervalAlgebra.toSetRel ⊤) n 0

/-- A past tense linked to the time of a modal is undefined at each time of the modal that does
not precede the speech time, so the linked tense is not the past tense. -/
theorem linked_past_eq_undefined (hn : n ≠ 0) (ht : ¬ t.Precedes (g 0)) :
    Λ[n] (fun g ↦ (Past n).toTrivalent P g w) g t = .undefined := by
  simpa [Function.update_of_ne hn.symm] using ht

-- a pro-form linked to the time of a modal locates its clause at the times of the modal
theorem linked_proform_iff :
    ◇[R] (Λ[n] (fun g ↦ (Proform n).toTrivalent P g w = .true) g) (g 0) ↔
      ◇[R] (P · w) (g 0) := by
  simp [Diamond]

end Partee1973
