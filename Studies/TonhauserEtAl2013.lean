module

public import Linglib.Semantics.Presupposition.LocalContext.Modal
public import Linglib.Data.Examples.TonhauserEtAl2013
public import Linglib.Data.Examples.Readers

/-!
# Tonhauser, Beaver, Roberts and Simons (2013): Toward a Taxonomy of Projective Content

Tonhauser, Beaver, Roberts and Simons sort projective contents by two properties, stated here
for a content `m`, a proposition, and the set `Acc` of contexts, sets of worlds, in which an
utterance is acceptable. A trigger imposes a strong contextual felicity constraint when its
sentence is acceptable only in contexts that entail `m`. The content has obligatory local effect
when a belief report with the trigger in its complement is acceptable only in contexts that
entail that the holder believes `m`. The two properties cross to give four classes. A context
that does not entail `m` in which the sentence is accepted shows that the first property is
absent, and a belief report accepted where the holder's epistemic state does not entail `m` shows
that the second is.

The examples of the paper's Table 2 are unacceptable exactly where a property of the content's
class is violated, whatever variant of the family of sentences the trigger's sentence is: the
sentence itself, its negative and interrogative variants, the complement of an epistemic
possibility modal and the antecedent of a conditional.

An account on which an utterance is acceptable only where the content is satisfied in the local
context of the trigger's clause gives every content both properties, in every variant of the
family, and the contents of two of the classes are accepted in contexts that do not entail them.

## Implementation notes

* Acceptability is taken as given, as the contexts in which consultants accept an utterance. The
  context is the utterance context before any accommodation.
* A variant of the family of sentences is the set of its continuations, functions from the
  proposition of the trigger's clause to that of the sentence. The interrogative variant has its
  two answers, and the conditional one continuation for each consequent.
* The epistemic state of the holder at a world is the image of the world under the holder's
  doxastic accessibility. A state that entails the negation of a content is consistent, since the
  diagnostics need a belief predicate that enforces consistency.
* The modal's accessibility is reflexive, what is the case being possible.

## References

* [tonhauser-beaver-roberts-simons-2013]
* [chierchia-mcconnell-ginet-1990]
* [karttunen-1974-presupposition]
* [heim-1983]
* [schlenker-2009]
-/

@[expose] public section

namespace TonhauserEtAl2013

open Presupposition
open Examples (ProjectiveClass Environment Context Holder)

variable {W : Type*} {m c : Set W} {Acc : Set (Set W)} {R M : SetRel W W}

/-! ### The two properties -/

/-- (11): the trigger's sentence, acceptable in the contexts `Acc`, is acceptable only in contexts
that entail `m`. -/
def StrongContextualFelicity (m : Set W) (Acc : Set (Set W)) : Prop := ∀ c ∈ Acc, c ⊆ m

/-- (40): a belief report with the trigger in its complement, acceptable in the contexts `Acc`, is
acceptable only in contexts that entail that the holder believes `m`, where `R` is the holder's
doxastic accessibility. -/
def ObligatoryLocalEffect (R : SetRel W W) (m : Set W) (Acc : Set (Set W)) : Prop :=
  StrongContextualFelicity (R.core m) Acc

/-- (10): the relation of a recorded utterance context to the content `m`. -/
def _root_.TonhauserEtAl2013.Examples.Context.Holds (c m : Set W) : Context → Prop
  | .positive => c ⊆ m
  | .neutral => ¬ c ⊆ m ∧ ¬ c ⊆ mᶜ

/-- The relation of a recorded epistemic state `s` to the content `m`. -/
def _root_.TonhauserEtAl2013.Examples.Holder.Holds (s m : Set W) : Holder → Prop
  | .positive => s ⊆ m
  | .neutral => ¬ s ⊆ m ∧ ¬ s ⊆ mᶜ
  | .negative => s.Nonempty ∧ s ⊆ mᶜ

-- (12)
theorem StrongContextualFelicity.context_eq_positive (h : StrongContextualFelicity m Acc)
    (hc : c ∈ Acc) {x : Context} (hx : x.Holds c m) : x = .positive := by
  cases x
  · rfl
  · exact absurd (h c hc) hx.1

-- (41)
theorem ObligatoryLocalEffect.holder_eq_positive (h : ObligatoryLocalEffect R m Acc)
    (hc : c ∈ Acc) {w : W} (hw : w ∈ c) {x : Holder} (hx : x.Holds (R.image {w}) m) :
    x = .positive := by
  have hm : R.image {w} ⊆ m :=
    SetRel.image_subset_iff.2 (Set.singleton_subset_iff.2 (h c hc hw))
  cases x
  · rfl
  · exact absurd hm hx.1
  · exact let ⟨_, hv⟩ := hx.1; absurd (hm hv) (hx.2 hv)

/-! ### The four classes -/

namespace Examples.ProjectiveClass

/-- Table 1: the triggers of the class impose the strong contextual felicity constraint. -/
def StrongContextualFelicity (k : ProjectiveClass) : Prop := k = .a ∨ k = .d

/-- Table 1: the contents of the class have obligatory local effect. -/
def ObligatoryLocalEffect (k : ProjectiveClass) : Prop := k = .a ∨ k = .c

instance : DecidablePred StrongContextualFelicity := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance : DecidablePred ObligatoryLocalEffect := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- A content of the class is excluded from an utterance context and a holder's epistemic state,
where an example records them: the class has the strong contextual felicity constraint and the
context does not entail the content, or it has obligatory local effect and the state does not. -/
def Excludes (k : ProjectiveClass) (x : Option Context) (h : Option Holder) : Prop :=
  k.StrongContextualFelicity ∧ x = some .neutral ∨
    k.ObligatoryLocalEffect ∧ ∃ s ∈ h, s ≠ .positive

instance (k : ProjectiveClass) (x : Option Context) (h : Option Holder) :
    Decidable (k.Excludes x h) := inferInstanceAs (Decidable (_ ∨ _))

theorem eq_of_iff {k k' : ProjectiveClass}
    (hs : k.StrongContextualFelicity ↔ k'.StrongContextualFelicity)
    (ho : k.ObligatoryLocalEffect ↔ k'.ObligatoryLocalEffect) : k = k' := by
  revert hs ho; cases k <;> cases k' <;> decide

end Examples.ProjectiveClass

/-! ### Local satisfaction -/

/-- The continuations of the trigger's clause in a variant of the family of sentences, where `M`
is the accessibility of the possibility modal. -/
def _root_.TonhauserEtAl2013.Examples.Environment.continuations (M : SetRel W W) :
    Environment → Set (Set W → Set W)
  | .atomic => {id}
  | .negation => {compl}
  | .question => {id, compl}
  | .conditionalAntecedent => Set.range fun q d ↦ dᶜ ∪ q
  | .epistemicModal => {M.preimage}

theorem _root_.TonhauserEtAl2013.Examples.Environment.exists_isLocalContext [M.IsRefl]
    (e : Environment) (c : Set W) : ∃ x, IsLocalContext c (e.continuations M) x ∧ c ⊆ x := by
  cases e
  case epistemicModal => exact ⟨_, isLocalContext_preimage, SetRel.self_subset_image c⟩
  case atomic =>
    exact ⟨c, isLocalContext_self (by rintro _ rfl w d d' h; exact h)
      fun w _ ↦ ⟨id, rfl, by simp [DependsAt]⟩, subset_rfl⟩
  case negation =>
    exact ⟨c, isLocalContext_self (by rintro _ rfl w d d' h; exact not_congr h)
      fun w _ ↦ ⟨compl, rfl, by simp [DependsAt]⟩, subset_rfl⟩
  case question =>
    exact ⟨c, isLocalContext_self (by rintro _ (rfl | rfl) w d d' h; exacts [h, not_congr h])
      fun w _ ↦ ⟨id, .inl rfl, by simp [DependsAt]⟩, subset_rfl⟩
  case conditionalAntecedent =>
    exact ⟨c, isLocalContext_self (by rintro _ ⟨q, rfl⟩ w d d' h; simp [h])
      fun w _ ↦ ⟨_, ⟨∅, rfl⟩, by simp [DependsAt]⟩, subset_rfl⟩

/-- If an utterance is acceptable only where the content is satisfied in the local context of the
trigger's clause, the trigger imposes the strong contextual felicity constraint in every variant of
the family of sentences. -/
theorem strongContextualFelicity_satisfied [M.IsRefl] (e : Environment) (m : Set W) :
    StrongContextualFelicity m {c | Satisfied c (e.continuations M) m} :=
  fun c ⟨_, hx, hxm⟩ ↦
    let ⟨_, hy, hcy⟩ := e.exists_isLocalContext (M := M) c
    hcy.trans (hx.unique hy ▸ hxm)

/-- If a belief report is acceptable only where the content is satisfied in the local context of
the complement, the content has obligatory local effect. -/
theorem obligatoryLocalEffect_satisfied (R : SetRel W W) (m : Set W) :
    ObligatoryLocalEffect R m {c | Satisfied c {R.core} m} :=
  fun _ ↦ satisfied_core_iff.1

/-! ### The rows -/

/-- An example of a content in Table 2 is unacceptable exactly when the class of the content
excludes it from the utterance context and the holder's epistemic state of the example. -/
theorem judgment_rows :
    ∀ r ∈ Examples.all, ∀ k ∈ Examples.projectiveClass r,
      (r.judgment = .unacceptable ↔ k.Excludes (Examples.context r) (Examples.holder r)) := by
  decide

-- (24i)
theorem embedded_rows :
    ∀ k : ProjectiveClass, k.StrongContextualFelicity →
      ∃ r ∈ Examples.all, Examples.projectiveClass r = some k ∧
        (∃ e ∈ Examples.environment r, e ≠ .atomic) ∧ Examples.context r = some .neutral ∧
          r.judgment = .unacceptable := by
  decide

/-- Each class without the strong contextual felicity constraint has an atomic sentence accepted
in a context that does not entail its content, which satisfaction in the local context excludes
(section 8). -/
theorem acceptable_neutral_rows :
    ∀ k : ProjectiveClass, ¬ k.StrongContextualFelicity →
      ∃ r ∈ Examples.all, Examples.projectiveClass r = some k ∧
        Examples.environment r = some .atomic ∧ Examples.context r = some .neutral ∧
          r.judgment = .acceptable := by
  decide

end TonhauserEtAl2013
