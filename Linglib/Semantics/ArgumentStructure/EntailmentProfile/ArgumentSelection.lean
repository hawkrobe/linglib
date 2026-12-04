module

public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.RelClasses

/-!
# Argument selection

Dowty's argument selection principle compares two arguments of a predicate by counting. The one
with more Proto-Agent entailments is lexicalized as subject, and on a tie the one with fewer
Proto-Patient entailments; arguments with equal counts may be lexicalized either way. The
principle is thus the lexicographic order on a pair of counts, so it is a strict weak order, role
hierarchies are chains, and two arguments alternate exactly when neither outranks the other. Of
two nonsubject arguments, the one with more Proto-Patient entailments is lexicalized as direct
object and the other as oblique, again a strict weak order.

The principle counts entailments, so it is monotone in them: a further Proto-Agent entailment
raises an argument and a further Proto-Patient entailment lowers it. Of two arguments that
alternate, as the experiencer and the stimulus of a stative psychological predicate do, the one
that acquires a Proto-Patient entailment is therefore outranked, which is how the experiencer of
an inchoative psychological predicate comes to be its object. A profile may nevertheless be
selected over another without including its entailments.

## Main definitions

* `EntailmentProfile.selectionRank`: the pair of counts the principle compares.
* `EntailmentProfile.Outranks`, `EntailmentProfile.Alternates`: selection as subject, and the
  tie.
* `EntailmentProfile.DirectObjectOver`, `EntailmentProfile.EitherObject`: selection as direct
  object among nonsubjects, and the tie.

## Main results

* `EntailmentProfile.isStrictWeakOrder_outranks`: selection as subject is a strict weak order.
* `EntailmentProfile.alternates_iff`: two arguments alternate iff neither outranks the other.
* `EntailmentProfile.selectionRank_mono`: more Proto-Agent and fewer Proto-Patient entailments
  never lower an argument.
* `EntailmentProfile.insert_outranks`, `EntailmentProfile.outranks_insert`: one further
  Proto-Agent entailment raises an argument, one further Proto-Patient entailment lowers it.
* `EntailmentProfile.Alternates.outranks_insert`: a Proto-Patient entailment added to one of two
  alternating arguments breaks the tie against it.

## Implementation notes

`selectionRank` reads the Proto-Agent clause of the principle first and lets the Proto-Patient
clause decide ties, as Dowty does for the inchoative psychological predicates, whose arguments
are equal in Proto-Agent entailments and unequal in Proto-Patient ones. "Approximately equal" in
the corollaries is read as equal.

## References

* [dowty-1991]
-/

@[expose] public section

namespace ArgumentStructure.EntailmentProfile

open scoped Finset

variable (p q r : EntailmentProfile) {f : ProtoRoleFeature}

/-! ### Subject selection -/

/-- The counts the selection principle compares: the number of Proto-Agent entailments and then,
in reverse, the number of Proto-Patient entailments. -/
def selectionRank : ℕ ×ₗ ℕᵒᵈ := toLex (#p.protoAgent, OrderDual.toDual #p.protoPatient)

/-- By the selection principle ([dowty-1991] (31)), `p` is lexicalized as subject over `q` when it
has strictly more Proto-Agent entailments, or as many and strictly fewer Proto-Patient
entailments. -/
def Outranks : Prop := q.selectionRank < p.selectionRank

/-- Two arguments with equal counts may be lexicalized either way ([dowty-1991] (32)). -/
def Alternates : Prop := p.selectionRank = q.selectionRank

variable {p q r}

theorem outranks_iff : Outranks p q ↔
    #q.protoAgent < #p.protoAgent ∨
      (#p.protoAgent = #q.protoAgent ∧ #p.protoPatient < #q.protoPatient) := by
  simp [Outranks, selectionRank, Prod.Lex.toLex_lt_toLex, eq_comm]

theorem alternates_iff_card :
    Alternates p q ↔ #p.protoAgent = #q.protoAgent ∧ #p.protoPatient = #q.protoPatient := by
  simp [Alternates, selectionRank]

instance : Decidable (Outranks p q) := decidable_of_iff' _ outranks_iff
instance : Decidable (Alternates p q) := decidable_of_iff' _ alternates_iff_card

instance isStrictWeakOrder_outranks : IsStrictWeakOrder EntailmentProfile Outranks :=
  haveI : IsStrictWeakOrder (ℕ ×ₗ ℕᵒᵈ)ᵒᵈ (· < ·) := isStrictWeakOrder_of_isOrderConnected
  inferInstanceAs (IsStrictWeakOrder _
    (InvImage (· < ·) fun p : EntailmentProfile ↦ OrderDual.toDual p.selectionRank))

theorem Outranks.trans (h : Outranks p q) (h' : Outranks q r) : Outranks p r := lt_trans h' h

theorem Outranks.asymm (h : Outranks p q) : ¬ Outranks q p := lt_asymm h

theorem alternates_iff : Alternates p q ↔ ¬ Outranks p q ∧ ¬ Outranks q p := by
  simp only [Outranks, Alternates, not_lt]; exact le_antisymm_iff

/-- Of two arguments one is selected as subject over the other, or they alternate. -/
theorem outranks_or_alternates_or_outranks (p q : EntailmentProfile) :
    Outranks p q ∨ Alternates p q ∨ Outranks q p :=
  (lt_trichotomy q.selectionRank p.selectionRank).imp_right (Or.imp_left Eq.symm)

theorem alternates_equivalence : Equivalence Alternates := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

theorem Outranks.of_alternates_left (h : Outranks p q) (h' : Alternates p r) : Outranks r q :=
  lt_of_lt_of_eq h h'

theorem Outranks.of_alternates_right (h : Outranks p q) (h' : Alternates q r) : Outranks p r :=
  lt_of_eq_of_lt h'.symm h

theorem outranks_of_protoAgent_ssubset (h : q.protoAgent ⊂ p.protoAgent) : Outranks p q :=
  outranks_iff.2 (.inl (Finset.card_lt_card h))

theorem outranks_of_protoAgent_nonempty (hp : p.protoAgent.Nonempty) (hq : q.protoAgent = ∅) :
    Outranks p q :=
  outranks_iff.2 (.inl (by simpa [hq] using hp.card_pos))

/-! ### Monotonicity -/

/-- A profile with at least the Proto-Agent and at most the Proto-Patient entailments of another
ranks at least as high. -/
theorem selectionRank_mono (ha : q.protoAgent ⊆ p.protoAgent)
    (hp : p.protoPatient ⊆ q.protoPatient) : q.selectionRank ≤ p.selectionRank :=
  Prod.Lex.toLex_mono
    ⟨Finset.card_le_card ha, OrderDual.toDual_le_toDual.2 (Finset.card_le_card hp)⟩

theorem outranks_of_protoPatient_ssubset (ha : q.protoAgent ⊆ p.protoAgent)
    (hp : p.protoPatient ⊂ q.protoPatient) : Outranks p q :=
  Prod.Lex.toLex_strictMono <| Prod.mk_lt_mk.2 <| .inr
    ⟨Finset.card_le_card ha, OrderDual.toDual_lt_toDual.2 (Finset.card_lt_card hp)⟩

/-- A further Proto-Agent entailment raises an argument. -/
theorem insert_outranks (hf : f ∈ ProtoRoleFeature.agentCluster) (hfp : f ∉ p) :
    Outranks (insert f p) p :=
  outranks_of_protoAgent_ssubset <| by
    rw [protoAgent_insert_of_mem hf]
    exact Finset.ssubset_insert fun h ↦ hfp (mem_protoAgent.1 h).1

/-- A further Proto-Patient entailment lowers an argument. -/
theorem outranks_insert (hf : f ∈ ProtoRoleFeature.patientCluster) (hfp : f ∉ p) :
    Outranks p (insert f p) :=
  outranks_of_protoPatient_ssubset
    (protoAgent_insert_of_notMem (ProtoRoleFeature.notMem_agentCluster hf) p).subset <| by
    rw [protoPatient_insert_of_mem hf]
    exact Finset.ssubset_insert fun h ↦ hfp (mem_protoPatient.1 h).1

/-- Of two arguments that alternate, one that acquires a Proto-Patient entailment is outranked
by the other. -/
theorem Alternates.outranks_insert (h : Alternates p q)
    (hf : f ∈ ProtoRoleFeature.patientCluster) (hfq : f ∉ q) : Outranks p (insert f q) :=
  (EntailmentProfile.outranks_insert hf hfq).of_alternates_left (alternates_equivalence.symm h)

/-- Of two arguments that alternate, one that acquires a Proto-Agent entailment outranks the
other. -/
theorem Alternates.insert_outranks (h : Alternates p q)
    (hf : f ∈ ProtoRoleFeature.agentCluster) (hfp : f ∉ p) : Outranks (insert f p) q :=
  (EntailmentProfile.insert_outranks hf hfp).of_alternates_right h

-- The experiencer and the stimulus of a stative psychological predicate alternate, and the
-- experiencer of an inchoative one, which changes state, is outranked ([dowty-1991] pp. 579–580).
example : Alternates {.sentience} {.causation} := by decide

example : Outranks {.causation} (insert .changeOfState {.sentience}) :=
  Alternates.outranks_insert (q := {.sentience}) (by decide) (by decide) (by decide)

/-! ### Object selection -/

variable (p q)

/-- Of two nonsubject arguments, the one with more Proto-Patient entailments is lexicalized as
direct object and the other as oblique ([dowty-1991] (33)). -/
def DirectObjectOver : Prop := #q.protoPatient < #p.protoPatient

/-- Two nonsubject arguments with equal Proto-Patient counts may either be direct object
([dowty-1991] (33)). -/
def EitherObject : Prop := #p.protoPatient = #q.protoPatient

instance : Decidable (DirectObjectOver p q) := inferInstanceAs (Decidable (_ < _))
instance : Decidable (EitherObject p q) := inferInstanceAs (Decidable (_ = _))

variable {p q}

instance isStrictWeakOrder_directObjectOver :
    IsStrictWeakOrder EntailmentProfile DirectObjectOver :=
  haveI : IsStrictWeakOrder ℕᵒᵈ (· < ·) := isStrictWeakOrder_of_isOrderConnected
  inferInstanceAs (IsStrictWeakOrder _
    (InvImage (· < ·) fun p : EntailmentProfile ↦ OrderDual.toDual #p.protoPatient))

theorem DirectObjectOver.trans (h : DirectObjectOver p q) (h' : DirectObjectOver q r) :
    DirectObjectOver p r :=
  lt_trans h' h

theorem eitherObject_iff :
    EitherObject p q ↔ ¬ DirectObjectOver p q ∧ ¬ DirectObjectOver q p := by
  simp only [DirectObjectOver, EitherObject, not_lt]; exact le_antisymm_iff

theorem directObjectOver_of_protoPatient_ssubset (h : q.protoPatient ⊂ p.protoPatient) :
    DirectObjectOver p q :=
  Finset.card_lt_card h

/-- An argument that alternates with another for subject may equally be direct object. -/
theorem Alternates.eitherObject (h : Alternates p q) : EitherObject p q :=
  (alternates_iff_card.1 h).2

end ArgumentStructure.EntailmentProfile
