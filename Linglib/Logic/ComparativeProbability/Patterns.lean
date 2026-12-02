module

public import Linglib.Core.Order.Antisymmetrization
public import Linglib.Logic.ComparativeProbability.Defs

/-!
# Validity patterns for comparative probability

Yalcin assesses semantics for *probably* and the comparative *at least as likely as* against
inference patterns: the intuitively valid V1–V12, the invalid I1–I3, and the questionable
Conjunctivitis E1. Holliday and Icard's Figure 1 keeps his labels for V1–V7, V11, V12 and
I1–I3, leaves out the conditional patterns V8–V10 and E1, and adds V13, which Lassiter defends
against symmetric fuzzy measures. A pattern that some account fails is a predicate on a
likelihood relation `r` on a Boolean algebra, with the account's modals (V6, V7) and conditional
(V8–V10) as parameters; I1 is `RightUnion`. The patterns V1–V5 hold of every monotone transitive
relation and are lemmas: V1 holds of any relation, V2 and V3 say that *probably* is upward
closed, and V4 and V5 that `⊥` is least likely and `⊤` most.

A likelihood order defines *probably*: `△a` holds when `a` is strictly more likely than its
complement, as in the logics of comparative probability that Holliday and Icard compare. Over a
monotone order the contradiction is never probable and, when the order is non-trivial, the
tautology always is; over a monotone transitive order *probably* is upward closed.

## Main definitions

* `Probably`: `a` is strictly more likely than its complement.
* `RightUnion`: Halpern's union property `J`.
* `DeterminedBySingletons`: comparisons with a single world reduce to comparisons of single
  worlds, Halpern's second property of Lewis's comparative possibility.

## Main statements

* `mustToProbably_eq_top_iff`, `probablyToMight_ne_bot_iff`: for the quantifiers `a = ⊤` and
  `a ≠ ⊥` over the epistemic space, V6 says that the tautology is probable and V7 that the
  contradiction is not.
* `strictDisjunctionIntro_iff`: over a monotone order, V13 says that an event at least as
  likely as a disjunction it is part of leaves the rest no more likely than `⊥`.
* `chancyModusTollens_iff`: V9 is V8 by contraposition, whatever the conditional.
* `chancyModusPonens_of_conditionalToComparative`: V10 and V11 give V8.
* `equiprobabilityCollapse_of_rightUnion`, `hamblinCollapse_of_equiprobabilityCollapse`,
  `complementTransfer_of_equiprobabilityCollapse`: I1 gives I2, as Yalcin derives it, and I2
  gives I3 and V12, so V12 holds of the l-lifting, as in Holliday and Icard's Fact 1.
* `conjunctivitis_of_rightUnion`: over a total order, I1 gives E1.

## References

* [yalcin-2010]
* [holliday-icard-2013]
* [halpern-2003]
* [lassiter-2015]
-/

@[expose] public section

namespace ComparativeProbability

section Probably

variable {α : Type*} [BooleanAlgebra α] {r : α → α → Prop} {a b : α}

/-! ### *Probably* -/

/-- `Probably r a` ("`△a`") says that `a` is strictly more likely than its complement. -/
def Probably (r : α → α → Prop) (a : α) : Prop := AsymmRel r a aᶜ

/-- A relation is right-union closed, Halpern's axiom `J`, when `a ≽ b` and `a ≽ c` give
`a ≽ (b ⊔ c)`. This union property separates the l-lifting from the additive semantics. -/
def RightUnion {β : Type*} [SemilatticeSup β] (r : β → β → Prop) : Prop :=
  ∀ a b c, r a b → r a c → r a (b ⊔ c)

/-- A relation on propositions is determined by singletons when `r A {b}` gives some `a ∈ A`
with `r {a} {b}`. With `RightUnion` it characterizes Lewis's comparative possibility. -/
def DeterminedBySingletons {β : Type*} (r : Set β → Set β → Prop) : Prop :=
  ∀ (A : Set β) (b : β), r A {b} → ∃ a ∈ A, r {a} {b}

theorem Probably.mono [IsLikelihoodMono r] [IsTrans α r] (hab : a ≤ b) (ha : Probably r a) :
    Probably r b :=
  AsymmRel.trans_le (asymmRel_of_rel_of_asymmRel (IsLikelihoodMono.mono _ _ hab) ha)
    (IsLikelihoodMono.mono _ _ (compl_le_compl hab))

/-- V1: an event and its complement are not both probable. -/
theorem Probably.not_compl (ha : Probably r a) : ¬ Probably r aᶜ := fun h ↦
  ha.2 (by simpa using h.1)

theorem probably_top [IsLikelihoodMono r] [IsNontrivial r] : Probably r ⊤ := by
  rw [Probably, compl_top]
  exact ⟨rel_bot _, IsNontrivial.bot_not_ge_top⟩

theorem not_probably_bot [IsLikelihoodMono r] : ¬ Probably r ⊥ := fun h ↦
  h.2 (by rw [compl_bot]; exact top_rel _)

end Probably

variable {α : Type*} [BooleanAlgebra α] (r : α → α → Prop)

/-- V6, *must* to *probably*, holds when `□a` gives `△a` for the account's necessity modal. -/
def MustToProbably (must : α → Prop) : Prop := ∀ a : α, must a → Probably r a
/-- V7, *probably* to *might*, holds when `△a` gives `◇a` for the account's possibility
modal. -/
def ProbablyToMight (might : α → Prop) : Prop := ∀ a : α, Probably r a → might a
/-- V8, chancy modus ponens, holds when *if `a`, `b`* and `△a` give `△b` for the account's
indicative conditional. -/
def ChancyModusPonens (ifThen : α → α → Prop) : Prop :=
  ∀ a b : α, ifThen a b → Probably r a → Probably r b
/-- V9, chancy modus tollens, holds when *if `a`, `b`* and `¬△b` give `¬△a`. -/
def ChancyModusTollens (ifThen : α → α → Prop) : Prop :=
  ∀ a b : α, ifThen a b → ¬ Probably r b → ¬ Probably r a
/-- V10, conditional to comparative, holds when *if `a`, `b`* gives `b ≽ a`. -/
def ConditionalToComparative (ifThen : α → α → Prop) : Prop := ∀ a b : α, ifThen a b → r b a
/-- V11, positive form transfer, holds when `b ≽ a` and `△a` give `△b`. -/
def PositiveFormTransfer : Prop := ∀ a b : α, r b a → Probably r a → Probably r b
/-- V12, complement transfer, holds when `b ≽ a` and `a ≽ aᶜ` give `b ≽ bᶜ`. -/
def ComplementTransfer : Prop := ∀ a b : α, r b a → r a aᶜ → r b bᶜ
/-- V13, strict disjunction introduction, holds when `(a \ b) ≻ ⊥` gives `(a ⊔ b) ≻ b`. -/
def StrictDisjunctionIntro : Prop := ∀ a b : α, AsymmRel r (a \ b) ⊥ → AsymmRel r (a ⊔ b) b
/-- I2, collapse of equiprobability into certainty, holds when `a ≽ aᶜ` gives `a ≽ b`. The
premise is Figure 1's one-directional one, where Yalcin writes *as likely as*. -/
def EquiprobabilityCollapse : Prop := ∀ a b : α, r a aᶜ → r a b
/-- I3, Hamblin's collapse, holds when `△a` gives `a ≽ b`. -/
def HamblinCollapse : Prop := ∀ a b : α, Probably r a → r a b
/-- E1, Conjunctivitis, holds when `△a` and `△b` give `△(a ⊓ b)`. -/
def Conjunctivitis : Prop := ∀ a b : α, Probably r a → Probably r b → Probably r (a ⊓ b)

variable {r}

/-- V9 is V8 by contraposition, for any conditional. -/
theorem chancyModusTollens_iff {ifThen : α → α → Prop} :
    ChancyModusTollens r ifThen ↔ ChancyModusPonens r ifThen :=
  ⟨fun h a b hab ha ↦ by_contra (h a b hab · ha), fun h a b hab hb ha ↦ hb (h a b hab ha)⟩

/-- V10 and V11 give V8: the consequent is at least as likely as the probable antecedent. -/
theorem chancyModusPonens_of_conditionalToComparative {ifThen : α → α → Prop}
    (h₁₀ : ConditionalToComparative r ifThen) (h₁₁ : PositiveFormTransfer r) :
    ChancyModusPonens r ifThen := fun a b hab ha ↦ h₁₁ a b (h₁₀ a b hab) ha

/-- V6 for the necessity modal `a = ⊤` says exactly that the tautology is probable. -/
theorem mustToProbably_eq_top_iff : MustToProbably r (· = ⊤) ↔ Probably r ⊤ :=
  ⟨fun h ↦ h ⊤ rfl, fun h _ ha ↦ ha ▸ h⟩

/-- V7 for the possibility modal `a ≠ ⊥` says exactly that the contradiction is not
probable. -/
theorem probablyToMight_ne_bot_iff : ProbablyToMight r (· ≠ ⊥) ↔ ¬ Probably r ⊥ :=
  ⟨fun h hb ↦ h ⊥ hb rfl, fun h _ ha hb ↦ h (hb ▸ ha)⟩

/-- I3 is I2 with a strict premise. -/
theorem hamblinCollapse_of_equiprobabilityCollapse (h : EquiprobabilityCollapse r) :
    HamblinCollapse r := fun a b ha ↦ h a b ha.1

section Mono

variable [IsLikelihoodMono r]

/-- Over a monotone order, V13 says that a proposition at least as likely as a disjunction it
is part of leaves the rest of the disjunction no more likely than `⊥`. -/
theorem strictDisjunctionIntro_iff :
    StrictDisjunctionIntro r ↔ ∀ a b, r b (a ⊔ b) → r ⊥ (a \ b) := by
  refine ⟨fun h a b hb ↦ by_contra fun hne ↦ (h a b ⟨mono _ _ bot_le, hne⟩).2 hb, ?_⟩
  rintro h a b ⟨-, hne⟩
  exact ⟨mono _ _ le_sup_right, fun hc ↦ hne (h a b hc)⟩

theorem strictDisjunctionIntro [IsQualitativeAdditive r] : StrictDisjunctionIntro r :=
  strictDisjunctionIntro_iff.2 fun a b hb ↦ by
    have := (qadd b (a ⊔ b)).1 hb
    rwa [sdiff_eq_bot_iff.2 le_sup_right, sup_sdiff_right_self] at this

end Mono

section Trans

variable [IsTrans α r]

theorem positiveFormTransfer [IsComplementReversing r] : PositiveFormTransfer r :=
  fun _ _ hba ha ↦ AsymmRel.trans_le (asymmRel_of_rel_of_asymmRel hba ha) (complRev _ _ hba)

theorem complementTransfer [IsComplementReversing r] : ComplementTransfer r :=
  fun _ _ hba ha ↦ _root_.trans (_root_.trans hba ha) (complRev _ _ hba)

/-- I2 makes V12 trivial, since `a ≽ aᶜ` already gives `a ≽ bᶜ`. -/
theorem complementTransfer_of_equiprobabilityCollapse (h : EquiprobabilityCollapse r) :
    ComplementTransfer r :=
  fun a b hba ha ↦ _root_.trans hba (h a bᶜ ha)

/-- The union property gives I2, as Yalcin derives it, since I1 for `a`, `a` and `aᶜ` gives
`a ≽ ⊤` and V5 does the rest. -/
theorem equiprobabilityCollapse_of_rightUnion [IsLikelihoodMono r] (hJ : RightUnion r) :
    EquiprobabilityCollapse r := fun a _ ha ↦
  _root_.trans (sup_compl_eq_top (x := a) ▸ hJ a a aᶜ (mono _ _ le_rfl) ha) (mono _ _ le_top)

/-- Over a total order the union property gives Conjunctivitis: a probable `a` is as likely as
`⊤`, the union property passes this to `a ⊓ b` or to `a \ b`, and the second would make `bᶜ` as
likely as `b`. -/
theorem conjunctivitis_of_rightUnion [IsLikelihoodMono r] [Std.Total r] (hJ : RightUnion r) :
    Conjunctivitis r := by
  intro a b ha hb
  have hI3 := hamblinCollapse_of_equiprobabilityCollapse (equiprobabilityCollapse_of_rightUnion hJ)
  have hab : r (a ⊓ b) a := by
    rcases total_of r (a ⊓ b) (a \ b) with h | h
    · simpa [sup_inf_sdiff] using hJ _ _ _ (mono (r := r) _ _ le_rfl) h
    · have h₂ : r (a \ b) a := by
        simpa [sup_comm, sup_inf_sdiff] using hJ _ _ _ (mono (r := r) _ _ le_rfl) h
      have h₃ : r bᶜ (a \ b) := mono _ _ (sdiff_eq (x := a) (y := b) ▸ inf_le_right)
      exact absurd (trans_of r h₃ (trans_of r h₂ (hI3 a b ha))) hb.2
  refine ⟨trans_of r hab (hI3 a _ ha), fun h ↦ ?_⟩
  rw [compl_inf] at h
  rcases total_of r aᶜ bᶜ with h' | h'
  · exact ha.2 (trans_of r (trans_of r (hJ _ _ _ (mono (r := r) _ _ le_rfl) h') h) hab)
  · have hba : r (a ⊓ b) b := trans_of r hab (hI3 a b ha)
    exact hb.2 (trans_of r (trans_of r (hJ _ _ _ h' (mono (r := r) _ _ le_rfl)) h) hba)

end Trans

end ComparativeProbability
