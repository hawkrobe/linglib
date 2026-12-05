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

* `ComparativeProbability.Probably`: `a` is strictly more likely than its complement.
* `ComparativeProbability.RightUnion`: Halpern's union property `J`.
* `ComparativeProbability.DeterminedBySingletons`: comparisons with a single world reduce to
  comparisons of single worlds, Halpern's second property of Lewis's comparative possibility.
* `ComparativeProbability.Qualitative`: Halpern's condition Pl4, which makes the strict order
  concentrate likelihood in the common part of two unions.

## Main results

* `ComparativeProbability.mustToProbably_eq_top_iff`,
  `ComparativeProbability.probablyToMight_ne_bot_iff`: for the quantifiers `a = ⊤` and `a ≠ ⊥` over
  the epistemic space, V6 says that the tautology is probable and V7 that the contradiction is not.
* `ComparativeProbability.strictDisjunctionIntro_iff`: over a monotone order, V13 says that an event
  at least as likely as a disjunction it is part of leaves the rest no more likely than `⊥`.
* `ComparativeProbability.chancyModusTollens_iff`: V9 is V8 by contraposition, whatever the
  conditional.
* `ComparativeProbability.chancyModusPonens_of_conditionalToComparative`: V10 and V11 give V8.
* `ComparativeProbability.equiprobabilityCollapse_of_rightUnion`,
  `ComparativeProbability.hamblinCollapse_of_equiprobabilityCollapse`,
  `complementTransfer_of_equiprobabilityCollapse`: I1 gives I2, as Yalcin derives it, and I2 gives
  I3 and V12, so V12 holds of the l-lifting, as in Holliday and Icard's Fact 1.
* `ComparativeProbability.Qualitative.asymmRel_sup`: in a qualitative order strict comparisons add
  over disjoint unions.
* `ComparativeProbability.Qualitative.conjunctivitis`: a qualitative order validates E1, so that
  what is probable is closed under conjunction.
* `ComparativeProbability.qualitative_of_rightUnion`,
  `ComparativeProbability.conjunctivitis_of_rightUnion`: over a total order, I1 makes the order
  qualitative and so gives E1.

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

/-- The order a monotone `f` with linearly ordered values induces has the union property iff `f`
sends joins to maxima, as a possibility measure does. -/
theorem rightUnion_preimage_ge_iff {β : Type*} [LinearOrder β] {f : α → β} (hf : Monotone f) :
    RightUnion (f ⁻¹'o (· ≥ ·)) ↔ ∀ a b, f (a ⊔ b) = f a ⊔ f b := by
  refine ⟨fun h a b ↦ (sup_le (hf le_sup_left) (hf le_sup_right)).antisymm' ?_,
    fun h a b c hb hc ↦ by simpa [Order.Preimage, h] using And.intro hb hc⟩
  rcases le_total (f a) (f b) with hab | hab
  · exact (h b a b hab le_rfl).trans le_sup_right
  · exact (h a a b le_rfl hab).trans le_sup_left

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
/-- E1, Conjunctivitis, holds when `△a` and `△b` give `△(a ⊓ b)`. It is Halpern's condition
for beliefs to be closed under conjunction. -/
def Conjunctivitis : Prop := ∀ a b : α, Probably r a → Probably r b → Probably r (a ⊓ b)
/-- A relation is qualitative when, for pairwise disjoint `a`, `b` and `c`, `(a ⊔ b) ≻ c` and
`(a ⊔ c) ≻ b` give `a ≻ (b ⊔ c)`: Halpern's condition Pl4 on a plausibility measure. -/
def Qualitative : Prop := ∀ a b c : α, Disjoint a b → Disjoint a c → Disjoint b c →
  AsymmRel r (a ⊔ b) c → AsymmRel r (a ⊔ c) b → AsymmRel r a (b ⊔ c)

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
    have := (rel_iff_sdiff b (a ⊔ b)).1 hb
    rwa [sdiff_eq_bot_iff.2 le_sup_right, sup_sdiff_right_self] at this

end Mono

section Trans

variable [IsTrans α r]

theorem positiveFormTransfer [IsComplementReversing r] : PositiveFormTransfer r :=
  fun _ _ hba ha ↦ AsymmRel.trans_le (asymmRel_of_rel_of_asymmRel hba ha) (rel_compl_compl _ _ hba)

theorem complementTransfer [IsComplementReversing r] : ComplementTransfer r :=
  fun _ _ hba ha ↦ _root_.trans (_root_.trans hba ha) (rel_compl_compl _ _ hba)

/-- I2 makes V12 trivial, since `a ≽ aᶜ` already gives `a ≽ bᶜ`. -/
theorem complementTransfer_of_equiprobabilityCollapse (h : EquiprobabilityCollapse r) :
    ComplementTransfer r :=
  fun a b hba ha ↦ _root_.trans hba (h a bᶜ ha)

/-- The union property gives I2, as Yalcin derives it, since I1 for `a`, `a` and `aᶜ` gives
`a ≽ ⊤` and V5 does the rest. -/
theorem equiprobabilityCollapse_of_rightUnion [IsLikelihoodMono r] (hJ : RightUnion r) :
    EquiprobabilityCollapse r := fun a _ ha ↦
  _root_.trans (sup_compl_eq_top (x := a) ▸ hJ a a aᶜ (mono _ _ le_rfl) ha) (mono _ _ le_top)

theorem _root_.AsymmRel.mono_of_le [IsLikelihoodMono r] {a a' b b' : α} (h : AsymmRel r a b)
    (ha : a ≤ a') (hb : b' ≤ b) : AsymmRel r a' b' :=
  ⟨_root_.trans (IsLikelihoodMono.mono a a' ha) (_root_.trans h.1 (IsLikelihoodMono.mono b' b hb)),
    fun h' ↦ h.2 (_root_.trans (IsLikelihoodMono.mono b' b hb)
      (_root_.trans h' (IsLikelihoodMono.mono a a' ha)))⟩

/-- In a qualitative relation strict comparisons add over disjoint unions. -/
theorem Qualitative.asymmRel_sup [IsLikelihoodMono r] {a b c d : α} (h : Qualitative r)
    (hd : Disjoint (a ⊔ c) (b ⊔ d)) (hab : AsymmRel r a b) (hcd : AsymmRel r c d) :
    AsymmRel r (a ⊔ c) (b ⊔ d) := by
  have := h (a ⊔ c) (b \ d) d (hd.mono_right (sdiff_le.trans le_sup_left))
    (hd.mono_right le_sup_right) disjoint_sdiff_self_left
    (hcd.mono_of_le (le_sup_of_le_left le_sup_right) le_rfl)
    (hab.mono_of_le (le_sup_of_le_left le_sup_left) sdiff_le)
  rwa [sdiff_sup_self] at this

/-- A qualitative relation validates Conjunctivitis: Halpern's Pl4 for `a ⊓ b`, `bᶜ` and
`aᶜ ⊓ b`. -/
theorem Qualitative.conjunctivitis [IsLikelihoodMono r] (h : Qualitative r) :
    Conjunctivitis r := by
  intro a b ha hb
  have e₁ : a ⊓ b ⊔ aᶜ ⊓ b = b := by rw [← inf_sup_right, sup_compl_eq_top, top_inf_eq]
  have e₂ : bᶜ ⊔ aᶜ ⊓ b = (a ⊓ b)ᶜ := by
    rw [sup_inf_left, compl_sup_eq_top, inf_top_eq, compl_inf, sup_comm]
  rw [Probably, ← e₂]
  refine h _ _ _ (disjoint_compl_right.mono_left inf_le_right)
    (disjoint_compl_right.mono inf_le_left inf_le_left)
    (disjoint_compl_left.mono_right inf_le_right) ?_ (by rwa [e₁])
  refine AsymmRel.trans_le (asymmRel_of_rel_of_asymmRel (mono _ _ ?_) ha) (mono _ _ inf_le_left)
  rw [sup_comm, sup_inf_left, compl_sup_eq_top, inf_top_eq]
  exact le_sup_right

/-- Over a total order the union property makes the relation qualitative, as Halpern notes of
Lewis's comparative possibility. -/
theorem qualitative_of_rightUnion [IsLikelihoodMono r] [Std.Total r] (hJ : RightUnion r) :
    Qualitative r := by
  intro a b c _ _ _ hab hac
  have hrefl (x : α) : r x x := mono _ _ le_rfl
  rcases total_of r a b with h | h
  · have hc : r a c := trans_of r (hJ _ _ _ (hrefl a) h) hab.1
    refine ⟨hJ _ _ _ h hc, fun hbc ↦ ?_⟩
    rcases total_of r b c with h' | h'
    · exact hac.2 (hJ _ _ _ (trans_of r (trans_of r (hJ _ _ _ (hrefl b) h') hbc) (hrefl a)) h')
    · exact hab.2 (hJ _ _ _ (trans_of r (hJ _ _ _ h' (hrefl c)) hbc) h')
  · have hbc : AsymmRel r b c := asymmRel_of_rel_of_asymmRel (hJ _ _ _ h (hrefl b)) hab
    rcases total_of r a c with h' | h'
    · exact absurd h (asymmRel_of_rel_of_asymmRel (hJ _ _ _ (hrefl a) h') hac).2
    · exact absurd hbc.1 (asymmRel_of_rel_of_asymmRel (hJ _ _ _ h' (hrefl c)) hac).2

/-- Over a total order the union property gives Conjunctivitis. -/
theorem conjunctivitis_of_rightUnion [IsLikelihoodMono r] [Std.Total r] (hJ : RightUnion r) :
    Conjunctivitis r :=
  (qualitative_of_rightUnion hJ).conjunctivitis

end Trans

end ComparativeProbability
