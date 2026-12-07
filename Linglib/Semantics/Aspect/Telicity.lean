module

public import Linglib.Core.Order.Minimals
public import Linglib.Semantics.Events.Precedence
public import Linglib.Semantics.Events.Trajectory
public import Linglib.Semantics.Mereology.Relation
public import Mathlib.Order.Comparable

/-!
# Telicity

Krifka treats telicity as a property of event predicates: a predicate is telic when every part
of one of its events that it also applies to is both an initial and a final part of that event.
[Quantized predicates are telic](##Aspect.isTelic_of_qua) though not conversely, since a
predicate that fixes the run time, *from three to four*,
[is telic](##Aspect.isTelic_runTime_eq) without being quantized, as is one that [fixes the two ends
of an injective trajectory](##Aspect.isTelic_of_injective), and
[cumulative](##Aspect.not_isTelic_of_cum) or [divisive](##Aspect.not_isTelic_of_div) predicates
that apply to events with successive parts are not. The thematic relations from which telicity
originates are in `Semantics/Aspect/Incremental.lean`.

## Implementation notes

Temporal precedence is a parameter of the telicity notions. The proofs use only that parts of an
event neither precede nor follow it, `NoPartPrecedes`, which follows from Krifka's axiom that
overlapping events do not precede each other (`noPartPrecedes_of_overlap`) and holds of any
temporal precedence on a part structure of events (`IsTemporalPrecedence.noPartPrecedes`) and of
precedence by the run times of a monotone trace (`noPartPrecedes_precedes`). A final part is an
initial part under the converse precedence, so results about final parts are transported, and
an initial part is a minimal part in the order of precedence, which is why precedence is a strict
order.

## References

* [krifka-1989], [krifka-1998], [champollion-krifka-2016]
-/

@[expose] public section

namespace Aspect

open Mereology
open scoped SetRel

/-! ### Telicity by initial and final parts -/

section InitialFinal

variable {β : Type*}

section Telicity

variable [PartialOrder β] (precedes : β → β → Prop)

/-- Parts of an event neither precede nor follow it: events ordered by precedence are
incomparable by parthood. -/
def NoPartPrecedes : Prop := ∀ ⦃a b : β⦄, precedes a b → IncompRel (· ≤ ·) a b

variable {precedes}

theorem NoPartPrecedes.swap (h : NoPartPrecedes precedes) :
    NoPartPrecedes (Function.swap precedes) :=
  fun _ _ hp ↦ (h hp).symm

/-- Parts of an event neither precede nor follow it if overlapping events do not precede each
other ([krifka-1998] (35)). -/
theorem noPartPrecedes_of_overlap (h : ∀ ⦃a b⦄, Overlap a b → ¬ precedes a b) :
    NoPartPrecedes precedes := fun _ _ hp ↦
  ⟨fun hle ↦ h (.of_le hle) hp, fun hle ↦ h (.symm (.of_le hle)) hp⟩

variable (precedes) [IsStrictOrder β precedes]

/-- An initial part of an event is a part that no part of the event precedes: a minimal element
of the parts of the event in the order of precedence. -/
def IsInitialPart (e' e : β) : Prop :=
  e' ∈ (partialOrderOfSO precedes).toPreorder.minimals (Set.Iic e)

/-- A final part of an event is a part that no part of the event follows, an initial part under
the converse precedence. -/
abbrev IsFinalPart (e' e : β) : Prop := IsInitialPart (Function.swap precedes) e' e

/-- A set of events is telic when every part in it of one of its events is an initial and a final
part of that event. -/
def IsTelic (s : Set β) : Prop :=
  ∀ ⦃e e'⦄, e ∈ s → e' ∈ s → e' ≤ e → IsInitialPart precedes e' e ∧ IsFinalPart precedes e' e

variable {precedes} {s : Set β} {e e' e'' : β}

theorem isInitialPart_iff :
    IsInitialPart precedes e' e ↔ e' ≤ e ∧ ∀ ⦃e''⦄, e'' ≤ e → ¬ precedes e'' e' :=
  Preorder.mem_minimals_iff.trans <| and_congr_right fun _ ↦
    ⟨fun h _ h'' hp ↦ (h h'' (.inr hp)).elim (fun heq ↦ irrefl_of precedes _ (heq ▸ hp))
        fun hp' ↦ irrefl_of precedes _ (_root_.trans hp hp'),
      fun h _ h'' hle ↦ hle.elim (fun heq ↦ .inl heq.symm) fun hp ↦ (h h'' hp).elim⟩

theorem IsInitialPart.le (h : IsInitialPart precedes e' e) : e' ≤ e := (isInitialPart_iff.mp h).left

theorem IsInitialPart.not_precedes (h : IsInitialPart precedes e' e) (h'' : e'' ≤ e) :
    ¬ precedes e'' e' := (isInitialPart_iff.mp h).right h''

theorem IsTelic.isInitialPart (h : IsTelic precedes s) (he : e ∈ s) (he' : e' ∈ s) (hle : e' ≤ e) :
    IsInitialPart precedes e' e := (h he he' hle).left

theorem IsTelic.isFinalPart (h : IsTelic precedes s) (he : e ∈ s) (he' : e' ∈ s) (hle : e' ≤ e) :
    IsFinalPart precedes e' e := (h he he' hle).right

/-- A set of events is telic iff a part in it of one of its events neither precedes nor follows
any part of that event. -/
theorem isTelic_iff :
    IsTelic precedes s ↔
      ∀ ⦃e e'⦄, e ∈ s → e' ∈ s → e' ≤ e → ∀ ⦃e''⦄, e'' ≤ e → IncompRel precedes e'' e' :=
  ⟨fun h _ _ he he' hle _ h'' ↦
      ⟨(h.isInitialPart he he' hle).not_precedes h'', (h.isFinalPart he he' hle).not_precedes h''⟩,
    fun h _ _ he he' hle ↦
      ⟨isInitialPart_iff.mpr ⟨hle, fun _ h'' ↦ (h he he' hle h'').left⟩,
        isInitialPart_iff.mpr ⟨hle, fun _ h'' ↦ (h he he' hle h'').right⟩⟩⟩

theorem isInitialPart_self (h : NoPartPrecedes precedes) (e : β) :
    IsInitialPart precedes e e :=
  isInitialPart_iff.mpr ⟨le_rfl, fun _ h' hp ↦ (h hp).not_le h'⟩

theorem isFinalPart_self (h : NoPartPrecedes precedes) (e : β) : IsFinalPart precedes e e :=
  isInitialPart_self h.swap e

theorem IsTelic.swap (h : IsTelic precedes s) : IsTelic (Function.swap precedes) s :=
  fun _ _ he he' hle ↦ ⟨h.isFinalPart he he' hle, h.isInitialPart he he' hle⟩

theorem IsTelic.subset {t : Set β} (h : IsTelic precedes s) (hts : t ⊆ s) : IsTelic precedes t :=
  fun _ _ he he' hle ↦ h (hts he) (hts he') hle

/-- Quantized predicates are telic. -/
theorem isTelic_of_qua (h : NoPartPrecedes precedes) (hP : QUA s) :
    IsTelic precedes s := fun e e' he he' hle ↦ by
  obtain rfl : e' = e := by_contra fun hne ↦ hP he' he hne hle
  exact ⟨isInitialPart_self h _, isFinalPart_self h _⟩

end Telicity

/-! ### Precedence by run times -/

section Precedence

open Event

/-- Parts of an event neither precede nor follow it. -/
theorem _root_.IsTemporalPrecedence.noPartPrecedes [SemilatticeSup β] (r : β → β → Prop)
    [IsTemporalPrecedence β r] : NoPartPrecedes r :=
  noPartPrecedes_of_overlap fun _ _ ↦ IsTemporalPrecedence.not_of_overlap

/-- Under a monotone trace, parts of an event neither precede nor follow it by run times. -/
theorem noPartPrecedes_precedes [PartialOrder β] {T : Type*} [Preorder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ) : NoPartPrecedes (Precedes τ) := fun a b hp ↦
  ⟨fun hle ↦ hp.not_ge ((NonemptyInterval.le_def.1 (hτ hle)).1.trans (τ a).fst_le_snd),
    fun hle ↦ hp.not_ge ((τ b).fst_le_snd.trans (NonemptyInterval.le_def.1 (hτ hle)).2)⟩

/-- A predicate is telic if the parts of its events that it also applies to have the run times of
those events: such a part runs as long as the event, so it neither precedes nor follows a part of
it. -/
theorem isTelic_of_runTime_eq [PartialOrder β] {T : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ) {s : Set β}
    (h : ∀ ⦃e e'⦄, e ∈ s → e' ∈ s → e' ≤ e → τ e' = τ e) : IsTelic (Precedes τ) s :=
  isTelic_iff.mpr fun e e' he he' hle e'' h'' ↦ by
    have hτe : τ e' = τ e := h he he' hle
    exact ⟨fun hp ↦ (noPartPrecedes_precedes hτ
        (show Precedes τ e'' e by rwa [precedes_iff, ← hτe])).not_le h'',
      fun hp ↦ (noPartPrecedes_precedes hτ
        (show Precedes τ e e'' by rwa [precedes_iff, ← hτe])).not_ge h''⟩

/-- A predicate that fixes the run time is telic. -/
theorem isTelic_runTime_eq [PartialOrder β] {T : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ) (I : NonemptyInterval T) :
    IsTelic (Precedes τ) {e | τ e = I} :=
  isTelic_of_runTime_eq hτ fun _ _ he he' _ ↦ he'.trans he.symm

/-- Along an injective trajectory `γ` of times, a predicate that fixes the source and the goal of
its events is telic, as *walk from the university to the capitol* is. -/
theorem isTelic_of_injective [PartialOrder β] {T G : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ) {γ : T → G} (hγ : Function.Injective γ)
    (u v : G) : IsTelic (Precedes τ) {e | source τ γ e = u ∧ goal τ γ e = v} :=
  isTelic_of_runTime_eq hτ fun _ _ he he' _ ↦
    runTime_eq_of_source_eq_of_goal_eq hγ (he'.1.trans he.1.symm) (he'.2.trans he.2.symm)

/-- When an event has a part at each of its times, a part of an event of a telic predicate that
the predicate also applies to has the run time of the event: a shorter part would precede or
follow the part at a time it leaves out. -/
theorem IsTelic.runTime_eq [PartialOrder β] {T : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ)
    (hpt : ∀ e, ∀ t ∈ τ e, ∃ e'' ≤ e, τ e'' = NonemptyInterval.pure t) {s : Set β}
    (h : IsTelic (Precedes τ) s) {e e' : β} (he : e ∈ s) (he' : e' ∈ s) (hle : e' ≤ e) :
    τ e' = τ e := by
  have hi := isTelic_iff.mp h he he' hle
  have hsub := NonemptyInterval.le_def.1 (hτ hle)
  refine NonemptyInterval.ext (Prod.ext (hsub.1.antisymm' (not_lt.1 fun hlt ↦ ?_))
    (hsub.2.antisymm (not_lt.1 fun hlt ↦ ?_)))
  · obtain ⟨e'', h'', ht⟩ := hpt e (τ e).fst ⟨le_rfl, (τ e).fst_le_snd⟩
    exact (hi h'').left (show (τ e'').snd < (τ e').fst by rwa [ht])
  · obtain ⟨e'', h'', ht⟩ := hpt e (τ e).snd ⟨(τ e).fst_le_snd, le_rfl⟩
    exact (hi h'').right (show (τ e').snd < (τ e'').fst by rwa [ht])

/-- When an event has a part at each of its times, a predicate is telic under precedence of run
times if and only if the parts of its events that it also applies to have the run times of those
events. -/
theorem isTelic_precedes_iff [PartialOrder β] {T : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : Monotone τ)
    (hpt : ∀ e, ∀ t ∈ τ e, ∃ e'' ≤ e, τ e'' = NonemptyInterval.pure t) {s : Set β} :
    IsTelic (Precedes τ) s ↔ ∀ ⦃e e'⦄, e ∈ s → e' ∈ s → e' ≤ e → τ e' = τ e :=
  ⟨fun h _ _ he he' hle ↦ h.runTime_eq hτ hpt he he' hle, isTelic_of_runTime_eq hτ⟩

/-- When an event has a part at each of its times and a proper part of an event has a shorter run
time, a predicate is telic under precedence of run times if and only if it is quantized. -/
theorem isTelic_precedes_iff_qua [PartialOrder β] {T : Type*} [LinearOrder T]
    {τ : β → NonemptyInterval T} (hτ : StrictMono τ)
    (hpt : ∀ e, ∀ t ∈ τ e, ∃ e'' ≤ e, τ e'' = NonemptyInterval.pure t) {s : Set β} :
    IsTelic (Precedes τ) s ↔ QUA s :=
  (isTelic_precedes_iff hτ.monotone hpt).trans
    ⟨fun h _ he' _ he hne hle ↦ (hτ (hle.lt_of_ne hne)).ne (h he he' hle),
      fun h _ _ he he' hle ↦ congrArg τ (h.eq he' he hle)⟩

end Precedence

/-- A cumulative predicate true of two events, a part of one following the other, is not
telic. -/
theorem not_isTelic_of_cum [SemilatticeSup β] {precedes : β → β → Prop}
    [IsStrictOrder β precedes] {s : Set β}
    (hP : CUM s) {e e' e'' : β} (he : e ∈ s) (he' : e' ∈ s) (h'' : e'' ≤ e)
    (hp : precedes e' e'') : ¬ IsTelic precedes s :=
  fun hT ↦ (isTelic_iff.mp hT (hP he he') he' le_sup_right (h''.trans le_sup_left)).right hp

theorem not_isTelic_of_precedes [PartialOrder β] {precedes : β → β → Prop}
    [IsStrictOrder β precedes] {s : Set β} {e e' e'' : β} (he : e ∈ s) (he' : e' ∈ s)
    (h' : e' ≤ e) (h'' : e'' ≤ e) (hp : precedes e' e'') : ¬ IsTelic precedes s :=
  fun hT ↦ (isTelic_iff.mp hT he he' h' h'').right hp

/-- A divisive predicate true of an event with a part preceding another part is not telic, as
the divisive reference of activities makes them atelic ([champollion-krifka-2016]). -/
theorem not_isTelic_of_div [PartialOrder β] {precedes : β → β → Prop}
    [IsStrictOrder β precedes] {s : Set β}
    (hP : DIV s) {e e' e'' : β} (he : e ∈ s) (h' : e' ≤ e) (h'' : e'' ≤ e)
    (hp : precedes e' e'') : ¬ IsTelic precedes s :=
  not_isTelic_of_precedes he (hP h' he) h' h'' hp

end InitialFinal

end Aspect
