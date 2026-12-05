module

public import Linglib.Semantics.ArgumentStructure.Affectedness
public import Linglib.Semantics.Events.Basic
public import Studies.KennedyLevin2008
public import Linglib.Semantics.Aspect.Telicity
public import Linglib.Semantics.Aspect.Unbounded
public import Linglib.Core.Order.Antichain
public import Linglib.Semantics.Events.Trajectory

/-!
# Beavers (2011): On Affectedness

This file formalizes Beavers's analysis of affectedness as specificity about scalar change. A
predicate relates its theme to a scale, and how strongly it affects the theme is how much it says
about where the theme ends up on that scale. Change is an increase from a contextually given source
to a later goal, following Hay, Kennedy and Levin, so *the soup cooled 5 degrees* effects a
quantized change, *the soup cooled* a non-quantized one, and both entail that the soup changed. The
telic reading that Kennedy and Levin derive for a degree achievement on a scale closed above is a
quantized change to the maximum, and the atelic reading a non-quantized change.

Each degree of affectedness is an existential generalization of the one above it, so the
entailments a predicate has about its theme form one of four sets, the four contentful thematic
roles of patienthood in Beavers's earlier work. A change to a fixed goal is telic and a change to
some goal is not, since an initial part of a rise that has already risen is itself a rise.

An event is related to its theme and its scale together, and a part of the event to a part of the
theme or a part of the scale. A predicate is then telic exactly when all of the theme crosses all
of the scale: its description of the theme and its description of the scale must both be
quantized, so *the ball rolled to the bottom* is telic, and *balls rolled to the bottom* and *the
ball rolled further* are not.

## Implementation notes

* A scale `s` indexes a measure function `m s`. An event's result on `s` is where its theme ends,
  provided the theme started at the contextual source `b` and ended higher, which is SOURCE and
  GOAL (48) with the increase of (43).
* The goal of the measure-phrase reading is `b + n`, fixed only relative to the contextual source,
  whereas Beavers's exemplars of quantized change such as *break* have a lexical goal.
* Hay, Kennedy and Levin judge *broaden the investigation significantly* telic, since its
  difference value has a positive lower bound. Any set of positive difference values gives a
  non-quantized change, and the diagnostics of (63) count only quantized change as telic. The two
  papers define telicity differently, as a bounded difference value and as a predicate that
  describes no proper part of its events.
* Telicity is stated of one theme on one scale, with the parts of an event ordered by their run
  times. The atelicity of a change to some goal assumes that an event has a part at each of its
  times.

* The paper states the Figure/Path Relation (53) informally. The double telicity theorems assume
  the three properties of it that the paper's argument uses, for a relation between pairs of a
  theme and a scale and events: an event has one pair, a proper part of a pair has a proper
  subevent, and a proper subevent has a proper part of the pair.
* A scale is a path with parts in the Figure/Path Relation, as in (45)–(47), and a measure
  function in the result relation. The intervals of degrees are the parts of a measure function's
  scale, with the degrees as atoms, and an event covers the interval from its source to its goal.
* Telicity here is Krifka's, under precedence of run times. Beavers's is quantization, a predicate
  that describes no proper part of its events. The two agree when an event has a part at each of
  its times and a proper part of an event has a shorter run time.

## TODO

* The stretch of a scale that an event covers along a measure function is the interval from its
  source to its goal, and a proper part of the event covers a proper part of it. Whether a proper
  part of the stretch is always covered by a proper part of the event, the other half of the
  Figure/Path Relation for a measure function, is open: it needs the measure to pass through every
  degree between the source and the goal and the event to have a part for each.
* The remaining diagnostics of (63)–(66) and the result-phrase data of §5.

## References

* [J. Beavers, *On Affectedness* (2011)][beavers-2011]
* [J. Hay, C. Kennedy and B. Levin, *Scalar Structure Underlies Telicity in “Degree
  Achievements”* (1999)][hay-kennedy-levin-1999]
* [C. Kennedy and B. Levin, *Measure of Change: The Adjectival Core of Degree Achievements*
  (2008)][kennedy-levin-2008]
* [J. Beavers, *The structure of lexical meaning: Why semantics really matters*
  (2010)][beavers-2010]
-/

@[expose] public section

namespace Beavers2011

open ArgumentStructure HayKennedyLevin1999 Set

variable {α S D T E : Type*} [LinearOrder T] {τ : E → NonemptyInterval T}

/-! ### Scalar change (§4.1) -/

section Result

variable [LinearOrder D]

/-- `Result τ m b x s g e` holds when the theme `x` starts the event `e` at the contextual source
`b` on the scale `s` and ends it at the higher goal `g`, the result relation of (48). -/
def Result (τ : E → NonemptyInterval T) (m : S → α → T → D) (b : D) (x : α) (s : S) (g : D)
    (e : E) : Prop :=
  Event.source τ (m s x) e = b ∧ b < g ∧ Event.goal τ (m s x) e = g

variable {m : S → α → T → D} {b : D} {θ : α → S → E → Prop} {φ : α → E → Prop}

-- (59)
theorem exists_lt_of_nonQuantizedChange (h : NonQuantizedChange θ (Result τ m b) φ) {x : α}
    {e : E} (hx : φ x e) : ∃ s, θ x s e ∧ m s x (τ e).fst < m s x (τ e).snd :=
  let ⟨s, hs, _, h₁, h₂, h₃⟩ := h x e hx
  ⟨s, hs, (h₁.trans_lt h₂).trans_eq h₃.symm⟩

theorem snd_eq_of_quantizedChange {s₀ : S} {g : D} (hθ : ∀ x s e, θ x s e → s = s₀)
    (h : QuantizedChange θ (Result τ m b) φ g) {x : α} {e : E} (hx : φ x e) :
    m s₀ x (τ e).snd = g :=
  h.eq_of_result (f := fun x e ↦ m s₀ x (τ e).snd) (fun x s e hs hr ↦ hθ x s e hs ▸ hr.2.2) hx

-- p. 357
theorem not_quantizedChange_of_snd_ne {s₀ : S} (hθ : ∀ x s e, θ x s e → s = s₀) {x x' : α}
    {e e' : E} (hx : φ x e) (hx' : φ x' e') (hne : m s₀ x (τ e).snd ≠ m s₀ x' (τ e').snd) :
    ¬ ∃ g, QuantizedChange θ (Result τ m b) φ g := fun ⟨_, h⟩ ↦
  hne ((snd_eq_of_quantizedChange hθ h hx).trans (snd_eq_of_quantizedChange hθ h hx').symm)

-- (48): along a nondecreasing measure, the result relation says that the theme's degrees over
-- the run time of the event enter the degrees at or above the goal, from the source to the goal.
theorem result_iff_enters {x : α} {s : S} {g : D} {e : E} (hm : Monotone (m s x)) :
    Result τ m b x s g e ↔ m s x (τ e).fst = b ∧ m s x (τ e).snd = g ∧
      Order.Enters (Event.path τ (m s x) e) (Ici g) := by
  rw [Event.enters_path_iff_of_monotone hm (IsUpperSet.Ici g)]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, not_le.2 (h₁ ▸ h₂), h₃.ge⟩,
    fun ⟨h₁, h₃, h₂, _⟩ ↦ ⟨h₁, h₁ ▸ not_le.1 h₂, h₃⟩⟩

/-- A change to a fixed goal along an injective measure, such as a strictly increasing one, is
telic, the first row of (63) for quantized change. -/
theorem isTelic_result [PartialOrder E] (hτ : Monotone τ) {x : α} {s : S}
    (hm : (m s x).Injective) (g : D) :
    Aspect.IsTelic (Event.Precedes τ) {e | Result τ m b x s g e} :=
  (Aspect.isTelic_of_injective hτ hm b g).subset fun _ h ↦ ⟨h.1, h.2.2⟩

/-- A change to a fixed goal is quantized when a proper part of an event has a shorter run time
and the measure is strictly increasing: a proper part of the event covers a proper part of the
stretch of the scale from the source to the goal, the argument from the Figure/Path Relation for
(54). -/
theorem qua_setOf_result [PartialOrder E] (hτ : StrictMono τ) {x : α} {s : S}
    (hm : StrictMono (m s x)) (g : D) : Mereology.QUA {e | Result τ m b x s g e} :=
  have ht : Mereology.QUA {I : NonemptyInterval D | I.toProd = (b, g)} :=
    fun I (hI : I.toProd = (b, g)) J (hJ : J.toProd = (b, g)) hne _ ↦
      hne (NonemptyInterval.ext (hI.trans hJ.symm))
  (ht.preimage (Event.strictMono_stretch (γ := ⟨m s x, hm.monotone⟩) hτ hm)).subset
    fun _ h ↦ Prod.ext h.1 h.2.2

/-- A change to some goal is atelic when events have a part at each of their times, the first row
of (63) for non-quantized change: a part of a change to one goal that is a change to another goal
is again a change to some goal, as a part of *the ball rolled further* is ((55b)). -/
theorem not_isTelic_exists_result [PartialOrder E] (hτ : Monotone τ)
    (hpt : ∀ e, ∀ t ∈ τ e, ∃ e'' ≤ e, τ e'' = NonemptyInterval.pure t) {x : α} {s : S}
    {g g' : D} {e e' : E} (he : Result τ m b x s g e) (he' : Result τ m b x s g' e')
    (hle : e' ≤ e) (hne : g' ≠ g) :
    ¬ Aspect.IsTelic (Event.Precedes τ) {e | ∃ g, Result τ m b x s g e} := fun hT ↦
  have h : Event.goal τ (m s x) e' = Event.goal τ (m s x) e :=
    congrArg (fun I : NonemptyInterval T ↦ m s x I.snd) (hT.runTime_eq hτ hpt ⟨g, he⟩ ⟨g', he'⟩ hle)
  hne (he'.2.2.symm.trans (h.trans he.2.2))

-- On the intervals of natural numbers, with the time as the theme's degree, rising from 0 to 2
-- is telic and rising from 0 is not: the rise over `[0, 1]` is a part of the rise over `[0, 2]`.
example : Aspect.IsTelic (Event.Precedes id)
    {e : NonemptyInterval ℕ | Result id (fun (_ _ : Unit) t ↦ t) 0 () () 2 e} :=
  isTelic_result monotone_id Function.injective_id 2

example : ¬ Aspect.IsTelic (Event.Precedes id)
    {e : NonemptyInterval ℕ | ∃ g, Result id (fun (_ _ : Unit) t ↦ t) 0 () () g e} :=
  not_isTelic_exists_result monotone_id (fun _ t ht ↦ ⟨.pure t, ht, rfl⟩)
    (e := ⟨(0, 2), by decide⟩) (e' := ⟨(0, 1), by decide⟩) (g := 2) (g' := 1)
    ⟨rfl, by decide, rfl⟩ ⟨rfl, by decide, rfl⟩ (by decide) (by decide)

end Result

/-! ### Quantized and non-quantized change as difference values ((58)) -/

section HayKennedyLevin

variable [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] {m : S → α → T → D} {b : D}
  {s₀ : S} {φ : α → E → Prop}

-- (58a) [hay-kennedy-levin-1999]
theorem quantizedChange_iff_describes_measurePhrase {n : D} (hn : 0 < n) :
    QuantizedChange (fun _ s _ ↦ s = s₀) (Result τ m b) φ (b + n) ↔
      ∀ x e, φ x e → m s₀ x (τ e).fst = b ∧
        Describes (m s₀) x (measurePhrase n) (τ e).fst (τ e).snd := by
  refine forall₂_congr fun x e ↦ imp_congr_right fun _ ↦ ?_
  simp only [Result, Event.source, Event.goal, exists_eq_left, describes_iff_sub_mem, measurePhrase,
    Comparison.mem_interval, Comparison.rel_eq, lt_add_iff_pos_right, hn, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, by rw [h₁, h₂, add_sub_cancel_left]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, by rw [← h₂, h₁, add_sub_cancel]⟩

-- A positive difference value gives a non-quantized change, as *significantly* does.
theorem nonQuantizedChange_of_describes {A : Set D} (hA : A ⊆ someAmount)
    (h : ∀ x e, φ x e → m s₀ x (τ e).fst = b ∧ Describes (m s₀) x A (τ e).fst (τ e).snd) :
    NonQuantizedChange (fun _ s _ ↦ s = s₀) (Result τ m b) φ := fun x e hx ↦
  let ⟨h₁, h₂⟩ := h x e hx
  ⟨s₀, rfl, _, h₁, h₁ ▸ sub_pos.1 (hA (describes_iff_sub_mem.1 h₂)), rfl⟩

-- (58b) [hay-kennedy-levin-1999]
theorem nonQuantizedChange_iff_describes_someAmount :
    NonQuantizedChange (fun _ s _ ↦ s = s₀) (Result τ m b) φ ↔
      ∀ x e, φ x e → m s₀ x (τ e).fst = b ∧
        Describes (m s₀) x someAmount (τ e).fst (τ e).snd := by
  refine ⟨fun h x e hx ↦ ?_, nonQuantizedChange_of_describes subset_rfl⟩
  obtain ⟨_, rfl, g, h₁, h₂, h₃⟩ := h x e hx
  exact ⟨h₁, describes_iff_sub_mem.2 (sub_pos.2 ((h₁.trans_lt h₂).trans_eq h₃.symm))⟩

end HayKennedyLevin

/-! ### Degree achievements ((60a), (60b)) -/

section KennedyLevin

open KennedyLevin2008

variable [LinearOrder D] {m : S → α → T → D} {b : D} {s₀ : S} {φ : α → E → Prop}

-- [kennedy-levin-2008]
theorem quantizedChange_top_iff_maxStandard [OrderTop D] (hb : b ≠ ⊤) :
    QuantizedChange (fun _ s _ ↦ s = s₀) (Result τ m b) φ ⊤ ↔
      ∀ x e, φ x e → m s₀ x (τ e).fst = b ∧
        (τ e).snd ∈ measureOfChange (m s₀) x (τ e).fst ⁻¹' Set.Ici ⊤ := by
  refine forall₂_congr fun x e ↦ imp_congr_right fun _ ↦ ?_
  simp only [Result, Event.source, Event.goal, exists_eq_left, hb.lt_top, true_and]
  exact and_congr_right fun h ↦ by rw [preimage_measureOfChange_Ici_top (h ▸ hb)]; simp

-- [kennedy-levin-2008]
theorem nonQuantizedChange_iff_minStandard :
    NonQuantizedChange (fun _ s _ ↦ s = s₀) (Result τ m b) φ ↔
      ∀ x e, φ x e → m s₀ x (τ e).fst = b ∧
        (τ e).snd ∈ measureOfChange (m s₀) x (τ e).fst ⁻¹' Set.Ioi ⊥ := by
  refine forall₂_congr fun x e ↦ imp_congr_right fun _ ↦ ?_
  simp only [Result, Event.source, Event.goal, exists_eq_left, preimage_measureOfChange_Ioi_bot,
    Set.mem_preimage, Set.mem_Ioi, exists_and_left, exists_eq_right']
  exact and_congr_right fun h ↦ by rw [h]

end KennedyLevin

/-! ### Double telicity ((53)–(57)) -/

section FigurePath

open Mereology Aspect

variable {H : Type*} [PartialOrder α] [PartialOrder H] [PartialOrder E] {θ : SetRel (α × H) E}
  {X : Set α} {P : Set H}

-- (54), (56a), (57a)
theorem qua_vp_prod (hU : UP θ) (hO : MSO θ) (hX : QUA X) (hP : QUA P) : QUA (VP θ (X ×ˢ P)) :=
  vp_qua hU hO (hX.prod hP)

/-- A predicate is quantized exactly when its description of the theme and its description of
the scale both are, so that all of the theme crosses all of the scale: *the ball rolled to the
bottom* is telic, and *balls rolled to the bottom* and *the ball rolled further* are not
((54)–(57)). -/
theorem qua_vp_prod_iff (hU : UP θ) (hE : MSE θ) (hO : MSO θ) (hdom : X ×ˢ P ⊆ θ.dom)
    (hX : X.Nonempty) (hP : P.Nonempty) : QUA (VP θ (X ×ˢ P)) ↔ QUA X ∧ QUA P :=
  (qua_vp_iff hU hE hO hdom).trans (isAntichain_prod_iff hX hP)

/-- A quantized predicate of theme and scale is telic. -/
theorem isTelic_vp_prod {precedes : E → E → Prop} [IsStrictOrder E precedes]
    (hax : NoPartPrecedes precedes) (hU : UP θ) (hO : MSO θ) (hX : QUA X) (hP : QUA P) :
    IsTelic precedes (VP θ (X ×ˢ P)) :=
  isTelic_of_qua hax (qua_vp_prod hU hO hX hP)

-- With an event for each amount of the theme along each stretch of the scale, two pints to the
-- third mark is quantized, and some amount to the third mark and two pints to some mark are not.
example : let θ : SetRel (ℕ × ℕ) (ℕ × ℕ) := SetRel.id
    QUA (VP θ ({2} ×ˢ {3})) ∧ ¬ QUA (VP θ (Set.Ici 1 ×ˢ {3})) ∧
      ¬ QUA (VP θ ({2} ×ˢ Set.Ici 1)) := by
  intro θ
  have hU : UP θ := up_iff.2 fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm
  have hE : MSE θ := fun _ _ h y hy ↦ ⟨y, h ▸ hy, rfl⟩
  have hO : MSO θ := fun x e h y hy ↦ ⟨y, (show e = x from h) ▸ hy, rfl⟩
  have hd (OBJ : Set (ℕ × ℕ)) : OBJ ⊆ θ.dom := fun x _ ↦ ⟨x, rfl⟩
  have hn : ¬ QUA (Set.Ici 1 : Set ℕ) := fun h ↦
    h (x := 1) (Set.mem_Ici.2 le_rfl) (y := 2) (Set.mem_Ici.2 (by decide)) (by decide) (by decide)
  exact ⟨qua_vp_prod hU hO (Set.subsingleton_singleton.isAntichain _)
      (Set.subsingleton_singleton.isAntichain _),
    fun h ↦ hn ((qua_vp_prod_iff hU hE hO (hd _) ⟨1, Set.mem_Ici.2 le_rfl⟩ ⟨3, rfl⟩).1 h).1,
    fun h ↦ hn ((qua_vp_prod_iff hU hE hO (hd _) ⟨2, rfl⟩ ⟨1, Set.mem_Ici.2 le_rfl⟩).1 h).2⟩

end FigurePath

end Beavers2011
