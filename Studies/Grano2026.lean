module

public import Linglib.Data.Examples.Grano2026
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Semantics.Degree.PositiveStandard.Basic
public import Linglib.Semantics.Modality.ModalItem
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Grano (2026): Variable-force modality in English infinitival relatives

An infinitival relative such as *a book for you to read* has a deontic modal whose force varies
between possibility (*could*) and weak necessity (*should*), and the possibility reading needs a
weakly interpreted weak quantifier: *there is a book for you to read* has both readings, *every
book for you to read* only the second. Grano puts possibility and weak necessity on one deontic
scale with a least degree, impermissibility, and gives the relative a silent gradable modal
relating a degree `d` to a proposition `p` when `μ p = d`. The positive morpheme binds the degree
at the threshold `θ` of *should*, `∃ d, μ p = d ∧ θ ≤ d`, which is weak necessity. Existential
closure strengthened above the least degree, `∃ d, μ p = d ∧ ⊥ < d`, is possibility. By Diesing's
Mapping Hypothesis existential closure applies only inside the verb phrase, where only weakly
interpreted weak quantifiers are interpreted, and Gen or an adverb of quantification binding the
degree in its restriction has the same effect. Overt *should* has dedicated possibility modals
beside it, which block existential closure.

A binder thus sets a standard on the deontic scale, and the judgments follow from the standards
available where the nominal is interpreted. The continuations of *you may adopt at most one cat*
test for possibility: on a scale on which two propositions meeting the threshold of *should* are
jointly permissible, the preamble leaves at most one cat meeting the standard of weak necessity,
and two cats meet a force's standard consistently with it exactly when the force is possibility.

## Implementation notes

The paper derives the oddness of the *should* continuations from agglomeration, `□p ∧ □q`
implying `□(p ∧ q)`. A threshold on a measure does not deliver agglomeration, and a scale whose
measure of a conjunction is the lesser measure, which delivers it at every threshold, delivers it
for possibility too, so that the *could* continuations would be odd as well. The argument needs
only that two propositions meeting the weak necessity threshold be jointly permissible, which a
counting measure has above half of the permissible worlds; at half the model here lacks it.

The silent modal is printed with `μ p = d`, and the paraphrase of the reading in which Gen binds
the subject of the relative under matrix existential closure of the degree reads it as `d ≤ μ p`.
A binder whose standard is an upper set does not tell the two apart. Under Gen they differ: the
first puts every firefighter at one degree, the second is, over finitely many firefighters,
possibility for each.

Gen and the adverbs of quantification are universal binders. The positions of a nominal are a
function of its determiner and its frame, the strong determiners being *the*, *each*, *every* and
the partitive.

## TODO

* The overgeneration the paper leaves open, matrix existential closure binding the subject of the
  relative.
* The adjacency account of degree modification, the comparatives, and predicate infinitives.
* The strength of a determiner is typed here; the English determiners do not record it.

## References

* [grano-2026]
* [diesing-1992]
* [deal-2011]
* [kennedy-2007]
* [lassiter-2017]
-/

@[expose] public section

namespace Grano2026


/-! ### Forces as standards -/

section Standard
variable {D : Type*} [LinearOrder D] [OrderBot D] {θ θ' : D}

/-- The standard a force sets on the deontic scale: possibility asks for a degree above the
least, and weak necessity and necessity for degrees from their thresholds `θ` and `θ'`. -/
def standard (θ θ' : D) : ModalForce → UpperSet D
  | .possibility => .Ioi ⊥
  | .weakNecessity => .Ici θ
  | .necessity => .Ici θ'

-- possibility and weak necessity are scale-mates: a stronger force sets a stronger standard
theorem monotone_standard (hθ : ⊥ < θ) (hθθ' : θ ≤ θ') : Monotone (standard θ θ') := by
  intro f g hfg
  cases f <;> cases g <;> first
    | exact le_rfl
    | exact absurd hfg (by decide)
    | exact Set.Ici_subset_Ioi.2 hθ
    | exact Set.Ici_subset_Ioi.2 (hθ.trans_le hθθ')
    | exact (UpperSet.Ici_strictMono D).monotone hθθ'

/-- `standard` as an order homomorphism from the forces to the standards. -/
def standardHom (hθ : ⊥ < θ) (hθθ' : θ ≤ θ') : ModalForce →o UpperSet D :=
  ⟨standard θ θ', monotone_standard hθ hθθ'⟩

@[simp] theorem coe_standardHom (hθ : ⊥ < θ) (hθθ' : θ ≤ θ') :
    ⇑(standardHom hθ hθθ') = standard θ θ' := rfl

theorem strictMono_standard [DenselyOrdered D] (hθ : ⊥ < θ) (hθθ' : θ < θ') :
    StrictMono (standard θ θ') := by
  obtain ⟨x, hx, hxθ⟩ := exists_between hθ
  refine (monotone_standard hθ hθθ'.le).strictMono_of_injective fun f g h ↦ ?_
  have hx' := SetLike.ext_iff.1 h x
  have hθ'' := SetLike.ext_iff.1 h θ
  cases f <;> cases g <;>
    simp [standard, hx, hxθ.not_ge, (hxθ.trans hθθ').not_ge, hθθ'.not_ge] at hx' hθ'' ⊢

end Standard

/-! ### Binders of the degree argument -/

/-- The binders of the silent modal's degree argument: the positive morpheme, existential
closure, and an unselective binder of a restriction. -/
inductive Binder
  | pos
  | closure
  | unselective
  deriving DecidableEq, Fintype

/-- The force a binder gives: weak necessity for the positive morpheme, possibility for
existential closure and an unselective binder (`pos_iff`, `closure_iff`, `unselective_iff`). -/
def Binder.force : Binder → ModalForce
  | .pos => .weakNecessity
  | .closure | .unselective => .possibility

section Binders
variable {α D : Type*} [LinearOrder D] [OrderBot D] {θ θ' : D}

-- (32), (33)
theorem pos_iff (μ : α → D) (x : α) :
    (∃ d, μ x = d ∧ θ ≤ d) ↔ μ x ∈ standard θ θ' Binder.pos.force := by
  simp [standard, Binder.force]

-- (48)
theorem closure_iff (μ : α → D) (x : α) :
    (∃ d, μ x = d ∧ ⊥ < d) ↔ μ x ∈ standard θ θ' Binder.closure.force := by
  simp [standard, Binder.force]

-- p. 729: existential closure above the least degree only just escapes triviality
theorem closure_covBy : (⊥ : UpperSet D) ⋖ standard θ θ' Binder.closure.force := by
  have h : Set.Ioi (⊥ : D) ⋖ Set.Ici ⊥ :=
    Set.Ici_sdiff_left (a := (⊥ : D)) ▸ Set.sdiff_singleton_covBy Set.self_mem_Ici
  rw [← UpperSet.Ici_bot]
  exact ⟨h.lt, fun _ h₁ h₂ ↦ h.2 h₂ h₁⟩

-- (62) is local existential closure, (63)–(65)
theorem unselective_iff (μ : α → D) (A B : α → Prop) :
    (∀ x d, A x ∧ μ x = d ∧ ⊥ < d → B x) ↔
      ∀ x, A x ∧ μ x ∈ standard θ θ' Binder.unselective.force → B x := by
  simp [standard, Binder.force]

omit [OrderBot D] in
-- the paraphrase of (72): a degree relation read as "at least" under an upper set of degrees
theorem exists_le_and_mem_iff (μ : α → D) (x : α) (U : UpperSet D) :
    (∃ d, d ≤ μ x ∧ d ∈ U) ↔ μ x ∈ U :=
  ⟨fun ⟨_, h, hd⟩ ↦ U.upper h hd, fun h ↦ ⟨_, le_rfl, h⟩⟩

-- (62), (66)
theorem ncard_pairs (μ : α → D) (A : α → Prop) :
    {q : α × D | A q.1 ∧ μ q.1 = q.2 ∧ ⊥ < q.2}.ncard = {x | A x ∧ ⊥ < μ x}.ncard := by
  have : {q : α × D | A q.1 ∧ μ q.1 = q.2 ∧ ⊥ < q.2} =
      (fun x ↦ (x, μ x)) '' {x | A x ∧ ⊥ < μ x} := by
    ext ⟨x, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hA, rfl, hd⟩
      exact ⟨x, ⟨hA, hd⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨hA, hd⟩, rfl, rfl⟩
      exact ⟨hA, rfl, hd⟩
  rw [this, Set.ncard_image_of_injective _ fun x y h ↦ (Prod.mk.inj h).1]

end Binders

/-! ### The determiner-modal generalization -/

/-- Where the nominal holding the relative is interpreted: inside the verb phrase, as a weakly
interpreted weak quantifier; in the restriction of Gen or an adverb of quantification; or under
a strong quantifier or a strongly interpreted weak one, outside both. -/
inductive Position
  | insideVP
  | restriction
  | strong
  deriving DecidableEq, Fintype

/-- The binders available at a position: the positive morpheme always, existential closure only
inside the verb phrase by the Mapping Hypothesis ([diesing-1992]), and an unselective binder in
its restriction. -/
def available : Position → Finset Binder
  | .insideVP => {.pos, .closure}
  | .restriction => {.pos, .unselective}
  | .strong => {.pos}

/-- The deontic forces a modal has at a position: an overt modal its own, its degree argument
never existentially closed (`exists_possibility_scalemate`), and the silent modal those of the
binders available there. -/
def readings : Examples.Modal → Position → Finset ModalForce
  | .could, _ => English.Auxiliaries.could.forcesOf .deontic
  | .should, _ => English.Auxiliaries.should.forcesOf .deontic
  | .silent, p => (available p).image Binder.force

theorem possibility_mem_readings_silent_iff {p : Position} :
    .possibility ∈ readings .silent p ↔ p ≠ .strong := by
  cases p <;> decide

-- p. 739
theorem weakNecessity_mem_readings_silent (p : Position) :
    .weakNecessity ∈ readings .silent p := by
  cases p <;> decide

-- §4.5
theorem exists_possibility_scalemate :
    ∃ m ∈ English.Auxiliaries.modals.map (·.toModalItem),
      ModalItem.Scalemates (fun m ↦ (m.forces.inf id).quantificational)
          English.Auxiliaries.should.toModalItem m ∧
        m.forces.inf id = .possibility := by
  decide

/-- The positions at which a nominal is interpreted. A strong determiner puts it outside the verb
phrase, and so does an individual-level predicate, whose subject Gen or an adverb binds if it is
a bare plural or an indefinite ([diesing-1992]). The pivot of a *there*-construction and a bare
plural subject of a stage-level predicate are inside it, and any other weak subject of a
stage-level predicate has either interpretation (p. 717). -/
def positions : Examples.Determiner → Examples.Frame → Finset Position
  | .the, _ | .each, _ | .every, _ | .severalOfThe, _ => {.strong}
  | _, .there => {.insideVP}
  | .several, .individualLevel | .several, .adverb => {.strong}
  | _, .individualLevel | _, .adverb => {.restriction}
  | .barePlural, .stageLevel => {.insideVP}
  | _, .stageLevel => {.insideVP, .strong}

/-! ### The preamble -/

section Preamble
variable {P C D : Type*} [Min P] [LinearOrder D] [OrderBot D] (μ : P → D) (adopt : C → P)

/-- The preamble *you may adopt at most one cat*: adopting two cats is impermissible. -/
def AtMostOne : Prop := Pairwise fun a b ↦ μ (adopt a ⊓ adopt b) = ⊥

/-- Two propositions meeting the weak necessity threshold are jointly permissible. -/
def JointlyPermissible (θ : D) : Prop := ∀ p q, θ ≤ μ p → θ ≤ μ q → ⊥ < μ (p ⊓ q)

variable {μ adopt} {θ θ' : D} {f : ModalForce}

-- p. 716: agglomeration at a threshold above the least degree
theorem jointlyPermissible_of_agglomeration (hθ : ⊥ < θ)
    (h : ∀ p q, θ ≤ μ p → θ ≤ μ q → θ ≤ μ (p ⊓ q)) : JointlyPermissible μ θ :=
  fun p q hp hq ↦ hθ.trans_le (h p q hp hq)

/-- Under the preamble, on a scale with jointly permissible propositions at the weak necessity
threshold, at most one cat meets the standard of a force other than possibility: the
continuations of (9) assert two. -/
theorem subsingleton_standard (h : JointlyPermissible μ θ) (hθθ' : θ ≤ θ')
    (hf : f ≠ .possibility) (hm : AtMostOne μ adopt) :
    {a | μ (adopt a) ∈ standard θ θ' f}.Subsingleton := by
  have key : ∀ x, μ x ∈ standard θ θ' f → θ ≤ μ x := by
    cases f
    exacts [fun x hx ↦ hθθ'.trans hx, fun x hx ↦ hx, absurd rfl hf]
  exact fun a ha b hb ↦ by_contra fun hab ↦ (h _ _ (key _ ha) (key _ hb)).ne' (hm hab)

-- (8): a measure taking a conjunction to the lesser degree leaves possibility one cat as well
theorem subsingleton_standard_of_inf (hμ : ∀ p q, μ (p ⊓ q) = min (μ p) (μ q))
    (hm : AtMostOne μ adopt) :
    {a | μ (adopt a) ∈ standard θ θ' .possibility}.Subsingleton :=
  fun a ha b hb ↦ by_contra fun hab ↦ (lt_min ha hb).ne' (by rw [← hμ]; exact hm hab)

end Preamble

/-! ### Counting scales -/

section Count
variable {W : Type*} [DecidableEq W] {s : Finset W} {θ : ℕ}

/-- The degree of permission of a proposition on a counting scale, the number of permissible
worlds where it holds. -/
def count (s p : Finset W) : ℕ := (p ∩ s).card

-- above half of the permissible worlds, two propositions share a permissible world
theorem jointlyPermissible_count (h : s.card < 2 * θ) : JointlyPermissible (count s) θ :=
  fun p q hp hq ↦ by
    rw [count, Finset.inter_inter_distrib_right, Nat.bot_eq_zero, Finset.card_pos]
    exact Finset.inter_nonempty_of_card_lt_card_add_card Finset.inter_subset_right
      Finset.inter_subset_right (by unfold count at hp hq; omega)

end Count

/-- The permissible worlds of a model with two cats, worlds `1` and `2` adopting one of them,
`3` both and `0` neither: those where at most one cat is adopted. -/
def permissible : Finset (Fin 4) := {0, 1, 2}

/-- Adopting either cat. -/
def adoptCat : Bool → Finset (Fin 4)
  | false => {1, 3}
  | true => {2, 3}

theorem atMostOne_adoptCat : AtMostOne (count permissible) adoptCat := by
  unfold AtMostOne Pairwise; decide

theorem nontrivial_possibility :
    {a | count permissible (adoptCat a) ∈ standard 2 2 .possibility}.Nontrivial :=
  ⟨false, show 0 < count _ _ by decide, true, show 0 < count _ _ by decide, by decide⟩

-- at half of the permissible worlds, two cats meet weak necessity under the preamble
theorem nontrivial_weakNecessity_one :
    {a | count permissible (adoptCat a) ∈ standard 1 1 .weakNecessity}.Nontrivial :=
  ⟨false, show 1 ≤ count _ _ by decide, true, show 1 ≤ count _ _ by decide, by decide⟩

/-- Two cats meet a force's standard consistently with the preamble, on a counting scale where
propositions meeting the weak necessity threshold are jointly permissible, exactly when the
force is possibility (p. 716) ((8), (10)). -/
theorem consistent_iff (f : ModalForce) :
    (∃ θ : ℕ, JointlyPermissible (count permissible) θ ∧ AtMostOne (count permissible) adoptCat ∧
      {a | count permissible (adoptCat a) ∈ standard θ θ f}.Nontrivial) ↔
        f = .possibility := by
  refine ⟨fun ⟨θ, hj, ha, ht⟩ ↦ by_contra fun hf ↦
    Set.not_subsingleton_iff.2 ht (subsingleton_standard hj le_rfl hf ha), ?_⟩
  rintro rfl
  exact ⟨2, jointlyPermissible_count (by decide), atMostOne_adoptCat, nontrivial_possibility⟩

/-! ### The judgments -/

/-- The force a reading of a row names. -/
def force : Examples.Reading → ModalForce
  | .possibility => .possibility
  | .weakNecessity => .weakNecessity

/-- The modal of a row and the positions of its nominal. -/
def nominal? (e : Datum) : Option (Examples.Modal × Finset Position) := do
  let m ← Examples.modal e
  let d ← Examples.determiner e
  let fr ← Examples.frame e
  pure (m, positions d fr)

/-- A continuation of the preamble is accepted when its modal has the possibility reading on every
parse, rejected when on none, and divides speakers otherwise (`consistent_iff`). -/
def band (m : Examples.Modal) (ps : Finset Position) : Judgment.Band :=
  if ∀ p ∈ ps, .possibility ∈ readings m p then .accepted
  else if ∀ p ∈ ps, .possibility ∉ readings m p then .rejected else .divided

/-- The continuations of (8)–(10) are judged as the readings of their modals predict. -/
theorem cat_rows :
    Datum.Checks (fun e ↦ if e.readings.isEmpty then nominal? e else none)
      (fun x ↦ band x.1 x.2) Examples.all 15 := by
  decide

/-- A reading of (1), (2), (61), (66) or (67) is available exactly when a binder available at
the nominal's position gives it. -/
theorem reading_rows :
    ∀ e ∈ Examples.all, ∀ x ∈ nominal? e, ∀ r, ∀ j ∈ Examples.reading e r,
      (j = .acceptable ↔ ∃ p ∈ x.2, force r ∈ readings x.1 p) := by
  decide

/-! ### Scale structure -/

section ScaleStructure
variable {D : Type*} [LinearOrder D]

/-- The silent modal's scale has a least degree, impermissibility (p. 728), so Interpretive
Economy admits no contextual standard on it: the relative standard of the positive morpheme is
a counterexample, as *likely* is ([kennedy-2007], [lassiter-2017]) (§7). -/
theorem not_admits_contextual [OrderBot D] : ¬ (Boundedness.ofOrder D).Admits .contextual :=
  Boundedness.not_admits_contextual_of_ne_open fun h ↦ by
    simpa [h, Boundedness.HasMin] using Boundedness.hasMin_ofOrder_of_orderBot (D := D)

-- (77), (78): the positive form of *bent* and existential closure give one standard
theorem mem_standards_minEndpoint_iff [OrderBot D] {θ θ' : D} {U : UpperSet D} :
    U ∈ PositiveStandard.minEndpoint.standards D ↔ U = standard θ θ' .possibility := by
  rw [PositiveStandard.standards_minEndpoint]; rfl

-- weak necessity's standard is a threshold, which the scale does not fix
theorem standard_weakNecessity_mem [OrderBot D] {θ θ' : D} :
    standard θ θ' .weakNecessity ∈ PositiveStandard.contextual.standards D :=
  ⟨θ, .inr rfl⟩

-- (76): existential closure has no standard on the scale of *tall*
theorem not_mem_standards_minEndpoint [NoMinOrder D] (U : UpperSet D) :
    U ∉ PositiveStandard.minEndpoint.standards D :=
  fun ⟨m, hm, _⟩ ↦ not_isBot m hm

end ScaleStructure

/-! ### Gen under existential closure of the degree -/

section DegreeBinder
variable {β D : Type*} [LinearOrder D] [OrderBot D] {F : β → Prop} {ν : β → D}

-- (72) as printed
theorem apply_eq_of_exists_forall_eq (h : ∃ d, ⊥ < d ∧ ∀ y, F y → ν y = d)
    {y y' : β} (hy : F y) (hy' : F y') : ν y = ν y' := by
  obtain ⟨d, -, hd⟩ := h
  rw [hd y hy, hd y' hy']

-- (72) as paraphrased
theorem exists_forall_le_iff (hF : {y | F y}.Finite) (hne : ∃ y, F y) :
    (∃ d, ⊥ < d ∧ ∀ y, F y → d ≤ ν y) ↔ ∀ y, F y → ⊥ < ν y := by
  refine ⟨fun ⟨d, hd, h⟩ y hy ↦ hd.trans_le (h y hy), fun h ↦ ?_⟩
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image {y | F y} ν hF hne
  exact ⟨ν y₀, h y₀ hy₀, fun y hy ↦ hmin y hy⟩

end DegreeBinder

end Grano2026
