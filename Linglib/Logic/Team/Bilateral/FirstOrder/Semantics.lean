module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Linglib.Logic.Team.Bilateral.Basic
public import Linglib.Logic.Team.Bilateral.FirstOrder.Syntax

/-!
# Support in quantified bilateral state-based modal logic (QBSML)

QBSML is the first-order extension of BSML. A formula is supported or anti-supported at a
*state*, a finite set of *indices* `⟨w, g⟩` pairing a world with a partial assignment. An index
has modal successors `R(wᵢ)[gᵢ]` and `x`-variants `i[x/d]`. The modalities are BSML's over the
successors, and the quantifiers are the box and the lax diamond of modal inclusion logic over the
variants. Disjunction splits states, and the non-emptiness atom `NE` is the only source of
non-classical behaviour.

## Main definitions

* `Team.biUnionHom`, `Team.necImage`, `Team.possLax`: the union of the successor sets of a team
  and the image modalities, the box and the lax diamond of modal dependence and inclusion logic.
* `Index`, `Index.update`: indices `⟨w, g⟩` and their updates `i[x/d]`.
* `Index.successors`, `Index.variants`: the modal successors and the `x`-variants of an index.
* `State.worldProj`, `State.modalLift`: the world projection `s↓` and the pairing `X[g]`.
* `State.extendUniversal`, `State.extendFunctional`: the extensions `s[x]` and `s[x/h]`.
* `Model`: constant-domain models with constants and monadic predicates.
* `Formula.den`, `support`, `antiSupport`: the pair of supporting and anti-supporting states.

## Main statements

* `support_poss_iff`, `support_exi_iff`: the paper's clauses for `◇` and `∃`.

## Implementation notes

* The paper takes `□` primitive and derives `◇`; we invert this, so the `poss` clause of
  `Formula.den` is the paper's derived `◇`-clause. Predicates are monadic, as in all of the
  paper's examples.
* The paper's existential clause is the lax diamond over the variants (`support_exi_iff`), the
  lax quantifier of the paper's fn. 10; the universal clause `s[x] ⊨ φ` is the box over them.
* The paper's requirement that the indices of a state share an assignment domain is not
  enforced; the state operations preserve it.
* States are `Finset`s of indices, so assignments must carry decidable equality: an assignment
  is `Var → Option Domain`, the decidable counterpart of the `Var → Part Domain` partial
  assignments used elsewhere in the library, with `fun _ ↦ none` the empty assignment.

## References

* [aloni-vanormondt-2023] Aloni and van Ormondt, Modified Numerals and Split Disjunction: The
  First-Order Case
* [aloni-2022] Aloni, Logic and Conversation: The Case of Free Choice
* [anttila-haggblom-yang-2025] Anttila, Häggblom and Yang, Axiomatizing modal inclusion logic
  and its variants
* [yan-2023] Yan, Monotonicity in Intensional Contexts: Weakening and Pragmatic Effects under
  Modals and Attitudes
-/

@[expose] public section

open scoped SetFamily

namespace Team

variable {α : Type*} [DecidableEq α] {P : TeamProperty α} {R : α → Finset α} {t : Finset α}

/-! ### The image modalities

The flat modalities ask something of the successor set of each point of a team. The image
modalities ask something of the successors of the team as a whole, and interpret the quantifiers
over the variants of an index. -/

/-- The union of the successor sets of a team's points, `t ↦ t.biUnion R`, as a `SupBotHom`. -/
def biUnionHom {β : Type*} [DecidableEq β] (R : α → Finset β) :
    SupBotHom (Finset α) (Finset β) where
  toFun t := t.biUnion R
  map_sup' _ _ := Finset.union_biUnion
  map_bot' := Finset.biUnion_empty

@[simp] theorem biUnionHom_apply {β : Type*} [DecidableEq β] (R : α → Finset β) (t : Finset α) :
    biUnionHom R t = t.biUnion R := rfl

/-- The necessity modality of modal dependence logic holds of a team when the union of the
successor sets of its points is in `P` ([vaananen-2008] clause (T9), p. 245). -/
def necImage (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  biUnionHom R ⁻¹' P

/-- The lax possibility modality of modal inclusion logic holds of a team when some set of
successors of its points is in `P` and contains a successor of each point
([anttila-haggblom-yang-2025] Definition 2.2). -/
def possLax (R : α → Finset α) (P : TeamProperty α) : TeamProperty α :=
  {t | ∃ S ⊆ t.biUnion R, (∀ x ∈ t, ∃ y ∈ S, y ∈ R x) ∧ S ∈ P}

@[simp] theorem mem_necImage : t ∈ necImage R P ↔ t.biUnion R ∈ P := Iff.rfl

@[simp] theorem mem_possLax :
    t ∈ possLax R P ↔ ∃ S ⊆ t.biUnion R, (∀ x ∈ t, ∃ y ∈ S, y ∈ R x) ∧ S ∈ P := Iff.rfl

end Team

namespace Bilateral.FirstOrder

open Team (TeamProperty)
open scoped Bilattice

variable {W Var Domain : Type*}

/-! ### Indices -/

/-- An index `⟨w, g⟩` pairs a world with a partial assignment ([aloni-vanormondt-2023]
Definition 4.2). -/
abbrev Index (W Var Domain : Type*) := W × (Var → Option Domain)

/-- The world component of an index. -/
abbrev Index.world (i : Index W Var Domain) : W := i.1

/-- The assignment component of an index. -/
abbrev Index.assign (i : Index W Var Domain) : Var → Option Domain := i.2

section Update

variable [DecidableEq Var]

/-- The update `i[x/d] = ⟨wᵢ, gᵢ[x/d]⟩` of an index ([aloni-vanormondt-2023] Definitions 4.3
and 4.4). -/
def Index.update (i : Index W Var Domain) (x : Var) (d : Domain) : Index W Var Domain :=
  (i.world, Function.update i.assign x (some d))

@[simp] theorem Index.world_update (i : Index W Var Domain) (x : Var) (d : Domain) :
    (i.update x d).world = i.world := rfl

@[simp] theorem Index.assign_update (i : Index W Var Domain) (x : Var) (d : Domain) :
    (i.update x d).assign = Function.update i.assign x (some d) := rfl

end Update

/-! ### World projection and modal pairing -/

section WorldProj

variable [DecidableEq W] {s : Finset (Index W Var Domain)}

/-- The world projection `s↓ = {w | ⟨w, g⟩ ∈ s}` of a state ([aloni-vanormondt-2023]
Definition 4.10). -/
def State.worldProj (s : Finset (Index W Var Domain)) : Finset W :=
  s.image Index.world

@[simp] theorem State.mem_worldProj {w : W} : w ∈ State.worldProj s ↔ ∃ i ∈ s, i.world = w :=
  Finset.mem_image

theorem State.worldProj_mono {t : Finset (Index W Var Domain)} (h : s ⊆ t) :
    State.worldProj s ⊆ State.worldProj t :=
  Finset.image_subset_image h

theorem State.worldProj_nonempty (h : s.Nonempty) : (State.worldProj s).Nonempty :=
  h.image _

end WorldProj

section ModalLift

variable [DecidableEq W] [Fintype Var] [DecidableEq Domain]

/-- The pairing `X[g] = {⟨w, g⟩ | w ∈ X}` of a set of worlds with one assignment
([aloni-vanormondt-2023] Definition 4.9). -/
def State.modalLift (X : Finset W) (g : Var → Option Domain) :
    Finset (Index W Var Domain) :=
  X.image fun v ↦ (v, g)

variable {s : Finset (Index W Var Domain)} {X : Finset W} {g : Var → Option Domain}

@[simp] theorem State.mem_modalLift {i : Index W Var Domain} :
    i ∈ State.modalLift X g ↔ i.world ∈ X ∧ i.assign = g where
  mp h := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hv, rfl⟩
  mpr := by
    rintro ⟨h, rfl⟩
    exact Finset.mem_image.mpr ⟨i.world, h, rfl⟩

@[simp] theorem State.modalLift_singleton (w : W) (g : Var → Option Domain) :
    State.modalLift {w} g = {(w, g)} :=
  Finset.image_singleton ..

theorem State.modalLift_mono {Y : Finset W} (h : X ⊆ Y) :
    State.modalLift X g ⊆ State.modalLift Y g :=
  Finset.image_subset_image h

theorem State.worldProj_subset_of_subset_modalLift (h : s ⊆ State.modalLift X g) :
    State.worldProj s ⊆ X := fun _ hw ↦ by
  obtain ⟨i, hi, rfl⟩ := State.mem_worldProj.mp hw
  exact (State.mem_modalLift.mp (h hi)).1

theorem State.modalLift_worldProj_of_subset (h : s ⊆ State.modalLift X g) :
    State.modalLift (State.worldProj s) g = s := by
  ext i
  simp only [State.mem_modalLift, State.mem_worldProj]
  constructor
  · rintro ⟨⟨j, hjs, hjw⟩, hig⟩
    obtain rfl : i = j := Prod.ext hjw.symm (hig.trans (State.mem_modalLift.mp (h hjs)).2.symm)
    exact hjs
  · exact fun his ↦ ⟨⟨i, his, rfl⟩, (State.mem_modalLift.mp (h his)).2⟩

/-- The modal successors `R(wᵢ)[gᵢ]` of an index: the worlds its world accesses, paired with its
assignment ([aloni-vanormondt-2023] Definition 4.9). -/
def Index.successors (R : W → Finset W) (i : Index W Var Domain) : Finset (Index W Var Domain) :=
  State.modalLift (R i.world) i.assign

@[simp] theorem Index.mem_successors {R : W → Finset W} {i j : Index W Var Domain} :
    j ∈ i.successors R ↔ j.world ∈ R i.world ∧ j.assign = i.assign :=
  State.mem_modalLift

end ModalLift

/-! ### Variants and state extensions -/

section Variants

variable [DecidableEq W] [DecidableEq Var] [Fintype Var] [DecidableEq Domain]

/-- The `x`-variants `{i[x/d] | d ∈ D}` of an index. -/
def Index.variants [Fintype Domain] (x : Var) (i : Index W Var Domain) :
    Finset (Index W Var Domain) :=
  Finset.univ.image (i.update x)

@[simp] theorem Index.mem_variants [Fintype Domain] {x : Var} {i j : Index W Var Domain} :
    j ∈ i.variants x ↔ ∃ d, i.update x d = j := by
  simp [Index.variants]

/-- The functional extension `s[x/h] = {i[x/d] | i ∈ s, d ∈ h(i)}` ([aloni-vanormondt-2023]
Definition 4.7). -/
def State.extendFunctional (s : Finset (Index W Var Domain)) (x : Var)
    (h : Index W Var Domain → Finset Domain) : Finset (Index W Var Domain) :=
  s.biUnion fun i ↦ (h i).image (i.update x)

/-- The universal extension `s[x] = {i[x/d] | i ∈ s, d ∈ D}` ([aloni-vanormondt-2023]
Definition 4.6), the union of the `x`-variants of the indices of `s`. -/
def State.extendUniversal [Fintype Domain] (s : Finset (Index W Var Domain)) (x : Var) :
    Finset (Index W Var Domain) :=
  s.biUnion (Index.variants x)

variable {s : Finset (Index W Var Domain)} {x : Var} {j : Index W Var Domain}

@[simp] theorem State.mem_extendFunctional {h : Index W Var Domain → Finset Domain} :
    j ∈ State.extendFunctional s x h ↔ ∃ i ∈ s, ∃ d ∈ h i, i.update x d = j := by
  simp [State.extendFunctional]

@[simp] theorem State.mem_extendUniversal [Fintype Domain] :
    j ∈ State.extendUniversal s x ↔ ∃ i ∈ s, ∃ d, i.update x d = j := by
  simp [State.extendUniversal]

/-- A state is in the lax diamond of a property over the `x`-variants iff one of its functional
`x`-extensions is in it. -/
theorem State.mem_possLax_variants_iff [Fintype Domain]
    {P : TeamProperty (Index W Var Domain)} :
    s ∈ Team.possLax (Index.variants x) P ↔
      ∃ h : Index W Var Domain → Finset Domain,
        (∀ i ∈ s, (h i).Nonempty) ∧ State.extendFunctional s x h ∈ P where
  mp := fun ⟨S, hS, hcov, hSP⟩ ↦ by
    refine ⟨fun i ↦ Finset.univ.filter fun d ↦ i.update x d ∈ S, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨_, hjS, hj⟩ := hcov i hi
      obtain ⟨d, rfl⟩ := Index.mem_variants.mp hj
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hjS⟩⟩
    · convert hSP using 1
      ext j
      simp only [State.mem_extendFunctional, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, _, _, hd, hj⟩ ↦ hj ▸ hd, fun hj ↦ ?_⟩
      obtain ⟨i, hi, hji⟩ := Finset.mem_biUnion.mp (hS hj)
      obtain ⟨d, rfl⟩ := Index.mem_variants.mp hji
      exact ⟨i, hi, d, hj, rfl⟩
  mpr := fun ⟨h, hne, hP⟩ ↦ by
    refine ⟨State.extendFunctional s x h, fun j hj ↦ ?_, fun i hi ↦ ?_, hP⟩
    · obtain ⟨i, hi, d, -, rfl⟩ := State.mem_extendFunctional.mp hj
      exact Finset.mem_biUnion.mpr ⟨i, hi, Index.mem_variants.mpr ⟨d, rfl⟩⟩
    · obtain ⟨d, hd⟩ := hne i hi
      exact ⟨i.update x d, State.mem_extendFunctional.mpr ⟨i, hi, d, hd, rfl⟩,
        Index.mem_variants.mpr ⟨d, rfl⟩⟩

end Variants

variable {Const Pred : Type*}

/-! ### Models -/

/-- A QBSML model `⟨W, D, R, I⟩` ([aloni-vanormondt-2023] Definition 4.2): an accessibility
relation on the worlds and, at each world, the individual each constant denotes and the set of
individuals each predicate holds of, over one domain shared by all worlds. -/
structure Model (W : Type*) (Domain : Type*) (Const : Type*) (Pred : Type*) where
  /-- The worlds accessible from each world. -/
  access : W → Finset W
  /-- The individual a constant denotes at a world. -/
  const : W → Const → Domain
  /-- The predicate a predicate symbol denotes at a world. -/
  pred : W → Pred → Domain → Prop

/-! ### Bilateral evaluation -/

section Evaluation

variable [DecidableEq W] [DecidableEq Var] [Fintype Var] [DecidableEq Domain] [Fintype Domain]

/-- The meaning of a formula in a model is the pair of the states that support it and the states
that anti-support it ([aloni-vanormondt-2023] Definition 4.9). A predicate applied to a variable
holds of the indices that assign the variable a value in its extension, and fails at those that
assign one outside it; an index leaving the variable unassigned does neither. -/
def Formula.den (M : Model W Domain Const Pred) :
    Formula Var Const Pred → TeamProperty (Index W Var Domain) ⊙ TeamProperty (Index W Var Domain)
  | .pred P x => .mk
      (Team.flat fun i ↦ ∃ d : Domain, i.assign x = some d ∧ M.pred i.world P d)
      (Team.flat fun i ↦
        ∃ d : Domain, i.assign x = some d ∧ ¬ M.pred i.world P d)
  | .predc P c => Team.flatPair fun i ↦
      M.pred i.world P (M.const i.world c)
  | .ne => .mk {∅}ᶜ {∅}
  | .neg ψ => (ψ.den M)ᶜ
  | .conj φ ψ => Team.conj (φ.den M) (ψ.den M)
  | .disj φ ψ => Team.disj (φ.den M) (ψ.den M)
  | .poss ψ =>
    (ψ.den M).map (Team.poss (Index.successors M.access)) (Team.nec (Index.successors M.access))
  | .exi x ψ => (ψ.den M).map (Team.possLax (Index.variants x)) (Team.necImage (Index.variants x))
  | .univ x ψ =>
    (ψ.den M).map (Team.necImage (Index.variants x)) (Team.possLax (Index.variants x))

/-- A state supports `φ` when it is in the support coordinate of the meaning of `φ`. -/
def support (M : Model W Domain Const Pred) (φ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) : Prop :=
  s ∈ (φ.den M).pro

/-- A state anti-supports `φ` when it is in the anti-support coordinate of the meaning of
`φ`. -/
def antiSupport (M : Model W Domain Const Pred) (φ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) : Prop :=
  s ∈ (φ.den M).con

@[simp] lemma support_neg (M : Model W Domain Const Pred) (φ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) : support M (.neg φ) s ↔ antiSupport M φ s := Iff.rfl

@[simp] lemma antiSupport_neg (M : Model W Domain Const Pred) (φ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) : antiSupport M (.neg φ) s ↔ support M φ s := Iff.rfl

@[simp] lemma support_conj (M : Model W Domain Const Pred) (φ ψ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) :
    support M (.conj φ ψ) s ↔ support M φ s ∧ support M ψ s := Iff.rfl

@[simp] lemma antiSupport_disj (M : Model W Domain Const Pred) (φ ψ : Formula Var Const Pred)
    (s : Finset (Index W Var Domain)) :
    antiSupport M (.disj φ ψ) s ↔ antiSupport M φ s ∧ antiSupport M ψ s := Iff.rfl

variable {M : Model W Domain Const Pred} {φ : Formula Var Const Pred} {x : Var}
  {s : Finset (Index W Var Domain)}

theorem support_poss_iff : support M (.poss φ) s ↔
    ∀ i ∈ s, ∃ X ⊆ M.access i.world, X.Nonempty ∧ support M φ (State.modalLift X i.assign) :=
  Team.mem_poss.trans <| forall₂_congr fun i _ ↦
    ⟨fun ⟨t, ht, hne, h⟩ ↦ ⟨State.worldProj t, State.worldProj_subset_of_subset_modalLift ht,
        State.worldProj_nonempty hne, (State.modalLift_worldProj_of_subset ht).symm ▸ h⟩,
      fun ⟨X, hX, hne, h⟩ ↦ ⟨State.modalLift X i.assign, State.modalLift_mono hX, hne.image _, h⟩⟩

theorem antiSupport_poss_iff : antiSupport M (.poss φ) s ↔
    ∀ i ∈ s, antiSupport M φ (State.modalLift (M.access i.world) i.assign) := Iff.rfl

theorem support_univ_iff : support M (.univ x φ) s ↔ support M φ (State.extendUniversal s x) :=
  Iff.rfl

theorem antiSupport_exi_iff :
    antiSupport M (.exi x φ) s ↔ antiSupport M φ (State.extendUniversal s x) := Iff.rfl

theorem support_exi_iff : support M (.exi x φ) s ↔ ∃ h : Index W Var Domain → Finset Domain,
    (∀ i ∈ s, (h i).Nonempty) ∧ support M φ (State.extendFunctional s x h) :=
  State.mem_possLax_variants_iff

theorem antiSupport_univ_iff : antiSupport M (.univ x φ) s ↔
    ∃ h : Index W Var Domain → Finset Domain,
      (∀ i ∈ s, (h i).Nonempty) ∧ antiSupport M φ (State.extendFunctional s x h) :=
  State.mem_possLax_variants_iff

end Evaluation

end Bilateral.FirstOrder
