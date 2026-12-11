module

public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Linglib.Logic.Consequence.Basic
public import Linglib.Semantics.Dynamic.Consequence

/-!
# Domain semantics

Domain semantics evaluates a sentence at an index, an information state paired with a world; the
state is the set of worlds over which epistemic modals quantify. *Might $\varphi$* is true when
$\varphi$ holds at some world of the state and *must $\varphi$* when it holds at every one,
whatever the world of evaluation. A state accepts a sentence when the sentence is true, relative
to the state, at each of its worlds.

The language has three consequence relations, one for each notion of satisfaction. Standard
consequence preserves truth at every index, diagonal consequence truth at the indices whose world
lies in their state, and informational consequence acceptance. Each includes the one before.
Informational consequence alone makes $\neg\varphi \wedge \Diamond\varphi$ a contradiction, while
$\Diamond\varphi$ still does not entail $\varphi$.

## Main definitions

* `DomainSemantics.Sentence`: a function of an information state and a world.
* `DomainSemantics.Sentence.might`, `DomainSemantics.Sentence.must`: the epistemic modals.
* `DomainSemantics.Sentence.AcceptedIn`: acceptance of a sentence by an information state.
* `DomainSemantics.Sentence.update`: the update of a state with a sentence.
* `DomainSemantics.StandardConsequence`, `DomainSemantics.DiagonalConsequence`,
  `DomainSemantics.InformationalConsequence`: the three consequence relations.

## Main results

* `DomainSemantics.Sentence.acceptedIn_must_iff`: *must $\varphi$* is accepted exactly where
  $\varphi$ is.
* `DomainSemantics.Sentence.acceptedIn_might_iff`: *might $\varphi$* is accepted by the states with
  a world verifying $\varphi$ and by the empty state.
* `DomainSemantics.StandardConsequence.diagonalConsequence`,
  `DomainSemantics.DiagonalConsequence.informationalConsequence`: the three relations form a
  chain.
* `DomainSemantics.informationalConsequence_iff_standardConsequence_must`: informational
  consequence is standard consequence between the *must* of the premises and of the conclusion.
* `DomainSemantics.Sentence.isFixedPt_update_iff`,
  `DomainSemantics.informationalConsequence_iff_preservesAcceptance`: the accepting states are
  the fixed points of the update that keeps the worlds verifying the sentence, so informational
  consequence is the third validity of update semantics; the updates of *might* and *must* are
  the tests of that semantics.
* `DomainSemantics.diagonalConsequence_might`,
  `DomainSemantics.standardConsequence_ofProp_might_iff`: $\varphi$ diagonally entails *might
  $\varphi$*, and a proposition entails its own possibility standardly only when it is empty.
* `DomainSemantics.informationalConsequence_compl_might_compl`: informationally, $\neg\varphi$
  entails $\neg\Diamond\varphi$.
* `DomainSemantics.informationalConsequence_compl_inf_might`,
  `DomainSemantics.diagonalConsequence_compl_inf_might_iff`: $\neg\varphi \wedge \Diamond\varphi$
  is an informational contradiction, and a diagonal one only for a proposition that is empty or
  holds everywhere.
* `DomainSemantics.informationalConsequence_might_iff`: *might $p$* informationally entails $p$
  only for such a proposition.

## Implementation notes

* The context of an index is fixed, so a sentence is a function of the information state and the
  world. Each consequence relation is `Consequence.Entails` for its own models.
* The source defines a diagonal point as a context paired with the index it determines, and
  requires of such a point that its world lie in its state. Here every index meeting that
  requirement counts as diagonal, so diagonal consequence is consequence over those indices. The
  inclusion of diagonal in informational consequence depends on this.

## References

* [yalcin-2007]
* [veltman-1996]
-/

@[expose] public section

namespace DomainSemantics

open Consequence

variable {W : Type*}

/-- A sentence, its context fixed, is true or false at an information state and a world. -/
abbrev Sentence (W : Type*) := Set W → W → Prop

namespace Sentence

variable (φ : Sentence W) {p s : Set W}

/-- A nonepistemic sentence places a condition on the world alone. -/
def ofProp (p : Set W) : Sentence W := fun _ w ↦ w ∈ p

/-- *might φ* is true when `φ` holds at some world of the state. -/
def might : Sentence W := fun s _ ↦ ∃ w' ∈ s, φ s w'

/-- *must φ* is true when `φ` holds at every world of the state. -/
def must : Sentence W := fun s _ ↦ ∀ w' ∈ s, φ s w'

/-- A state accepts a sentence when the sentence is true, relative to the state, at each of its
worlds. -/
def AcceptedIn (s : Set W) : Prop := ∀ w ∈ s, φ s w

/-- `ofProp` as a homomorphism of bounded lattices. -/
def ofPropHom : BoundedLatticeHom (Set W) (Sentence W) where
  toFun := ofProp
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] theorem coe_ofPropHom : ⇑(ofPropHom (W := W)) = ofProp := rfl

@[simp] theorem ofProp_empty : ofProp (∅ : Set W) = ⊥ := rfl

@[simp] theorem ofProp_univ : ofProp (Set.univ : Set W) = ⊤ := rfl

theorem might_might : φ.might.might = φ.might := by
  ext s w
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨w', hw', h⟩ ↦ ⟨w', hw', w', hw', h⟩⟩

theorem must_eq_compl_might_compl : φ.must = φᶜ.mightᶜ := by
  ext s w; simp [must, might]

@[simp] theorem acceptedIn_empty : φ.AcceptedIn ∅ := fun _ h ↦ h.elim

theorem acceptedIn_ofProp_iff : (ofProp p).AcceptedIn s ↔ s ⊆ p := .rfl

theorem acceptedIn_must_iff : φ.must.AcceptedIn s ↔ φ.AcceptedIn s :=
  ⟨fun h w hw ↦ h w hw w hw, fun h _ _ ↦ h⟩

theorem acceptedIn_might_iff : φ.might.AcceptedIn s ↔ s = ∅ ∨ ∃ w ∈ s, φ s w := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  · exact ⟨fun h ↦ .inr (h w hw), fun h _ _ ↦ h.resolve_left (Set.nonempty_iff_ne_empty.1 ⟨w, hw⟩)⟩

/-! ### The update of a sentence -/

/-- The update of a state with a sentence keeps the worlds at which the sentence is true relative
to the state. -/
def update : DynamicSemantics.CCP W := fun s ↦ {w ∈ s | φ s w}

@[simp] theorem mem_update {w : W} : w ∈ φ.update s ↔ w ∈ s ∧ φ s w := .rfl

/-- A state accepts a sentence exactly when updating with the sentence leaves it unchanged. -/
theorem isFixedPt_update_iff : Function.IsFixedPt φ.update s ↔ φ.AcceptedIn s :=
  Set.sep_eq_self_iff_mem_true

theorem update_ofProp (p : Set W) : (ofProp p).update = DynamicSemantics.CCP.up p := rfl

theorem update_might : φ.might.update = DynamicSemantics.CCP.might φ.update := rfl

theorem update_must : φ.must.update = DynamicSemantics.CCP.must φ.update := by
  ext s w
  simp [update, must, DynamicSemantics.CCP.must, Set.sep_eq_self_iff_mem_true]

end Sentence

/-- An index pairs an information state with a world of evaluation. -/
structure Index (W : Type*) where
  /-- The information state, over which epistemic modals quantify. -/
  state : Set W
  /-- The world of evaluation. -/
  world : W

namespace Index

/-- An index satisfies a sentence when the sentence is true at its world relative to its
state. -/
def Satisfies (i : Index W) (φ : Sentence W) : Prop := φ i.state i.world

/-- An index is diagonal when its world lies in its information state. -/
def IsDiagonal (i : Index W) : Prop := i.world ∈ i.state

end Index

/-- Standard consequence preserves truth at every index. -/
def StandardConsequence (Γ : Set (Sentence W)) (φ : Sentence W) : Prop :=
  Γ ⊨[Index.Satisfies] φ

/-- Diagonal consequence preserves truth at the diagonal indices. -/
def DiagonalConsequence (Γ : Set (Sentence W)) (φ : Sentence W) : Prop :=
  Γ ⊨[fun i : {i : Index W // i.IsDiagonal} ↦ i.val.Satisfies] φ

/-- Informational consequence preserves acceptance in an information state. -/
def InformationalConsequence (Γ : Set (Sentence W)) (φ : Sentence W) : Prop :=
  Γ ⊨[fun s (ψ : Sentence W) ↦ ψ.AcceptedIn s] φ

variable {Γ : Set (Sentence W)} {φ ψ : Sentence W}

theorem standardConsequence_iff :
    StandardConsequence Γ φ ↔ ∀ s w, (∀ γ ∈ Γ, γ s w) → φ s w :=
  ⟨fun h s w ↦ h ⟨s, w⟩, fun h i ↦ h i.state i.world⟩

theorem diagonalConsequence_iff :
    DiagonalConsequence Γ φ ↔ ∀ s, ∀ w ∈ s, (∀ γ ∈ Γ, γ s w) → φ s w :=
  ⟨fun h s w hw ↦ h ⟨⟨s, w⟩, hw⟩, fun h i ↦ h i.val.state i.val.world i.property⟩

theorem informationalConsequence_iff :
    InformationalConsequence Γ φ ↔ ∀ s, (∀ γ ∈ Γ, γ.AcceptedIn s) → φ.AcceptedIn s :=
  .rfl

/-- The diagonal indices are among the indices, so standard consequence is diagonal. -/
theorem StandardConsequence.diagonalConsequence (h : StandardConsequence Γ φ) :
    DiagonalConsequence Γ φ :=
  h.restrict Index.IsDiagonal

theorem informationalConsequence_singleton_iff :
    InformationalConsequence {φ} ψ ↔ ∀ s, φ.AcceptedIn s → ψ.AcceptedIn s := by
  simp [InformationalConsequence, Entails]

/-- A state accepts a sentence when the sentence is true at each diagonal index over the state,
so diagonal consequence is informational. -/
theorem DiagonalConsequence.informationalConsequence (h : DiagonalConsequence Γ φ) :
    InformationalConsequence Γ φ :=
  fun s hs w hw ↦ h ⟨⟨s, w⟩, hw⟩ fun γ hγ ↦ hs γ hγ w hw

/-- Informational consequence is standard consequence between the *must* of the premises and the
*must* of the conclusion. -/
theorem informationalConsequence_iff_standardConsequence_must :
    InformationalConsequence Γ φ ↔ StandardConsequence (Sentence.must '' Γ) φ.must := by
  refine ⟨fun h i hi ↦ h i.state fun γ hγ ↦ hi γ.must ⟨γ, hγ, rfl⟩, fun h s hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨w, -⟩
  · exact φ.acceptedIn_empty
  · exact h ⟨s, w⟩ (by rintro _ ⟨γ, hγ, rfl⟩; exact hs γ hγ)

/-- Informational consequence is preservation of acceptance by the updates of the sentences. -/
theorem informationalConsequence_iff_preservesAcceptance {ψs : List (Sentence W)} :
    InformationalConsequence {ψ | ψ ∈ ψs} φ ↔
      DynamicSemantics.PreservesAcceptance (ψs.map Sentence.update) φ.update := by
  simp [InformationalConsequence, Entails, DynamicSemantics.PreservesAcceptance,
    Sentence.isFixedPt_update_iff]

/-! ### The three relations differ -/

variable {p : Set W}

open Sentence

private theorem exists_mem_notMem (h : ¬ (p = ∅ ∨ p = Set.univ)) : ∃ w ∈ p, ∃ v, v ∉ p :=
  have h := not_or.1 h
  let ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 h.1
  ⟨w, hw, (Set.ne_univ_iff_exists_notMem p).1 h.2⟩

/-- What is true at a diagonal index is possible there. -/
theorem diagonalConsequence_might (φ : Sentence W) : DiagonalConsequence {φ} φ.might :=
  fun i h ↦ ⟨i.val.world, i.property, h φ rfl⟩

theorem standardConsequence_ofProp_might_iff :
    StandardConsequence {ofProp p} (ofProp p).might ↔ p = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ ?_, ?_⟩
  · obtain ⟨_, hv, -⟩ := h ⟨∅, w⟩ (by rintro _ rfl; exact hw)
    exact hv
  · rintro rfl i hi
    exact (hi _ rfl).elim

/-- Łukasiewicz's principle: a state that accepts *not φ* accepts *not might φ*. -/
theorem informationalConsequence_compl_might_compl (φ : Sentence W) :
    InformationalConsequence {φᶜ} φ.mightᶜ :=
  informationalConsequence_singleton_iff.2 fun _ h _ _ ⟨w', hw', hφ⟩ ↦ h w' hw' hφ

/-- Epistemic contradiction: only the empty state accepts *not φ and might φ*. -/
theorem informationalConsequence_compl_inf_might (φ : Sentence W) :
    InformationalConsequence {φᶜ ⊓ φ.might} ⊥ :=
  informationalConsequence_singleton_iff.2 fun _ h w hw ↦
    let ⟨w', hw', hφ⟩ := (h w hw).2; (h w' hw').1 hφ

/-- *Not p and might p* is true at a diagonal index whose state holds a world of `p` and whose
world lies outside `p`, so it is a diagonal contradiction only when there is no such pair. -/
theorem diagonalConsequence_compl_inf_might_iff :
    DiagonalConsequence {(ofProp p)ᶜ ⊓ (ofProp p).might} ⊥ ↔ p = ∅ ∨ p = Set.univ := by
  refine ⟨fun h ↦ by_contra fun hp ↦ ?_, ?_⟩
  · obtain ⟨w, hw, v, hv⟩ := exists_mem_notMem hp
    exact h ⟨⟨{w, v}, v⟩, .inr rfl⟩ (by rintro _ rfl; exact ⟨hv, w, .inl rfl, hw⟩)
  · rintro (rfl | rfl) i hi
    · obtain ⟨-, _, -, h⟩ := hi _ rfl
      exact h
    · exact (hi _ rfl).1 trivial

/-- Nonfactivity of epistemic possibility. -/
theorem informationalConsequence_might_iff :
    InformationalConsequence {(ofProp p).might} (ofProp p) ↔ p = ∅ ∨ p = Set.univ := by
  rw [informationalConsequence_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hp ↦ ?_, ?_⟩
  · obtain ⟨w, hw, v, hv⟩ := exists_mem_notMem hp
    exact hv (h {w, v} (fun _ _ ↦ ⟨w, .inl rfl, hw⟩) v (.inr rfl))
  · rintro (rfl | rfl) s h
    · rcases (acceptedIn_might_iff _).1 h with rfl | ⟨_, _, h⟩
      exacts [acceptedIn_empty _, h.elim]
    · exact fun _ _ ↦ trivial

end DomainSemantics
