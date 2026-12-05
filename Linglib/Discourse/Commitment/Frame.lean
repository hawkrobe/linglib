module

public import Linglib.Logic.Modal.Systems
public import Linglib.Discourse.Commitment.Basic
public import Linglib.Discourse.Commitment.Proposition

/-!
# Belief and commitment frames

A *belief–commitment frame* on a set of worlds has an accessibility relation for the beliefs of
each agent `a` and an accessibility relation for the commitments of each agent `a` towards each
agent `b`. Belief is serial, transitive and Euclidean. Commitment is transitive and Euclidean but
need not be serial, so an agent can be committed to a contradiction.

An agent `a` *believes* `π` at `w` when `π` holds at every world that is belief-accessible for `a`
from `w`, and `a` is *committed* to `π` towards `b` at `w` when `π` holds at every world that is
commitment-accessible for `a` towards `b` from `w`. The performative update of `a`'s commitment
relation towards `b` by `π` keeps the pairs whose second world is in `π`.

A frame is *sincere* when each agent's belief relation is contained in each of its commitment
relations, so that an agent believes what it is committed to. A frame is *competent* when each
agent's belief relation is contained in every other agent's, so that every agent believes what
any agent believes.

## Main definitions

* `Frame W A`: a belief–commitment frame with worlds `W` and agents `A`.
* `Frame.Believes c a π w`: `π` holds at every world belief-accessible for `a` from `w`.
* `Frame.Committed c a b π w`: `π` holds at every world commitment-accessible for `a` towards `b`
  from `w`.
* `Frame.restrictCommitment c a b π`: the frame `c` after the performative update of `a`'s
  commitment relation towards `b` by `π`.
* `Frame.Sincere c`, `Frame.Competent c`: the two conditions relating belief and commitment.
* `Frame.toState c b w`: the commitment state of what each agent is committed to towards `b` at
  `w`.

## Main results

* `Frame.committed_restrictCommitment`: after the update by `π`, `a` is committed to `π` towards
  `b` at every world.
* `Frame.Sincere.believes_of_committed_of_competent`: in a sincere and competent frame, if `a` is
  committed to `π` towards `b` then `b` believes `π`.
* `Frame.sincere_restrictCommitment_iff`: the update of a sincere frame by `π` is sincere if and
  only if `a` believes `π` at every world.
* `Frame.competent_iff`: a frame is competent if and only if all agents have the same belief
  relation.
* `Frame.sincere_iff_forall_sincere_toState`: a frame is sincere if and only if each of its
  commitment states is sincere with respect to belief.

## Implementation notes

A proposition is a set of worlds, so a frame has no valuation. That the set of worlds is nonempty
is a hypothesis of the results that need it and not a field.

## References

* [van-der-leer-2026]
* [asher-lascarides-2003]
-/

@[expose] public section

namespace Commitment

open ModalLogic (IsKD45Frame IsK45Frame)
open scoped ModalLogic SetRel

variable {W A : Type*}

/-- A belief–commitment frame has a KD45 belief accessibility for each agent and a K45
commitment accessibility for each ordered pair of agents ([van-der-leer-2026] Definition 2,
where it is a *commitment state*). -/
@[ext]
structure Frame (W A : Type*) where
  /-- `a`'s doxastic accessibility. -/
  belief : A → SetRel W W
  /-- The commitment accessibility of `a` towards `b` relates `w` to the worlds that satisfy
  everything `a` is committed to towards `b` at `w`. -/
  commitment : A × A → SetRel W W
  belief_kd45 : ∀ a, IsKD45Frame (belief a)
  commitment_k45 : ∀ k, IsK45Frame (commitment k)

namespace Frame

variable (c : Frame W A) (a b : A) (π τ : Set W) (w : W)

instance (a : A) : IsKD45Frame (c.belief a) := c.belief_kd45 a

instance (k : A × A) : IsK45Frame (c.commitment k) := c.commitment_k45 k

instance {κ : Type*} {O : κ → SetRel W W} {k k' : κ} {φ : Set W} [IsK45Frame (O k')] :
    IsK45Frame (Commitment.perform O k φ k') where
  trans _ _ _ h₁ h₂ := ⟨(O k').trans h₁.1 h₂.1, h₂.2⟩
  eucl _ _ _ h₁ h₂ := ⟨ModalLogic.IsEuclidean.eucl _ _ _ h₁.1 h₂.1, h₂.2⟩

/-- Every world is accessible from every world. -/
instance : Inhabited (Frame W A) :=
  ⟨{ belief _ := .univ
     commitment _ := .univ
     belief_kd45 _ := {}
     commitment_k45 _ := {} }⟩

/-- The update `c⌈π⌉_{a,b}` is the performative update of `O_{a,b}` by `π`, which keeps the pairs
`(w, v)` with `v ∈ π` and leaves the other relations unchanged ([van-der-leer-2026] Definition 4).
-/
def restrictCommitment : Frame W A where
  belief := c.belief
  commitment := perform c.commitment (a, b) π
  belief_kd45 := c.belief_kd45
  commitment_k45 _ := inferInstance

@[simp] theorem restrictCommitment_belief : (c.restrictCommitment a b π).belief = c.belief := rfl

@[simp] theorem restrictCommitment_commitment :
    (c.restrictCommitment a b π).commitment = perform c.commitment (a, b) π := rfl

theorem restrictCommitment_self (v : W) :
    w ~[(c.restrictCommitment a b π).commitment (a, b)] v ↔ w ~[c.commitment (a, b)] v ∧ v ∈ π := by
  simp

theorem restrictCommitment_other {k : A × A} (h : k ≠ (a, b)) :
    (c.restrictCommitment a b π).commitment k = c.commitment k :=
  perform_of_ne h

theorem restrictCommitment_commitment_le (k : A × A) :
    (c.restrictCommitment a b π).commitment k ⊆ c.commitment k :=
  perform_subset k

theorem restrictCommitment_restrictCommitment :
    (c.restrictCommitment a b π).restrictCommitment a b τ = c.restrictCommitment a b (π ∩ τ) :=
  Frame.ext rfl perform_perform

theorem restrictCommitment_comm (a' b' : A) :
    (c.restrictCommitment a b π).restrictCommitment a' b' τ =
      (c.restrictCommitment a' b' τ).restrictCommitment a b π :=
  Frame.ext rfl perform_comm

theorem restrictCommitment_mono (h : π ⊆ τ) (k : A × A) :
    (c.restrictCommitment a b π).commitment k ⊆ (c.restrictCommitment a b τ).commitment k :=
  perform_mono h k

/-! ### Modal operators -/

/-- An agent `a` believes `π` at `w` when `π` holds at every `B_a`-accessible world
([van-der-leer-2026] Definition 3). -/
def Believes : Prop :=
  □[c.belief a] (· ∈ π) w

/-- An agent `a` is committed towards `b` to `π` at `w` when `π` holds at every
`O_{a,b}`-accessible world ([van-der-leer-2026] Definition 3). -/
def Committed : Prop :=
  □[c.commitment (a, b)] (· ∈ π) w

theorem setOf_committed : {w | c.Committed a b π w} = ((a, b) ⊢[c.commitment] π) := rfl

/-- The performative update commits `a` towards `b` to `π`, `c⌈π⌉_{a,b} ⊨ C_{a,b} π`
([van-der-leer-2026] Theorem 25 at the level of states). -/
theorem committed_restrictCommitment : (c.restrictCommitment a b π).Committed a b π w :=
  fun _ h ↦ h.2 rfl

theorem restrictCommitment_eq_self : c.restrictCommitment a b π = c ↔ ∀ w, c.Committed a b π w :=
  ⟨fun h ↦ Set.eq_univ_iff_forall.1 (perform_eq_self_iff.1 (congrArg Frame.commitment h)),
    fun h ↦ Frame.ext rfl (perform_eq_self_iff.2 (Set.eq_univ_iff_forall.2 h))⟩

theorem restrictCommitment_restrictCommitment_eq_self_iff (a' b' : A) :
    (c.restrictCommitment a b π).restrictCommitment a' b' τ = c ↔
      c.restrictCommitment a b π = c ∧ c.restrictCommitment a' b' τ = c := by
  simp only [restrictCommitment_eq_self]
  refine ⟨fun h ↦ ⟨fun w v hv ↦ ?_, fun w v hv ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← h] at hv
    exact hv.1.2 rfl
  · rw [← h] at hv
    exact hv.2 rfl
  · rw [(c.restrictCommitment_eq_self a b π).2 h.1, (c.restrictCommitment_eq_self a' b' τ).2 h.2]

/-! ### Frame conditions linking belief and commitment -/

/-- A frame is sincere when belief is contained in commitment for every pair of agents, so that
an agent believes what it is committed to ([van-der-leer-2026] Definition 5). -/
def Sincere : Prop :=
  ∀ x y, c.belief x ⊆ c.commitment (x, y)

/-- A frame is competent when, for every pair `(x, y)`, the worlds `y` considers possible are
among those `x` considers possible, so that `y` believes what `x` believes
([van-der-leer-2026] Definition 5). -/
def Competent : Prop :=
  ∀ x y, c.belief y ⊆ c.belief x

variable {c a b π w}

/-- Under Sincerity, commitment entails belief ([van-der-leer-2026] Theorem 26(1)). -/
theorem Sincere.believes_of_committed (h : c.Sincere) : c.Committed a b π w → c.Believes a π w :=
  fun hcom v hbel ↦ hcom v (h a b hbel)

/-- Under Competence, `a`'s belief entails `b`'s ([van-der-leer-2026] Theorem 26(2)). -/
theorem Competent.believes_of_believes (h : c.Competent) : c.Believes a π w → c.Believes b π w :=
  fun hbel v hbelB ↦ hbel v (h a b hbelB)

/-- Under Sincerity and Competence, `a`'s commitment towards `b` entails `b`'s belief, the
informative update ([van-der-leer-2026] Theorem 26(3)). -/
theorem Sincere.believes_of_committed_of_competent (hsin : c.Sincere) (hcomp : c.Competent) :
    c.Committed a b π w → c.Believes b π w :=
  fun hcom ↦ hcomp.believes_of_believes (hsin.believes_of_committed hcom)

theorem sincere_restrictCommitment_iff :
    (c.restrictCommitment a b π).Sincere ↔ c.Sincere ∧ ∀ w, c.Believes a π w := by
  refine ⟨fun h ↦ ⟨fun x y ↦ (h x y).trans (c.restrictCommitment_commitment_le a b π (x, y)),
    fun w ↦ h.believes_of_committed (c.committed_restrictCommitment a b π w)⟩, ?_⟩
  rintro ⟨hs, hb⟩ x y p hp
  exact ⟨hs x y hp, fun e ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact hb p.1 p.2 hp⟩

/-- Competence relates every pair of agents in both directions, so it holds iff all agents share
one belief relation. -/
theorem competent_iff : c.Competent ↔ ∀ x y, c.belief x = c.belief y :=
  ⟨fun h x y ↦ (h y x).antisymm (h x y), fun h x y ↦ (h x y).superset⟩

/-! ### Projection onto commitment states -/

variable (c b w)

/-- The commitments towards `b` at `w` form the commitment state in which each agent `a` is
committed to every proposition true at all `O_{a,b}`-successors of `w`. -/
def toState : State A W := {q | c.Committed q.1 b q.2 w}

variable {b w}

theorem commitmentSet_toState :
    (c.toState b w).commitmentSet a = {v | w ~[c.commitment (a, b)] v} :=
  Set.Subset.antisymm (State.commitmentSet_subset (k := a) fun _ ↦ id)
    fun _ hv ↦ State.mem_commitmentSet.2 fun _ hπ ↦ hπ _ hv

/-- On commitment states, `c⌈π⌉_{a,b}` adds `a`'s commitment to `π`. -/
theorem commitmentSet_toState_restrictCommitment :
    ((c.restrictCommitment a b π).toState b w).commitmentSet =
      (insert (a, π) (c.toState b w)).commitmentSet := by
  funext a'
  by_cases h : a' = a
  · subst h
    rw [State.commitmentSet_insert_self, commitmentSet_toState, commitmentSet_toState]
    ext
    simp [and_comm]
  · rw [State.commitmentSet_insert_of_ne h, commitmentSet_toState, commitmentSet_toState,
      restrictCommitment_other c a b π fun e ↦ h (Prod.mk.inj e).1]

variable {c}

theorem sincere_iff_forall_sincere_toState :
    c.Sincere ↔ ∀ y w, (c.toState y w).Sincere (fun a v ↦ {π | c.Believes a π v}) w :=
  ⟨fun hs _ _ _ _ hπ ↦ hs.believes_of_committed hπ,
    fun h x y p hp ↦ h y p.1 x {v | p.1 ~[c.commitment (x, y)] v} (fun _ ↦ id) p.2 hp⟩

end Frame

end Commitment
