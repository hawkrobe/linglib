module

public import Linglib.Semantics.Aspect.Incremental
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype

/-!
# Kratzer (2003): theme arguments

A relation between individuals and events is cumulative when it relates the sum of two individuals
to the sum of two events it relates them to; this is summativity of a thematic relation. The
agent relation is cumulative: when four men between them remove the sod, dig a hole, place a rose
bush in it, add compost and cover the roots, the planting is the sum of their actions and its
agent is the sum of the four. A theme relation shared by all verbs is not: the themes of the
actions are the sod, the hole, the bush, the compost and the soil, and the theme of the planting
is the rose bush alone. The relation between a planting and what is planted, which the verb
itself denotes, is cumulative, so the theme is an argument of the verb and not of a separate
thematic predicate.

A cumulative relation restricted to the events of a cumulative verb is cumulative, so a verb whose
object is introduced by a cumulative thematic relation has a cumulative relation of its own. The
converse fails, and the planting is the witness.

## Main definitions

* `Kratzer2003.agent`: the agent of a sum of actions, the sum of their agents.
* `Kratzer2003.theme`: the theme relation of the scenario, on the single actions and the plantings.
* `Kratzer2003.plant`: the relation between a planting and what is planted, the theme relation
  restricted to plantings.

## Implementation notes

An event of the scenario is a set of actions, and the planting of the rose bush is the set of its
six. The different layers of soil are one portion of soil, and the manure, leaf mold and compost
are one portion of compost. The theme of the digging is the hole, where the source leaves open
whether it is the hole or the soil removed. The planting of the lilies, from the source's example
of planting roses and lilies, is one further action, for which the source names no agent.

## TODO

The source's discussion of causatives as an apparent exception to the cumulativity of the agent
relation, and its survey of object relations by verb class, are not formalized.

## References

* [kratzer-2003]
* [krifka-1998]
-/

@[expose] public section

namespace Kratzer2003

open Mereology Aspect
open scoped SetRel

/-! ### Restricting a relation to the events of a verb -/

section Restrict

variable {α β : Type*} {θ : SetRel α β} {V : Set β} {OBJ : Set α}

theorem vp_inter_univ_prod : VP (θ ∩ Set.univ ×ˢ V) OBJ = V ∩ VP θ OBJ :=
  Set.ext fun _ ↦ ⟨fun ⟨x, hx, hθ, _, hV⟩ ↦ ⟨hV, x, hx, hθ⟩,
    fun ⟨hV, x, hx, hθ⟩ ↦ ⟨x, hx, hθ, trivial, hV⟩⟩

theorem sum_inter_univ_prod [SemilatticeSup α] [SemilatticeSup β] (hθ : SUM θ) (hV : CUM V) :
    SUM (θ ∩ Set.univ ×ˢ V) :=
  hθ.inter (supClosed_univ.prod hV)

end Restrict

/-! ### The planting of the rose bush -/

/-- The actions that make up the planting of the rose bush, and a planting of lilies. -/
inductive Action
  | removeSod | dig | loosen | place | add | cover | plantLilies
  deriving DecidableEq, Fintype

/-- The four men. -/
inductive Person
  | alan | brian | campbell | dunn
  deriving DecidableEq, Fintype

/-- What the actions act on. -/
inductive Thing
  | sod | hole | soil | bush | compost | lilies
  deriving DecidableEq, Fintype

/-- Who performs each action of the rose bush scenario: Alan removes the sod and digs, Brian
loosens the bottom soil and places the bush, Campbell adds compost and Dunn covers the roots. -/
def Action.agent : Action → Option Person
  | .removeSod | .dig => some .alan
  | .loosen | .place => some .brian
  | .add => some .campbell
  | .cover => some .dunn
  | .plantLilies => none

/-- What each action acts on. -/
def Action.theme : Action → Thing
  | .removeSod => .sod
  | .dig => .hole
  | .loosen | .cover => .soil
  | .place => .bush
  | .add => .compost
  | .plantLilies => .lilies

/-- The planting of the rose bush, the sum of the six actions. -/
def rosePlanting : Finset Action := {.removeSod, .dig, .loosen, .place, .add, .cover}

/-- The agent of a sum of actions is the sum of their agents. -/
def agent : SupHom (Finset Action) (Finset Person) where
  toFun e := e.biUnion fun a ↦ a.agent.toFinset
  map_sup' _ _ := Finset.union_biUnion

/-- The agent of the planting of the rose bush is the four men together. -/
theorem agent_rosePlanting : agent rosePlanting = Finset.univ := by decide

/-- The agent relation of the scenario is cumulative. -/
theorem sum_agent : SUM {p : Finset Person × Finset Action | agent p.2 = p.1} := by
  intro a ha b hb
  exact (map_sup agent a.2 b.2).trans (congr_arg₂ (· ⊔ ·) ha hb)

/-- The theme relation of the scenario: each action has what it acts on as its theme, the
planting of the rose bush has the rose bush, and the planting of the rose bush and the lilies has
the two. -/
def theme : SetRel (Finset Thing) (Finset Action) :=
  {p | (∃ a, p.2 = {a} ∧ p.1 = {a.theme}) ∨ p.2 = rosePlanting ∧ p.1 = {.bush} ∨
    p.2 = Finset.univ ∧ p.1 = {.bush, .lilies}}

/-- The plantings of the scenario: of the rose bush, of the lilies, and of both. -/
def plantings : Set (Finset Action) := {rosePlanting, {.plantLilies}, Finset.univ}

/-- The relation between a planting and what is planted, the theme relation on plantings. -/
def plant : SetRel (Finset Thing) (Finset Action) := theme ∩ Set.univ ×ˢ plantings

theorem plant_iff {x : Finset Thing} {e : Finset Action} :
    x ~[plant] e ↔ e = rosePlanting ∧ x = {.bush} ∨ e = {.plantLilies} ∧ x = {.lilies} ∨
      e = Finset.univ ∧ x = {.bush, .lilies} := by
  constructor
  · rintro ⟨⟨a, rfl, rfl⟩ | h | h, -, he | he | he⟩
    · exact absurd he (by revert a; decide)
    · obtain rfl : a = .plantLilies := Finset.singleton_injective he
      exact .inr (.inl ⟨rfl, rfl⟩)
    · exact absurd he (by revert a; decide)
    all_goals first | exact .inl h | exact .inr (.inr h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.inr (.inl ⟨rfl, rfl⟩), trivial, .inl rfl⟩
    · exact ⟨.inl ⟨_, rfl, rfl⟩, trivial, .inr (.inl rfl)⟩
    · exact ⟨.inr (.inr ⟨rfl, rfl⟩), trivial, .inr (.inr rfl)⟩

/-- The theme relation is not cumulative: the sum of the themes of the six actions would be the
theme of the planting of the rose bush, and its theme is the rose bush alone. -/
theorem not_sum_theme : ¬ SUM theme := fun h ↦ by
  have hsup : rosePlanting.sup
      (fun a : Action ↦ (({a.theme} : Finset Thing), ({a} : Finset Action))) =
      ({.sod, .hole, .soil, .bush, .compost}, rosePlanting) := by decide
  have hmem := h.finsetSup_mem (t := rosePlanting) ⟨.dig, by decide⟩
    (f := fun a : Action ↦ (({a.theme} : Finset Thing), ({a} : Finset Action)))
    fun a _ ↦ .inl ⟨a, rfl, rfl⟩
  rw [hsup] at hmem
  rcases hmem with ⟨a, ha, -⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact absurd ha (by revert a; decide)
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)

/-- The relation between a planting and what is planted is cumulative: the planting of the rose
bush and the planting of the lilies sum to a planting of the two. -/
theorem sum_plant : SUM plant := by
  rintro ⟨x, e⟩ hx ⟨y, e'⟩ hy
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := plant_iff.1 hx <;>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := plant_iff.1 hy <;>
    exact plant_iff.2 (by decide)

/-- A verb's own relation can be cumulative when the thematic relation it restricts is not, so
cumulativity of the verb's relation is the weaker assumption. -/
theorem exists_sum_inter_not_sum :
    ∃ (θ : SetRel (Finset Thing) (Finset Action)) (V : Set (Finset Action)),
      CUM V ∧ SUM (θ ∩ Set.univ ×ˢ V) ∧ ¬ SUM θ :=
  ⟨theme, plantings, by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;> simp only [plantings] <;> decide,
    sum_plant, not_sum_theme⟩

-- planting carries cumulativity to the verb phrase although the theme relation is not cumulative
theorem cum_vp_plant {OBJ : Set (Finset Thing)} (hObj : CUM OBJ) :
    CUM (plantings ∩ VP theme OBJ) :=
  vp_inter_univ_prod ▸ vp_cum sum_plant hObj

end Kratzer2003
