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
* `Kratzer2003.theme`: the theme relation of the scenario, on the single actions and the planting.
* `Kratzer2003.plant`: the relation between the planting and what is planted, the theme relation
  restricted to plantings.

## Implementation notes

An event of the scenario is a set of the six actions, and the planting is the set of all of them.
The different layers of soil are one portion of soil, and the manure, leaf mold and compost are
one portion of compost. The theme of the digging is the hole, where the source leaves open whether
it is the hole or the soil removed.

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

/-- The actions that make up the planting. -/
inductive Action
  | removeSod | dig | loosen | place | add | cover
  deriving DecidableEq, Fintype

/-- The four men. -/
inductive Person
  | alan | brian | campbell | dunn
  deriving DecidableEq, Fintype

/-- What the actions act on. -/
inductive Thing
  | sod | hole | soil | bush | compost
  deriving DecidableEq, Fintype

/-- Who performs each action: Alan removes the sod and digs, Brian loosens the bottom soil and
places the bush, Campbell adds compost and Dunn covers the roots. -/
def Action.agent : Action → Person
  | .removeSod | .dig => .alan
  | .loosen | .place => .brian
  | .add => .campbell
  | .cover => .dunn

/-- What each action acts on. -/
def Action.theme : Action → Thing
  | .removeSod => .sod
  | .dig => .hole
  | .loosen | .cover => .soil
  | .place => .bush
  | .add => .compost

/-- The agent of a sum of actions is the sum of their agents. -/
def agent : SupHom (Finset Action) (Finset Person) where
  toFun e := e.image Action.agent
  map_sup' _ _ := Finset.image_union ..

theorem agent_univ : agent Finset.univ = Finset.univ := by decide

/-- The agent relation of the scenario is cumulative. -/
theorem sum_agent : SUM {p : Finset Person × Finset Action | agent p.2 = p.1} := by
  intro a ha b hb
  exact (map_sup agent a.2 b.2).trans (congr_arg₂ (· ⊔ ·) ha hb)

/-- The theme relation of the scenario: each action has what it acts on as its theme, and the
planting has the rose bush. -/
def theme : SetRel (Finset Thing) (Finset Action) :=
  {p | (∃ a, p.2 = {a} ∧ p.1 = {a.theme}) ∨ p.2 = Finset.univ ∧ p.1 = {.bush}}

/-- The plantings of the scenario. -/
def plantings : Set (Finset Action) := {Finset.univ}

/-- The relation between a planting and what is planted, the theme relation on plantings. -/
def plant : SetRel (Finset Thing) (Finset Action) := theme ∩ Set.univ ×ˢ plantings

private theorem singleton_ne_univ : ∀ a : Action, ({a} : Finset Action) ≠ Finset.univ := by
  decide

theorem plant_iff {x : Finset Thing} {e : Finset Action} :
    x ~[plant] e ↔ e = Finset.univ ∧ x = {.bush} := by
  refine ⟨?_, fun ⟨he, hx⟩ ↦ ⟨.inr ⟨he, hx⟩, trivial, he⟩⟩
  rintro ⟨⟨a, ha, -⟩ | h, -, he⟩
  · exact absurd (ha.symm.trans he) (singleton_ne_univ a)
  · exact h

/-- The theme relation is not cumulative: the sum of the themes of the actions would be the theme
of the planting, and the theme of the planting is the rose bush alone. -/
theorem not_sum_theme : ¬ SUM theme := fun h ↦ by
  have hne : (Finset.univ : Finset Action).Nonempty := ⟨.dig, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup
      (fun a : Action ↦ (({a.theme} : Finset Thing), ({a} : Finset Action))) =
      (Finset.univ, Finset.univ) := by decide
  have hmem := h.finsetSup_mem hne
    (f := fun a : Action ↦ (({a.theme} : Finset Thing), ({a} : Finset Action)))
    fun a _ ↦ .inl ⟨a, rfl, rfl⟩
  rw [hsup] at hmem
  rcases hmem with ⟨a, ha, -⟩ | ⟨-, hx⟩
  · exact singleton_ne_univ a ha.symm
  · exact absurd hx (by decide)

/-- The relation between a planting and what is planted is cumulative. -/
theorem sum_plant : SUM plant := by
  rintro ⟨x, e⟩ hx ⟨y, e'⟩ hy
  obtain ⟨rfl, rfl⟩ := plant_iff.1 hx
  obtain ⟨rfl, rfl⟩ := plant_iff.1 hy
  exact plant_iff.2 ⟨sup_idem _, sup_idem _⟩

/-- A verb's own relation can be cumulative when the thematic relation it restricts is not, so
cumulativity of the verb's relation is the weaker assumption. -/
theorem exists_sum_inter_not_sum :
    ∃ (θ : SetRel (Finset Thing) (Finset Action)) (V : Set (Finset Action)),
      CUM V ∧ SUM (θ ∩ Set.univ ×ˢ V) ∧ ¬ SUM θ :=
  ⟨theme, plantings, supClosed_singleton, sum_plant, not_sum_theme⟩

theorem cum_vp_plant {OBJ : Set (Finset Thing)} (hObj : CUM OBJ) :
    CUM (plantings ∩ VP theme OBJ) :=
  vp_inter_univ_prod ▸ vp_cum sum_plant hObj

end Kratzer2003
