module

public import Linglib.Logic.Team.Bilateral.Classical
public import Linglib.Logic.Team.Bilateral.FreeChoice

/-!
# Aloni (2022): free choice and the neglect of the empty state

In bilateral state-based modal logic a state supports a disjunction when it splits into a part
supporting each disjunct, and one of the parts may be empty. Pragmatic enrichment conjoins the
non-emptiness atom `NE` to every subformula, which rules the empty part out. We check the
paper's illustration of narrow-scope free choice on four worlds `w_ab`, `w_a`, `w_b`, `w_∅`
named for the letters true at them, at the state `{w_ab}`. Where `w_ab` sees only `w_a`, the
state supports `◇(a ∨ b)` and neither `◇b` nor the enriched `[◇(a ∨ b)]⁺`. Where `w_ab` sees
`w_a` and `w_b`, it supports `[◇(a ∨ b)]⁺`.

## References

* [M. Aloni, *Logic and Conversation: The Case of Free Choice* (2022)][aloni-2022]
-/

@[expose] public section

namespace Aloni2022

open Bilateral Team ModalLogic

/-- The four worlds of Figure 4, named for the letters true at them. -/
inductive World where
  | ab | a | b | none
  deriving DecidableEq

/-- The two proposition letters. -/
inductive Letter where
  | a | b

/-- A letter is true at the worlds whose name contains it. -/
def val : Letter → World → Prop
  | .a, w => w = .ab ∨ w = .a
  | .b, w => w = .ab ∨ w = .b

/-- Figure 4(a): `w_ab` sees only `w_a`. -/
def oneSuccessor : KripkeModel World Letter := ⟨fun w ↦ if w = .ab then {.a} else ∅, val⟩

/-- Figure 4(b): `w_ab` sees `w_a` and `w_b`. -/
def twoSuccessors : KripkeModel World Letter := ⟨fun w ↦ if w = .ab then {.a, .b} else ∅, val⟩

/-- The formula `◇(a ∨ b)`. -/
abbrev possAOrB : Formula Letter := .poss (.disj (.atom .a) (.atom .b))

-- Figure 4(a): the state supports the classical `◇(a ∨ b)`
theorem support_possAOrB_oneSuccessor : support oneSuccessor possAOrB {.ab} :=
  (support_iff_forall_realize (φ := possAOrB) ⟨trivial, trivial⟩).2 <| by
    simp [Formula.Realize, Diamond, oneSuccessor, val]

theorem not_support_poss_b_oneSuccessor :
    ¬ support oneSuccessor (.poss (.atom .b)) {.ab} := fun h ↦ by
  have := (support_iff_forall_realize (φ := .poss (.atom Letter.b)) trivial).1 h .ab (by simp)
  simp [Formula.Realize, Diamond, oneSuccessor, val] at this

/-- Figure 4(a): a state can support `◇(a ∨ b)` without supporting its enrichment, since the
disjunct `b` is not a possibility there. -/
theorem not_support_enrich_oneSuccessor : ¬ support oneSuccessor possAOrB.enrich {.ab} :=
  fun h ↦ not_support_poss_b_oneSuccessor
    (narrowScopeFC (M := oneSuccessor) (s := {.ab}) (α := .atom .a) (β := .atom .b)
      (by exact trivial) (by exact trivial) h).2

/-- Figure 4(b): with both disjuncts possible, the state supports the enriched `[◇(a ∨ b)]⁺`. -/
theorem support_enrich_twoSuccessors : support twoSuccessors possAOrB.enrich {.ab} := by
  refine ⟨mem_poss.2 fun w hw ↦ ⟨{.a, .b}, ?_, Finset.insert_nonempty _ _,
    ⟨?_, Finset.insert_nonempty _ _⟩⟩, Finset.singleton_nonempty _⟩
  · obtain rfl : w = .ab := by simpa using hw
    simp [twoSuccessors]
  · exact Set.mem_sups.2 ⟨{.a}, ⟨by simp [Formula.den, twoSuccessors, val], by simp [Formula.den]⟩,
      {.b}, ⟨by simp [Formula.den, twoSuccessors, val], by simp [Formula.den]⟩, by decide⟩

end Aloni2022
