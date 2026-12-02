module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Core.Data.Part.Pi
public import Linglib.Semantics.Causation.CausalModel.Development
public import Linglib.Core.Relation.ReflTransGen

/-!
# Bar-Asher Siegal 2026: causation and causal relations

Causal knowledge is a structural equation model, and a sufficient set for an effect is a situation
that leaves the effect open and whose Kleene development forces it. A sufficient set is minimal
when it no longer forces the effect once any one of its conditions is dropped. The door opens when
the handle is turned with the lock off, or when the circuit is closed with the power on and the
lock off, and pressing the button closes the circuit. With everything on and the lock off, the
minimal sufficient sets realized are three: the manual one, the automatic one, and the automatic
one with the button in place of the circuit.

A world has a completed sufficient set when the development of one minimal sufficient set that it
realizes includes every minimal sufficient set that it realizes. The verb *cause* then selects any
condition of a realized minimal sufficient set, and a change-of-state verb selects the temporally
final condition of one. Selection by a change-of-state verb implies selection by *cause*, and not
conversely: with the lock disengaged before the handle is turned, the lock and the handle both
caused the door to open, and only the handle opened it. When the door opens by the button, the
button and the circuit each open it, each being final in its own sufficient set, while the power
only causes it to open. When the handle is turned and the button pressed on a powered door, the
world has no completed sufficient set and neither construction selects a cause.

## Implementation notes

The review states the selection constraints in prose and takes sufficient sets from Baglini and
Bar-Asher Siegal. Their sufficient sets include, beside a set, the set enlarged by a condition that
determines one of its members, and their uniqueness requirement exempts the sufficient sets
included in the completed one. Here a condition is necessary within a set when the set without it
no longer forces the effect, so only the minimal sets are sufficient sets, and an enlarged set is
part of the development of a minimal one. The exemption is then inclusion in that development.

The door is a causal model whose exogenous variables (handle, lock, power, button) read the
context, a world is a situation settling every variable, and the times of a world's conditions
are a map from the variables to a preorder.

## TODO

* That the three sets are the door's only minimal sufficient sets, among all situations, is
  checked by evaluation and not proved; a proof needs the door's forced values characterized
  through its equations.

## References

* [bar-asher-siegal-2026]
* [baglini-bar-asher-siegal-2025]
* [fodor-1970]
-/

@[expose] public section

namespace BarAsherSiegal2026

open CausalModel

/-! ### Sufficient sets and selection -/

section Selection

variable {U W : Type*} {α : W → Type*} [DecidableEq W] (M : CausalModel U W α) [M.IsAcyclic]

/-- A sufficient set for `effect = xE` is a situation not settling the effect that forces it. -/
def IsSufficientSet (S : ∀ v, Part (α v)) (effect : W) (xE : α effect) : Prop :=
  S effect = ⊥ ∧ M.Forced S effect xE

/-- A minimal sufficient set is a sufficient set that no longer forces the effect once any one of
its conditions is dropped. -/
def IsMinimalSufficientSet (S : ∀ v, Part (α v)) (effect : W) (xE : α effect) : Prop :=
  IsSufficientSet M S effect xE ∧ ∀ v, S v ≠ ⊥ → ¬ M.Forced (Function.update S v ⊥) effect xE

/-- The world `w` has a completed sufficient set: the development of some minimal sufficient set
realized in `w` includes every minimal sufficient set realized in `w`. -/
def HasCompletedSet (w : ∀ v, Part (α v)) (effect : W) (xE : α effect) : Prop :=
  ∃ S, S ≤ w ∧ IsMinimalSufficientSet M S effect xE ∧
    ∀ S', S' ≤ w → IsMinimalSufficientSet M S' effect xE → S' ≤ M.development S

/-- The verb *cause* selects any condition of a minimal sufficient set realized in a world with a
completed sufficient set. -/
def SelectsMember (w : ∀ v, Part (α v)) (c effect : W) (xE : α effect) : Prop :=
  HasCompletedSet M w effect xE ∧ ∃ S, S ≤ w ∧ IsMinimalSufficientSet M S effect xE ∧ S c ≠ ⊥

variable {T : Type*} [Preorder T]

/-- A change-of-state verb selects the temporally final condition of a minimal sufficient set
realized in a world with a completed sufficient set, `time` ordering the world's conditions. -/
def SelectsFinal (w : ∀ v, Part (α v)) (time : W → T) (c effect : W) (xE : α effect) : Prop :=
  HasCompletedSet M w effect xE ∧ ∃ S, S ≤ w ∧ IsMinimalSufficientSet M S effect xE ∧ S c ≠ ⊥ ∧
    ∀ v, S v ≠ ⊥ → time v ≤ time c

variable {M} {effect : W} {xE : α effect}

/-- A condition that a change-of-state verb selects is one that *cause* selects, the entailment
from *Sam opened the door* to *Sam caused the door to open*. -/
theorem SelectsFinal.selectsMember {w : ∀ v, Part (α v)} {time : W → T} {c : W}
    (h : SelectsFinal M w time c effect xE) : SelectsMember M w c effect xE :=
  let ⟨hw, S, hS, hmin, hc, _⟩ := h; ⟨hw, S, hS, hmin, hc⟩

section Decidable

variable [Fintype U] [Inhabited U] [∀ v, Inhabited (α v)] [∀ v, DecidableEq (α v)]
  [∀ v, Fintype (α v)] [Fintype W] [DecidableRel M.graph.Adj]

instance (S : ∀ v, Part (α v)) [∀ v, Decidable (S v).Dom] :
    Decidable (IsSufficientSet M S effect xE) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (S : ∀ v, Part (α v)) [∀ v, Decidable (S v).Dom] :
    Decidable (IsMinimalSufficientSet M S effect xE) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (w : ∀ v, Part (α v)) [∀ v, Decidable (w v).Dom] :
    Decidable (HasCompletedSet M w effect xE) :=
  inferInstanceAs (Decidable (∃ _, _))

instance (w : ∀ v, Part (α v)) [∀ v, Decidable (w v).Dom] (c : W) :
    Decidable (SelectsMember M w c effect xE) :=
  inferInstanceAs (Decidable (_ ∧ ∃ _, _))

instance [DecidableLE T] (w : ∀ v, Part (α v)) [∀ v, Decidable (w v).Dom] (time : W → T) (c : W) :
    Decidable (SelectsFinal M w time c effect xE) :=
  inferInstanceAs (Decidable (_ ∧ ∃ _, _))

end Decidable

end Selection

/-! ### The door of Figure 1 -/

/-- The variables of Figure 1. -/
inductive V | handle | lock | circuit | electricity | button | doorOpens
  deriving DecidableEq, Fintype, Repr

/-- The button closes the circuit; handle, lock, circuit and power bear on the door. -/
def edges : Finset (V × V) :=
  {(.button, .circuit), (.handle, .doorOpens), (.lock, .doorOpens), (.circuit, .doorOpens),
    (.electricity, .doorOpens)}

/-- The context settles the handle, the lock, the power, and the button. -/
structure Context where
  handle : Bool
  lock : Bool
  electricity : Bool
  button : Bool
  deriving DecidableEq, Fintype, Inhabited, Repr

/-- The structural entailments G, H and I: the circuit closes when the button is pressed, and
the door opens manually (handle on, lock off) or automatically (circuit and power on, lock
off). -/
def model : CausalModel Context V fun _ ↦ Bool where
  graph := ⟨fun w v ↦ (w, v) ∈ edges⟩
  eqn
    | .handle => fun u _ ↦ u.handle
    | .lock => fun u _ ↦ u.lock
    | .electricity => fun u _ ↦ u.electricity
    | .button => fun u _ ↦ u.button
    | .circuit => fun _ x ↦ x .button
    | .doorOpens => fun _ x ↦
        (x .handle && !x .lock) || (x .circuit && x .electricity && !x .lock)

instance : DecidableRel model.graph.Adj := fun w v ↦ inferInstanceAs (Decidable ((w, v) ∈ edges))

instance : model.IsAcyclic := Finite.wellFounded_of_irrefl_transGen (by decide)

/-- Sufficient set I: handle on, lock off. -/
abbrev manual : V → Part Bool := [.handle ← true, .lock ← false]

/-- Sufficient set H: circuit and power on, lock off. -/
abbrev automatic : V → Part Bool := [.circuit ← true, .electricity ← true, .lock ← false]

/-- The automatic set with the button in place of the circuit that it closes. -/
abbrev pressed : V → Part Bool := [.button ← true, .electricity ← true, .lock ← false]

/-- The world in which the handle is turned on an unlocked, unpowered door. -/
abbrev handleWorld : V → Part Bool :=
  [.handle ← true, .lock ← false, .button ← false, .electricity ← false, .circuit ← false,
    .doorOpens ← true]

/-- The world in which the button is pressed on an unlocked, powered door. -/
abbrev buttonWorld : V → Part Bool :=
  [.handle ← false, .lock ← false, .button ← true, .electricity ← true, .circuit ← true,
    .doorOpens ← true]

/-- The overdetermined world: handle turned and button pressed on a powered, unlocked door. -/
abbrev bothWorld : V → Part Bool :=
  [.handle ← true, .lock ← false, .button ← true, .electricity ← true, .circuit ← true,
    .doorOpens ← true]

/-- The lock was disengaged first, the handle turned last. -/
def time : V → ℕ | .lock => 0 | .handle => 2 | _ => 1

/-- The lock was disengaged and the power on first, then the button pressed, closing the
circuit. -/
def pressTime : V → ℕ | .button => 1 | .circuit => 2 | .doorOpens => 3 | _ => 0

/-- Of the situations realized when the handle is turned and the button pressed on a powered,
unlocked door, the minimal sufficient sets are the manual set, the automatic set, and the
automatic set with the button in place of the circuit. -/
theorem isMinimalSufficientSet_iff_of_le {S : V → Part Bool} (h : S ≤ bothWorld) :
    IsMinimalSufficientSet model S .doorOpens true ↔ S = manual ∨ S = automatic ∨ S = pressed := by
  revert S
  decide +kernel

theorem handle_selectsFinal : SelectsFinal model handleWorld time .handle .doorOpens true := by
  decide +kernel

/-- *Cause* selects the lock disengaged before the handle was turned and a change-of-state verb
does not, so the entailment from *open* to *cause to open* has no converse. -/
theorem lock_selectsMember_and_not_selectsFinal :
    SelectsMember model handleWorld .lock .doorOpens true ∧
      ¬ SelectsFinal model handleWorld time .lock .doorOpens true := by
  decide +kernel

/-- When the door opens by the button, the button and the circuit it closes each open the door,
and the power causes it to open without opening it. -/
theorem button_circuit_selectsFinal :
    SelectsFinal model buttonWorld pressTime .button .doorOpens true ∧
      SelectsFinal model buttonWorld pressTime .circuit .doorOpens true ∧
      SelectsMember model buttonWorld .electricity .doorOpens true ∧
      ¬ SelectsFinal model buttonWorld pressTime .electricity .doorOpens true := by
  decide +kernel

/-- With the handle turned and the button pressed, neither construction selects any cause. -/
theorem overdetermined (c : V) : ¬ SelectsMember model bothWorld c .doorOpens true := by
  revert c
  decide +kernel

end BarAsherSiegal2026
