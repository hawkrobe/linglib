module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Set.Basic
public import Linglib.Core.Data.Part

/-!
# Variable assignments

A variable assignment gives values to variables. In first-order logic and in Dynamic Predicate
Logic an assignment is total, a Tarskian valuation of every variable; in Heim and Kratzer's
composition rules, in DRT and in partial dynamic logics it is partial, defined on the variables the
discourse has introduced.

## Notation

* `Λ[n] body`: the abstraction of `body` over the index `n`, the function of an assignment `g` and
  a value `x` that is `body` at `Function.update g n x`. It is the meaning of a binder with index
  `n`, [Heim and Kratzer][heim-kratzer-1998]'s Predicate Abstraction and
  [Charlow][charlow-2018]'s `Λᵢ`, scoped to `Assignment` (`open scoped Assignment`).

## Implementation notes

* A partial assignment is a partial function `Var →. D`, written as the family `Var → Part D` so
  that it carries the pointwise order of partial values. That order is the extension order of
  [van den Berg][van-den-berg-1996] (Definition 4.1, (39)), whose undefined value is `⊥`; the
  domain is `PFun.Dom`, and one assignment extends another iff they agree on its domain
  (`PFun.le_iff_eqOn_dom`).
* The assignments of [Heim and Kratzer][heim-kratzer-1998] are `ℕ → Part D`, and their modified
  assignment ((13)) is `Function.update g n (Part.some d)`, whose domain gains `n`
  (`PFun.dom_update_some`). A total assignment is a plain function `ℕ → E`, modified by
  `Function.update g n x`, which overwrites. Abstraction is notation, not a definition: it is
  composition with `Function.update g n`, which mathlib writes out.
* Equality and the order of partial assignments are decidable where their domains are
  (`Linglib/Core/Data/Part.lean`). A system whose states are `Finset`s of assignments needs
  `DecidableEq` on the assignments themselves and takes `Var → Option D`.
* Random assignment `[x]`, relating assignments that agree off `x`, is
  `DynamicSemantics.Update.randomAssign` at the function-type register structure; it is not
  redefined here.

## References

* [groenendijk-stokhof-1991]
* [heim-kratzer-1998]
* [henkin-monk-tarski-1971]
* [van-den-berg-1996]
* [charlow-2018]
-/

@[expose] public section

/-! ### Abstraction -/

namespace Assignment

/-- `Λ[n] body` is the abstraction of `body` over the index `n`: at the assignment `g` it maps `x`
to the value of `body` at `g` updated to give `n` the value `x`. -/
scoped notation:max "Λ[" n "] " body:max => fun g x ↦ body (Function.update g n x)

end Assignment
