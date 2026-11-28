module

public import Linglib.Semantics.Degree.Quantifier
public import Linglib.Semantics.Quantifier.Exceptive
public import Mathlib.Order.Cover

/-!
# Morzycki & Gobeski (2026): Ranges and paths

Morzycki and Gobeski build the range expressions *from 5 to 10*, *between 5 and 10* and
*5 through 10* on the semantics of locatives. A range path is a set of locations, degrees, times
or individuals in an order, with a start and an end, and *from … to* is a property of paths. A
*between* phrase also has a reading as a property of points, those on some path between its
endpoints, which are [the points from one endpoint to the
other](##MorzyckiGobeski2026.between_eq_Icc).

In a cardinal or a measure phrase the range raises, and a type shift relates the degree property
it leaves to paths that contain its greatest degree. Closed existentially, the sentence says that
the greatest degree [lies from the start to the
end](##MorzyckiGobeski2026.exists_fromTo_pathShift_iff), the singleton punctual reading. Under a
universal quantifier the range takes scope: below the quantifier each individual's degree lies in
the range, the set punctual reading, and above it the degree that all share does. Where a least
degree is attained the first reading entails the second, and [not
conversely](##MorzyckiGobeski2026.highScope_not_lowScope).

*Through* relates a path to a contextual superpath: a *through* path [is the whole stretch of the
superpath between its start and its end](##MorzyckiGobeski2026.carrier_eq_of_mem_through), the
interval reading, which alone has the universal quantification an exceptive needs. Whether a path
contains its start and its end is left open, and *exclusively* says that it contains neither, so
an exclusive range between a number and its successor [is
empty](##MorzyckiGobeski2026.carrier_eq_empty_of_covBy).

## Implementation notes

* A range path is a set in an ordered domain with two bounds, its start below every member and its
  end above. The paper's paths carry an order of their own, and its truth conditions for a range
  take that order to agree with the order of the scale. A path run against the scale, as in *from
  30 to 10 Main Street*, is a path in the dual order.
* The paths of the locative literature are maps from an ordered set of positions. A monotone one
  gives a range path, its range with its two ends (`RangePath.ofMonotone`).
* The stretch a *through* path must include is formalized as the members of the superpath from
  the start of the path to its end, with the superpath and the path in the one order of the
  domain.
* The exceptive removes its complement from the domain restriction of *through*. The paper notes
  that this does not make the path omit the complement; von Fintel's restrictive exceptive, in
  `Quantifier.Exceptive.Restrictive`, does (`notMem_of_restrictive`).

## TODO

* Ignorance inferences, which the paper leaves to earlier work, and the selection of ranges by
  *range*, *span* and *cover*.
* The requirements that the endpoints differ and exclude zero, and that their order follow the
  scale, are judgments the analysis does not derive.

## References

* [morzycki-gobeski-2026]
* [gobeski-morzycki-2022]
* [zwarts-2005]
* [kracht-2002]
* [von-fintel-1993]
* [heim-2001]
-/

@[expose] public section

namespace MorzyckiGobeski2026

open Set Quantifier Quantifier.Det Quantifier.Exceptive

/-! ### Range paths (§4.1) -/

/-- A range path: a set of members of an ordered domain, with a start below them and an end above
them, (47). Neither need be a member. -/
structure RangePath (α : Type*) [Preorder α] where
  /-- The members of the path. -/
  carrier : Set α
  /-- The start of the path. -/
  start : α
  /-- The end of the path. -/
  finish : α
  start_le : ∀ x ∈ carrier, start ≤ x
  le_finish : ∀ x ∈ carrier, x ≤ finish

namespace RangePath

variable {α : Type*} [Preorder α]

instance : Membership α (RangePath α) := ⟨fun p x ↦ x ∈ p.carrier⟩

/-- The path of everything from `a` to `b`. -/
protected def Icc (a b : α) : RangePath α := ⟨Set.Icc a b, a, b, fun _ h ↦ h.1, fun _ h ↦ h.2⟩

/-- The range path of a monotone map from an ordered set of positions: the locations it visits,
from the first to the last. -/
def ofMonotone {ι : Type*} [Preorder ι] [BoundedOrder ι] (γ : ι → α) (hγ : Monotone γ) :
    RangePath α where
  carrier := range γ
  start := γ ⊥
  finish := γ ⊤
  start_le := by rintro _ ⟨i, rfl⟩; exact hγ bot_le
  le_finish := by rintro _ ⟨i, rfl⟩; exact hγ le_top

end RangePath

variable {α : Type*}

section Preorder

variable [Preorder α] {a b x : α} {D : Set α}

/-! ### *From … to* and *between* (§3.2, §3.3, §4.2) -/

/-- (54): *from `a` to `b`* holds of the paths that start at `a` and end at `b`. -/
def fromTo (a b : α) : Set (RangePath α) := {p | p.start = a ∧ p.finish = b}

/-- (34a): *between `a` and `b`*, of a point: it is on some path from `a` to `b`. -/
def between (a b : α) : Set α := {x | ∃ p ∈ fromTo a b, x ∈ p}

/-- The points between `a` and `b` are those from `a` to `b` in the order of the domain. -/
theorem between_eq_Icc : between a b = Icc a b :=
  Set.ext fun x ↦ ⟨fun ⟨p, ⟨hs, hf⟩, hx⟩ ↦ ⟨hs ▸ p.start_le x hx, hf ▸ p.le_finish x hx⟩,
    fun hx ↦ ⟨.Icc a b, ⟨rfl, rfl⟩, hx⟩⟩

/-! ### Cardinals and measure phrases (§4.3, §4.5) -/

/-- (64): the type shift from a degree property to the paths that contain its greatest degree. -/
def pathShift (D : Set α) : Set (RangePath α) := {p | ∃ m, IsGreatest D m ∧ m ∈ p}

/-- (69): some path from `a` to `b` contains the greatest degree of `D` exactly when that degree
lies from `a` to `b`, the degree quantifier `Quantifier.MaxIn` at the interval. -/
theorem exists_fromTo_pathShift_iff :
    (∃ p ∈ fromTo a b, p ∈ pathShift D) ↔ MaxIn (Icc a b) D :=
  ⟨fun ⟨p, ⟨hs, hf⟩, m, hm, hmp⟩ ↦ ⟨m, ⟨hs ▸ p.start_le m hmp, hf ▸ p.le_finish m hmp⟩, hm⟩,
    fun ⟨m, hmU, hm⟩ ↦ ⟨.Icc a b, ⟨rfl, rfl⟩, m, hm, hmU⟩⟩

-- (95): the alternative shift, to the paths that include the whole degree property, agrees with
-- (64) on the degree property of an exact numeral.
theorem exists_fromTo_singleton_subset_iff {n : α} :
    (∃ p ∈ fromTo a b, {n} ⊆ p.carrier) ↔ ∃ p ∈ fromTo a b, p ∈ pathShift {n} :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨n, isGreatest_singleton, h rfl⟩, fun ⟨_, hm, hmp⟩ ↦ by
      rintro _ rfl; exact hm.1 ▸ hmp⟩

/-! ### Scope (§4.4) -/

variable {ε : Type*} {R : Set ε} {μ : ε → α}

-- (75) and (76): with the universal above the closure of paths each individual may have a path
-- of its own, and one path serves them all.
theorem forall_exists_fromTo_iff :
    (∀ y ∈ R, ∃ p ∈ fromTo a b, μ y ∈ p) ↔ ∃ p ∈ fromTo a b, ∀ y ∈ R, μ y ∈ p :=
  ⟨fun h ↦ ⟨.Icc a b, ⟨rfl, rfl⟩, fun y hy ↦ between_eq_Icc.subset (h y hy)⟩,
    fun ⟨p, hp, h⟩ y hy ↦ ⟨p, hp, h y hy⟩⟩

end Preorder

section PartialOrder

variable [PartialOrder α] {a b : α} {ε : Type*} {R : Set ε} {μ : ε → α}

-- (75), the set punctual reading: the range below the universal says that each individual's
-- measure lies in it.
theorem lowScope_iff :
    LowScope (MaxIn (Icc a b)) (every R) (Iic ∘ μ) ↔ ∀ y ∈ R, μ y ∈ Icc a b :=
  lowScope_maxIn

-- (73): the range above the universal says that the measure all individuals reach lies in it.
theorem highScope_iff {m : α} (hm : IsLeast (μ '' R) m) :
    HighScope (MaxIn (Icc a b)) (every R) (Iic ∘ μ) ↔ m ∈ Icc a b := by
  rw [HighScope, scopeDegrees_every_Iic]
  exact ⟨fun ⟨n, hn, hg⟩ ↦ hg.unique hm.isGLB ▸ hn, fun h ↦ ⟨m, h, hm.isGLB⟩⟩

/-- The range above a universal can hold where the range below it fails: of two tourists who saw
seven and twelve capybaras, the number both saw is from five to ten, and the number one of them
saw is not. -/
theorem highScope_not_lowScope :
    ∃ μ : Bool → ℕ, HighScope (MaxIn (Icc 5 10)) (every univ) (Iic ∘ μ) ∧
      ¬ LowScope (MaxIn (Icc 5 10)) (every univ) (Iic ∘ μ) := by
  refine ⟨fun y ↦ bif y then 12 else 7, (highScope_iff (m := 7) ⟨⟨false, trivial, rfl⟩, ?_⟩).2
    (by decide), fun h ↦ ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    cases y <;> decide
  · exact absurd (lowScope_iff.1 h true trivial).2 (by decide)

/-! ### *Through* and exceptives (§3.4, §4.6) -/

/-- (83): *through `b`*, relative to a superpath `p'` and a domain restriction `C`: the path ends
at `b`, lies within `p'`, and includes every member of `p'` in `C` from its start to its end. -/
def through (p' : RangePath α) (C : Set α) (b : α) : Set (RangePath α) :=
  {p | p.finish = b ∧ p.carrier ⊆ p'.carrier ∧
    every ({x | x ∈ p' ∧ p.start ≤ x ∧ x ≤ p.finish} ∩ C) p.carrier}

/-- Where the domain restriction leaves nothing of the superpath out, a *through* path is the
stretch of the superpath from its start to its end. -/
theorem carrier_eq_of_mem_through {p p' : RangePath α} {C : Set α} (h : p ∈ through p' C b)
    (hC : p'.carrier ⊆ C) : p.carrier = p'.carrier ∩ Icc p.start p.finish :=
  Subset.antisymm (fun x hx ↦ ⟨h.2.1 hx, p.start_le x hx, p.le_finish x hx⟩)
    fun _ hx ↦ h.2.2 ⟨⟨hx.1, hx.2.1, hx.2.2⟩, hC hx.1⟩

-- (84): the exceptive takes its complement out of the domain restriction, and a restrictive
-- exceptive in addition makes the path omit it.
theorem notMem_of_restrictive {S : Set α} {x : α} {p : RangePath α}
    (h : Restrictive every S {x} p.carrier) : x ∉ p :=
  fun hx ↦ h.not_apply fun y hy ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ hx
    · exact h.apply_sdiff ⟨hy, hyx⟩

/-! ### Inclusive and exclusive ranges (§4.7) -/

/-- (90b): an exclusive path contains neither its start nor its end. -/
def Exclusive (p : RangePath α) : Prop := p.start ∉ p ∧ p.finish ∉ p

/-- An exclusive path from `a` to `b` has no members when nothing lies strictly between them, as
*between 9 and 10 people* has none. -/
theorem carrier_eq_empty_of_covBy {p : RangePath α} (hab : a ⋖ b) (hp : p ∈ fromTo a b)
    (he : Exclusive p) : p.carrier = ∅ := by
  obtain ⟨rfl, rfl⟩ := hp
  refine eq_empty_of_forall_notMem fun _ hx ↦ hab.2
    (lt_of_le_of_ne (p.start_le _ hx) fun h ↦ he.1 (h ▸ hx))
    (lt_of_le_of_ne (p.le_finish _ hx) fun h ↦ he.2 (h ▸ hx))

end PartialOrder

end MorzyckiGobeski2026
