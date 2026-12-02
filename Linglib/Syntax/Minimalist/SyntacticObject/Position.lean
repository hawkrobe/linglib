/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Positions
public import Mathlib.Order.Atoms
public import Linglib.Syntax.Command.Closeness
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.Projection.GornAddress
public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Positions of planar syntactic objects

The positions of a planar syntactic object, the paths to its vertices, form a rooted tree
(`RoseTree.Positions`). Each carries a term, the object at that address. A term at several
positions has copies there, and those positions are its chain; nothing marks a copy, so a moved
term is the same object at both places. Which daughter heads a position is not part of the object
but of a head function (`SyntacticObject/Projection.lean`).

## Main definitions

* `PlanarSyntacticObject.planarTermAt`, `PlanarSyntacticObject.termAt`: the planar object and the
  term at a position.
* `PlanarSyntacticObject.chain`: the positions holding one term, its copies.
* `PlanarSyntacticObject.IsLowerCopy`, `PlanarSyntacticObject.IsSilent`,
  `PlanarSyntacticObject.pronounced`: under a relation on positions, a copy another copy is
  asymmetrically related to, what lies in one, and the leaves outside all of them.
* `PlanarSyntacticObject.above`: the generators above a position, its closeness key.

## Main statements

* `PlanarSyntacticObject.isLowerCopy_commands_of_chain`: under command bounded by a set of
  positions, a copy whose mother is no boundary commands the copies inside its mother's sister.
* `PlanarSyntacticObject.isBranching_of_not_isMax`: a position that is not a leaf branches.
* `PlanarSyntacticObject.above_branching_lt_iff`: closeness under the branching positions is
  asymmetric c-command.

## Implementation notes

* The relation that orders the copies of a term is a parameter. Under c-command a head adjoined to
  a head does not command the position it left; it does under command bounded by categories,
  where the upper segment of the host is no boundary. A copy inside a moved remnant, which no
  copy of its term commands, is no lower copy under either.
* Two sisters that are the same term c-command each other, so neither is a lower copy.

## References

* [collins-stabler-2016]
-/

@[expose] public section

namespace Minimalist

open RoseTree SyntacticObject PhraseStructure

variable {α : Type}

/-! ### Terms at positions -/

namespace PlanarSyntacticObject

open RoseTree SyntacticObject

variable {t : PlanarSyntacticObject α} {p : t.toRoseTree.Positions}
    {y : SyntacticObject α}

theorem isSome_subAt? (p : t.toRoseTree.Positions) : (t.subAt? p.val.toList).isSome := by
  have h := p.getElem?_eq
  rw [getElem?_toRoseTree] at h
  cases hs : t.subAt? p.val.toList with
  | none => rw [hs] at h; cases h
  | some x => rfl

variable (t) in
/-- The planar object at a position, with the order of daughters it has in `t`. -/
def planarTermAt (p : t.toRoseTree.Positions) : PlanarSyntacticObject α :=
  (t.subAt? p.val.toList).get (isSome_subAt? p)

/-- The subtree at a position is the tree of the planar object there. -/
@[simp] theorem toRoseTree_planarTermAt : (t.planarTermAt p).toRoseTree = p.subtree := by
  have h := p.getElem?_eq
  rw [getElem?_toRoseTree, ← Option.some_get (isSome_subAt? p), Option.map_some] at h
  exact Option.some.inj h

variable (t) in
/-- The term of `t` at a position. -/
def termAt (p : t.toRoseTree.Positions) : SyntacticObject α :=
  (t.planarTermAt p).toSyntacticObject

@[simp] theorem toSyntacticObject_planarTermAt :
    (t.planarTermAt p).toSyntacticObject = t.termAt p := rfl

theorem length_children_subtree (hp : ¬ IsMax p) : p.subtree.children.length = 2 := by
  rw [Positions.isMax_iff] at hp
  have h := length_children_toRoseTree (t.planarTermAt p)
  rw [toRoseTree_planarTermAt] at h
  exact h.resolve_left (by simpa using hp)

/-- A position that is not a leaf branches. -/
theorem isBranching_of_not_isMax (hp : ¬ IsMax p) : IsBranching p :=
  (isBranching_iff_mem_branching p).2 ⟨_, p.getElem?_eq, (length_children_subtree hp).ge⟩


variable {a : t.toRoseTree.Positions} {x : SyntacticObject α}

theorem parent_mem_branching (ha : a ≠ ⊥) : a.val.parent ∈ t.toRoseTree.branching := by
  have hc : a.subtree ∈ (Order.pred a).subtree.children :=
    Positions.mem_children_subtree.2
      ⟨a, Order.pred_covBy_of_not_isMin (by simpa [isMin_iff_eq_bot] using ha), rfl⟩
  have hso := length_children_toRoseTree (t.planarTermAt (Order.pred a))
  rw [toRoseTree_planarTermAt] at hso
  refine mem_positionsWhere.2 ⟨_, (Order.pred a).getElem?_eq, ?_⟩
  generalize (Order.pred a).subtree = s at hc hso
  obtain ⟨v, cs⟩ := s
  rcases hso with h0 | h2 <;>
    grind [arity, List.length_eq_zero_iff, children_node]

/-! ### Daughters -/

variable {c d e q q' : t.toRoseTree.Positions}

theorem eq_or_eq_of_covBy (hc : a ⋖ c) (hd : a ⋖ d) (hcd : c ≠ d) (he : a ⋖ e) : e = c ∨ e = d := by
  have hlen := length_children_subtree (not_isMax_of_lt hc.lt)
  have hlt : ∀ (r : t.toRoseTree.Positions) (m : ℕ), r.val = a.val * .of m → m < 2 := by
    intro r m hm
    have hr := r.2
    rw [hm] at hr
    obtain ⟨s, hs, hms⟩ := mem_validPaths_append_singleton_iff.1 hr
    rw [a.getElem?_eq, Option.some.injEq] at hs
    exact hlen ▸ hs ▸ hms
  obtain ⟨i, hi⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hc)
  obtain ⟨j, hj⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hd)
  obtain ⟨k, hk⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 he)
  have := hlt c i hi
  have := hlt d j hj
  have := hlt e k hk
  have hij : i ≠ j := fun h ↦ hcd (Subtype.ext (by rw [hi, hj, h]))
  rcases (by omega : k = i ∨ k = j) with rfl | rfl
  · exact .inl (Subtype.ext (hk.trans hi.symm))
  · exact .inr (Subtype.ext (hk.trans hj.symm))

theorem cCommands_of_covBy (hc : a ⋖ c) (hq : a < q) (hcq : ¬ c ≤ q) : t.toRoseTree.CCommands c q :=
    by
  have hpar : c.val.parent = a.val := by rw [← Positions.pred_val, Order.pred_eq_of_covBy hc]
  exact (commands_iff_lt_of_covBy (Positions.covBy_iff.1 hc)
    (hpar ▸ parent_mem_branching (ne_bot_of_gt hc.lt))).2 ⟨hq, hcq⟩

theorem not_cCommands_of_covBy (hc : a ⋖ c) (hd : a ⋖ d) (hcd : c ≠ d) (hcq : c < q)
    (hdq' : d ≤ q') : ¬ t.toRoseTree.CCommands q q' :=
  not_commands_of_covBy_of_lt (Positions.covBy_iff.1 hd)
    ((isBranching_iff_mem_branching c).1 (isBranching_of_not_isMax (not_isMax_of_lt hcq)))
    (Subtype.coe_lt_coe.2 hc.lt)
    (fun h ↦ hcd (IsForestOrder.eq_of_covBy_of_le hc hd le_rfl (Subtype.coe_le_coe.1 h)))
    (Subtype.coe_lt_coe.2 hcq) (Subtype.coe_le_coe.2 hdq')

/-! ### Copies -/

section Copies

variable {a b c : t.toRoseTree.Positions}

variable (t) in
/-- The chains of a planar object: two positions are in one chain when the same term is at both,
so the positions of a chain are the copies of that term. -/
def chain : Setoid t.toRoseTree.Positions := Setoid.ker t.termAt

theorem chain_iff : t.chain a b ↔ t.termAt a = t.termAt b := Iff.rfl

instance [DecidableEq α] : DecidableRel t.chain := fun a b ↦
  inferInstanceAs (Decidable (t.termAt a = t.termAt b))

/-! ### Lower copies -/

variable {d p q : t.toRoseTree.Positions}
  {R : t.toRoseTree.Positions → t.toRoseTree.Positions → Prop}

variable (t) in
/-- A position holds a lower copy under a relation `R` on positions, c-command or another command
relation, when another position of its chain is `R`-related to it and not conversely. -/
def IsLowerCopy (R : t.toRoseTree.Positions → t.toRoseTree.Positions → Prop)
    (p : t.toRoseTree.Positions) : Prop :=
  ∃ q, t.chain q p ∧ R q p ∧ ¬ R p q

instance [DecidableEq α] [DecidableRel R] : DecidablePred (t.IsLowerCopy R) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

/-- A term at one position only has no lower copy. -/
theorem not_isLowerCopy_of_forall_chain (h : ∀ q, t.chain q p → q = p) :
    ¬ t.IsLowerCopy R p := by
  rintro ⟨q, hq, hqp, hpq⟩
  obtain rfl := h q hq
  exact hpq hqp

/-- Where command is bounded by a set `S` of positions, a copy whose mother is no boundary commands
the copies properly inside its mother's sister, a boundary, so those are lower copies. A head
adjoined to a head commands its lower copy in this way when command is bounded by categories, the
upper segment of the head it adjoins to being no boundary. -/
theorem isLowerCopy_commands_of_chain {S : Set t.toRoseTree.Positions}
    {g m : t.toRoseTree.Positions} (hm : g ⋖ m) (hd : g ⋖ d) (hmd : m ≠ d) (hc : m ⋖ c)
    (hmS : m ∉ S) (hdS : d ∈ S) (h : t.chain c p) (hdp : d < p) :
    t.IsLowerCopy (Commands S) p := by
  have hdc : ¬ d ≤ c := fun hle ↦
    (IsForestOrder.le_total_of_le_of_le hle hc.le).elim (CovBy.not_le_of_ne hd hm hmd.symm)
      (CovBy.not_le_of_ne hm hd hmd)
  have hcp : ¬ c ≤ p := fun hle ↦
    (IsForestOrder.le_total_of_le_of_le hle hdp.le).elim
      (fun hcd ↦ CovBy.not_le_of_ne hm hd hmd (hc.le.trans hcd)) hdc
  refine ⟨c, h, ⟨fun x hx hxc ↦ ?_, hcp, fun hpc ↦ hdc (hdp.le.trans hpc)⟩,
    fun h' ↦ hdc (h'.command hdS hdp)⟩
  have hxm : x ≤ m := IsForestOrder.le_of_lt_of_covBy hc hxc
  have hxg : x ≤ g :=
    IsForestOrder.le_of_lt_of_covBy hm (lt_of_le_of_ne hxm fun e ↦ hmS (e ▸ hx))
  exact hxg.trans (hd.le.trans hdp.le)

/-! ### Silence -/

variable (t) in
/-- A position is silent under `R` when it is a lower copy or inside one. -/
def IsSilent (R : t.toRoseTree.Positions → t.toRoseTree.Positions → Prop)
    (p : t.toRoseTree.Positions) : Prop :=
  ∃ q ≤ p, t.IsLowerCopy R q

instance [DecidableEq α] [DecidableRel R] : DecidablePred (t.IsSilent R) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

theorem IsLowerCopy.isSilent (h : t.IsLowerCopy R p) : t.IsSilent R p := ⟨p, le_rfl, h⟩

/-- What is inside a silent position is silent. -/
theorem IsSilent.mono (h : t.IsSilent R p) (hpq : p ≤ q) : t.IsSilent R q :=
  let ⟨r, hr, hl⟩ := h; ⟨r, hr.trans hpq, hl⟩

variable (t) in
/-- The pronounced positions of a planar object under `R`: its leaves outside every lower copy. -/
def pronounced (R : t.toRoseTree.Positions → t.toRoseTree.Positions → Prop) :
    Set t.toRoseTree.Positions :=
  {p | IsMax p ∧ ¬ t.IsSilent R p}

instance [DecidableEq α] [DecidableRel R] : DecidablePred (· ∈ t.pronounced R) := fun p ↦
  decidable_of_iff (p.subtree.children.length = 0 ∧ ¬ t.IsSilent R p)
    (and_congr (List.length_eq_zero_iff.trans Positions.isMax_iff.symm) Iff.rfl)

/-- With no term at two positions every leaf is pronounced. -/
theorem pronounced_eq_of_injective (h : Function.Injective t.termAt) :
    t.pronounced R = {p | IsMax p} :=
  Set.ext fun _ ↦ and_iff_left fun ⟨_, _, hl⟩ ↦
    not_isLowerCopy_of_forall_chain (fun _ hq ↦ h hq) hl

end Copies

end PlanarSyntacticObject

/-! ### Closeness at positions -/

namespace PlanarSyntacticObject

variable (t : PlanarSyntacticObject α)

/-- The generators in `P` properly dominating a position, the key under which a probe searching the
object compares goals (`PhraseStructure.ancestors`). -/
def above (P : Set GornAddress) [DecidablePred (· ∈ P)] (q : t.toRoseTree.Positions) :
    Finset GornAddress :=
  (Finset.Iio q.val).filter (· ∈ P)

theorem coe_above (P : Set GornAddress) [DecidablePred (· ∈ P)] (q : t.toRoseTree.Positions) :
    (t.above P q : Set GornAddress) = ancestors P q.val := by
  ext x
  simp [above, ancestors, and_comm]

variable {t} {q g : t.toRoseTree.Positions}

/-- Between positions neither of which dominates the other, closeness under the branching
positions is asymmetric c-command. -/
theorem above_branching_lt_iff (h : IncompRel (· ≤ ·) q g) :
    t.above t.toRoseTree.branching q < t.above t.toRoseTree.branching g ↔
      t.toRoseTree.CCommands q g ∧ ¬ t.toRoseTree.CCommands g q := by
  rw [← Finset.coe_ssubset, coe_above, coe_above]
  exact ancestors_ssubset_ancestors_iff_commands h

theorem above_branching_lt_of_cCommands (hqg : t.toRoseTree.CCommands q g)
    (hgq : ¬ t.toRoseTree.CCommands g q) :
    t.above t.toRoseTree.branching q < t.above t.toRoseTree.branching g :=
  (above_branching_lt_iff hqg.2).2 ⟨hqg, hgq⟩

end PlanarSyntacticObject

end Minimalist
