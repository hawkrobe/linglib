module

public import Linglib.Phonology.Prosody.Hierarchy

/-!
# Metrical feet

The canonical metrical foot is a flat, headed constituent over syllable positions: a non-empty,
ordered sequence of syllables with one distinguished `head`, the stressed daughter. Headedness
(trochaic or iambic) and binarity are derived from the structure, not stored, and
[a binary foot is a trochee or an iamb](##Prosody.Foot.IsBinary.eq_trochee_or_eq_iamb). The
moraic versus syllabic split is a reading of syllable duration, a weight function. A foot's
prosodic tree [is a well-formed foot](##Prosody.Foot.isFoot_toProsTree) whose σ-leaves carry
[the foot's head flags](##Prosody.Foot.headFlags_toProsTree).

## Main definitions

* `IsFoot` — a well-formed foot on the prosodic tree, an `f`-node over a non-empty list of
  σ-leaves.
* `Foot` — a headed constituent over syllable positions (`head : Fin _`, so non-empty).
* `Foot.IsTrochaic` / `IsIambic` / `IsBinary` — derived shape predicates.
* `Foot.moraCount` — mora count under a weight reading (the quantity axis).
* `Foot.toProsTree` / `Foot.headFlags` — re-representations that preserve the head (the prosodic
  tree and its head-flag row).
* `Footing` — the flat metrical parse of a string of syllables into feet and strays.
* `Footing.footOffsets` — each foot's left-edge position, what the alignment constraints count.

## References

* [selkirk-1980]
* [nespor-vogel-1986]
* [hayes-1995]
* [kager-1999]
* [kager-2007]
* [ito-mester-2003]
* [martinez-paricio-kager-2015]
* [lamont-2022c]
-/

@[expose] public section

namespace Prosody

/-! ### The well-formed foot -/

/-- A well-formed foot is a licensed tree rooted in an `f`-node, so an `f`-node dominating a
non-empty list of syllables and feet, the inviolable Layeredness and σ-Headedness core
([selkirk-1980]; [hayes-1995]). A foot under a foot is the internally layered foot of
[martinez-paricio-kager-2015]; foot binarity and Nonrecursivity are violable and not part of
it. -/
abbrev IsFoot {M : Type*} : RoseTree (Constituent Level M) → Prop := IsConstituent .ft

/-- A daughter of a foot that is not itself a foot is a syllable. -/
theorem IsFoot.syl_leaf {M : Type*} {t c : RoseTree (Constituent Level M)} (h : IsFoot t)
    (hc : c ∈ t.children) (hn : c.value.level ≠ .ft) :
    c.value.level = .syl ∧ c.children = [] := by
  rcases t with ⟨a, cs⟩
  obtain ⟨hft, hl⟩ := h
  have hR := (RoseTree.licensed_node_iff.mp hl).1
  rw [Constituent.Licenses, show a.level = .ft from hft] at hR
  have hle : c.value.level ≤ .ft :=
    hR.2 _ (List.mem_map.2 ⟨c.value, List.mem_map_of_mem hc, rfl⟩)
  have hsyl : c.value.level = .syl := by
    cases hlv : c.value.level <;>
      first | rfl | exact absurd hlv hn | exact absurd (hlv ▸ hle) (by decide)
  refine ⟨hsyl, ?_⟩
  rcases c with ⟨cl, ccs⟩
  have hc' := (RoseTree.licensed_node_iff.mp (hl.of_mem hc)).1
  rw [Constituent.Licenses, show cl.level = .syl from hsyl] at hc'
  simpa [Level.Licenses] using hc'

/-! ### The canonical foot -/

/-- The canonical metrical foot ([selkirk-1980]; [hayes-1995]; [kager-1999]) is a non-empty,
    ordered sequence of syllable positions with one distinguished `head`, the stressed
    daughter. The `Fin` index forces non-emptiness by construction.
    The inventory and headedness are derived below, not stored. -/
structure Foot (S : Type*) where
  /-- The dominated syllable positions, left to right. -/
  syllables : List S
  /-- The distinguished (stressed) daughter; the `Fin` index forces non-emptiness. -/
  head      : Fin syllables.length
  deriving DecidableEq, Repr

namespace Foot
variable {S : Type*}

/-- The number of dominated syllables. -/
def length (f : Foot S) : ℕ := f.syllables.length

/-- A monosyllabic foot `(σ́)`. -/
def monosyllable (a : S) : Foot S := ⟨[a], 0⟩
/-- A head-initial disyllable `(σ́σ)` — trochaic. -/
def trochee (a b : S) : Foot S := ⟨[a, b], 0⟩
/-- A head-final disyllable `(σσ́)` — iambic. -/
def iamb (a b : S) : Foot S := ⟨[a, b], 1⟩

/-! ### Derived shape predicates -/

/-- Head-initial (trochaic). -/
def IsTrochaic (f : Foot S) : Prop := f.head.val = 0
/-- Head-final (iambic). -/
def IsIambic (f : Foot S) : Prop := f.head.val + 1 = f.syllables.length
/-- A binary (disyllabic) foot. -/
def IsBinary (f : Foot S) : Prop := f.syllables.length = 2
instance (f : Foot S) : Decidable f.IsTrochaic := by unfold IsTrochaic; infer_instance
instance (f : Foot S) : Decidable f.IsIambic := by unfold IsIambic; infer_instance
instance (f : Foot S) : Decidable f.IsBinary := by unfold IsBinary; infer_instance
theorem not_trochaic_and_iambic (f : Foot S) (h : 1 < f.syllables.length) :
    ¬ (f.IsTrochaic ∧ f.IsIambic) := by
  rintro ⟨ht, hi⟩
  unfold IsTrochaic at ht; unfold IsIambic at hi; omega

/-! ### Quantity -/

/-- Mora count under a weight reading `w` — the quantity axis the moraic/syllabic
    split parameterizes (`FtBin`-by-μ). -/
def moraCount (w : S → ℕ) (f : Foot S) : ℕ := (f.syllables.map w).sum

/-! ### Trochees and iambs -/

section Shapes

variable {a b : S}

@[simp] theorem isTrochaic_trochee : (trochee a b).IsTrochaic := rfl
@[simp] theorem not_isIambic_trochee : ¬ (trochee a b).IsIambic := by
  simp [IsIambic, trochee]
@[simp] theorem isIambic_iamb : (iamb a b).IsIambic := rfl
@[simp] theorem not_isTrochaic_iamb : ¬ (iamb a b).IsTrochaic := by
  simp [IsTrochaic, iamb]
@[simp] theorem isBinary_trochee : (trochee a b).IsBinary := rfl
@[simp] theorem isBinary_iamb : (iamb a b).IsBinary := rfl

/-- A binary foot is a trochee or an iamb. -/
theorem IsBinary.eq_trochee_or_eq_iamb {f : Foot S} (hf : f.IsBinary) :
    ∃ a b, f = trochee a b ∨ f = iamb a b := by
  obtain ⟨syls, head⟩ := f
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hf
  obtain ⟨_ | _ | i, hi⟩ := head
  · exact ⟨a, b, .inl rfl⟩
  · exact ⟨a, b, .inr rfl⟩
  · simp only [List.length_cons, List.length_nil] at hi; omega

end Shapes

/-! ### Re-representations (preserving the head) -/

/-- As a metrical tree ([selkirk-1980]; [ito-mester-2003]) a foot is an `f` node over σ
    leaves, the head σ marked strong. The `f` node itself is marked strong when the foot heads
    its ω (the `isHead` argument, set by the caller building the word tree). -/
def toProsTree (w : S → Syllable.Weight) (f : Foot S) (isHead : Bool := false) : MetricalTree :=
  .node ⟨.ft, 0, isHead⟩ ((List.finRange f.syllables.length).map (fun i =>
    .node ⟨.syl, w (f.syllables.get i), decide (i = f.head)⟩ []))

/-- The σ-leaves' **head flags** are `true` at the head σ and `false` elsewhere ([hayes-1995]). -/
def headFlags (f : Foot S) : List Bool :=
  (List.finRange f.syllables.length).map (fun i => decide (i = f.head))

/-- The σ-leaves' head flags read off a tree. -/
def childHeadFlags : MetricalTree → List Bool
  | .node _ cs => cs.map (fun | .node a _ => a.isHead)

/-- The two re-representations carry the **same head profile**, since the prosodic tree's σ-leaf
    head flags are exactly `headFlags f`, so both recover the foot's head. -/
theorem headFlags_toProsTree (w : S → Syllable.Weight) (f : Foot S) :
    childHeadFlags (toProsTree w f) = headFlags f := by
  simp [childHeadFlags, toProsTree, headFlags, List.map_map, Function.comp, Constituent.isHead]

/-- A `Foot` record's prosodic-tree re-representation is always a well-formed foot tree, since
    `toProsTree` lands in the depth-1 f/σ band that `IsFoot` carves out. With `headFlags_toProsTree`
    (head-preservation) this is the load-bearing half of the `Foot S ≃ {t // IsFoot t}`
    embedding that bridges footing-on-`Foot` to OT-on-`Tree`. -/
theorem isFoot_toProsTree (w : S → Syllable.Weight) (f : Foot S) :
    IsFoot (f.toProsTree w) := by
  have hpos : 0 < f.syllables.length := f.head.pos
  refine ⟨rfl, RoseTree.licensed_node_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
  · simpa [List.finRange_eq_nil_iff] using hpos.ne'
  · simp only [List.map_map, List.forall_mem_map]
    exact fun _ _ ↦ show Level.syl ≤ Level.ft by decide
  · simp [Constituent.Licenses, Level.Licenses]

end Foot

/-! ### Footings
[lamont-2022c] [kager-2007]

A **footing**: a flat parse into feet and stray (unfooted) syllables, no designated head
([lamont-2022c]); the σ-type `S` carries quantity (`Unit` insensitive, `Syllable.Weight` not).
A prosodic word ω (an `IsWord` tree, `Prosody/Word.lean`) is the headed refinement of a
footing. -/

/-- A footing is a flat sequence of feet and stray (unfooted) syllables, with no designated head
    ([lamont-2022c]). -/
abbrev Footing (S : Type*) := List (Foot S ⊕ S)

namespace Footing
variable {S : Type*} (fc : Footing S)

/-- The feet, left to right. -/
def feet : List (Foot S) := fc.filterMap Sum.getLeft?

/-- The total number of syllables, footed and stray. -/
def size : Nat := (fc.map (Sum.elim Foot.length (fun _ => 1))).sum

/-! ### Foot positions and quantity

The structural readings the metrical alignment and binarity constraints count
([kager-2007]): ALL-FT-LEFT is `footOffsets.sum`, ALL-FT-RIGHT the same on the reversed
footing, and PARSE-SYL the number of unfooted syllables. ALL-FT here is gradient, a violation
for each syllable between a foot and the edge ([mccarthy-prince-1993b]); a categorical version,
one for each foot off the edge, is a different constraint. Foot binarity is read off
`feet.map (·.moraCount w)`: fewer than two morae for a degenerate foot, other than two for
binarity in both directions. -/

/-- The left-edge position of each foot, in syllables from the left edge of the footing. -/
def footOffsets : List ℕ :=
  (fc.foldl (fun (acc : List ℕ × ℕ) x =>
    Sum.elim (fun f => (acc.1 ++ [acc.2], acc.2 + f.length)) (fun _ => (acc.1, acc.2 + 1)) x)
    ([], 0)).1

end Footing

/-! ### Worked examples -/

-- The head flags recover the head: a trochee marks position 0, an iamb 1.
example : Foot.headFlags (Foot.trochee 1 1) = [true, false] := by decide
example : Foot.headFlags (Foot.iamb 1 1) = [false, true] := by decide

end Prosody
