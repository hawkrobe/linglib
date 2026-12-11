module

public import Linglib.Core.Order.OrdConnected
public import Linglib.Morphology.Exponence.SubsetRule
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Closure

/-!
# Lexical entries of the Superset Principle

A lexical entry stores a syntactic structure and matches every structure that its stored structure
contains, so that where it matches is the principal ideal of what it stores. Structures live in any
type ordered by containment. Among the matching entries the Elsewhere Condition prefers one that
matches fewer structures, the one with the least unused material; competition selects on a score
strictly antitone in what is stored. An entry is a rule of the Subset Principle over the dual order,
and the two realize alike.

Over a chain of structures, each containing the ones below it, spellout selects the matching entry
that stores the least. Its gaps propagate upward, where the gaps of Elsewhere insertion propagate
downward, and the paradigms it spells out in full from entries with distinct exponents are the
contiguous ones.

## Main definitions

* `SupersetRule`: a stored structure with an exponent, matching the structures it contains.
* `SupersetRule.equivSubsetRule`: an entry as a rule of the Subset Principle over the dual order.
* `SupersetRule.spellout`: over a chain, the exponent of the matching entry that stores the least.
* `SupersetRule.Generable`: a paradigm spelled out in full by entries with distinct exponents.

## Main results

* `SupersetRule.exists_realize_eq`: a paradigm of finitely many forms with the fibres of a closure
  operator on structures is realized by the entries that store, for each form, the greatest
  structure showing it.
* `SupersetRule.isContiguous_iff_generable`: over a finite chain the generable paradigms are the
  contiguous ones.

## Implementation notes

Entries carry no pointers and no condition on the lowest feature of the stored structure.

## References

* [bubnov-2026]
* [caha-2009]
* [dekier-2021]
* [starke-2009]
-/

@[expose] public section

namespace Morphology

/-- A lexical entry storing a structure: by the Superset Principle ([starke-2009]) it matches the
structures that the stored one contains. -/
structure SupersetRule (P E : Type*) where
  /-- The structure the entry stores. -/
  stored : P
  /-- The exponent the entry spells out. -/
  exponent : E
  deriving DecidableEq, Repr

namespace SupersetRule

variable {P E : Type*}

section LE

variable [LE P] {e : SupersetRule P E} {c : P}

instance : ExponenceRule (SupersetRule P E) P E := ⟨exponent, fun e c ↦ c ≤ e.stored⟩

@[simp] theorem applies_iff : Applies e c ↔ c ≤ e.stored := Iff.rfl

@[simp] theorem rule_exponent : ExponenceRule.exponent e = e.exponent := rfl

instance [DecidableLE P] : DecidableRel (Applies : SupersetRule P E → P → Prop) :=
  fun e c ↦ inferInstanceAs (Decidable (c ≤ e.stored))

/-- An entry as a rule of the Subset Principle over the dual order, specified for what it
stores. -/
@[simps] def equivSubsetRule : SupersetRule P E ≃ SubsetRule Pᵒᵈ E where
  toFun e := ⟨.toDual e.stored, e.exponent⟩
  invFun r := ⟨r.features.ofDual, r.exponent⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableLE P] {α : Type*} [LinearOrder α]

/-- Rules of the Subset Principle over the dual order realize as the entries they are. -/
theorem realize_map_symm (v : RuleSet (SubsetRule Pᵒᵈ E)) (f : SupersetRule P E → α) (c : P) :
    RuleSet.realize (v.map equivSubsetRule.symm) f c =
      v.realize (f ∘ equivSubsetRule.symm) (.toDual c) := by
  refine (congrArg (Option.map _) <| RuleSet.selectBy_map (g := equivSubsetRule.symm)
    (f := f ∘ equivSubsetRule.symm) (f' := f) (c := OrderDual.toDual c) (c' := c)
    (fun _ _ ↦ Iff.rfl) fun _ _ _ _ ↦ Iff.rfl).trans ?_
  rw [Option.map_map]
  rfl

end LE

section Preorder

variable [Preorder P] {e e' : SupersetRule P E}

theorem applySet_eq_Iic (e : SupersetRule P E) : applySet e = Set.Iic e.stored := rfl

theorem antitone_applies (e : SupersetRule P E) : Antitone (Applies e) :=
  fun _ _ h he ↦ le_trans h he

/-- An entry matches fewer structures than another exactly when it stores less. -/
theorem applySet_subset_iff : applySet e ⊆ applySet e' ↔ e.stored ≤ e'.stored :=
  Set.Iic_subset_Iic

theorem applySet_ssubset_iff : applySet e ⊂ applySet e' ↔ e.stored < e'.stored :=
  Set.Iic_ssubset_Iic

variable [DecidableLE P] {α : Type*} [LinearOrder α] {g : P → α} {f : SupersetRule P E → α}
  {v : RuleSet (SupersetRule P E)} {c c' : P}

/-- Selection on a score strictly antitone in what is stored returns an Elsewhere winner under
inclusion of the structures matched, the Elsewhere Condition of [caha-2009]. -/
theorem selectBy_isElsewhereWinner (hg : StrictAnti g) (h : v.selectBy (g ∘ stored) c = some e) :
    v.IsElsewhereWinner applySet c e :=
  RuleSet.selectBy_isElsewhereWinner (fun _ _ _ _ hlt ↦ hg (applySet_ssubset_iff.1 hlt)) h

/-- A lexicon of entries with distinct exponents realizes a contiguous paradigm along the order of
structures, whatever the score. -/
theorem isContiguous_realize (hv : v.Antihomophonous) : IsContiguous (v.realize f) :=
  RuleSet.isContiguous_realize_of_antitone hv fun e _ ↦ antitone_applies e

/-- Gaps propagate upward, since an entry matching a structure matches the ones it contains,
[dekier-2021]'s paradigm-gap monotonicity for indefinites. -/
theorem realize_eq_none_of_le (h : v.realize f c = none) (hc : c ≤ c') : v.realize f c' = none :=
  Option.map_eq_none_iff.mpr <| RuleSet.selectMinimal_eq_none_of_applies
    (fun _ _ hs ↦ le_trans hc hs) (Option.map_eq_none_iff.mp h)

end Preorder

/-! ### Generable paradigms -/

section Generable

variable [PartialOrder P] [DecidableLE P] {α : Type*} [LinearOrder α] {g : P → α} {p : P → E}

/-- A paradigm of finitely many forms with the fibres of a closure operator on structures is
realized, under any score strictly antitone in what is stored, by the entries that store for each
form the greatest structure showing it. -/
theorem exists_realize_eq (hg : StrictAnti g) (hp : (Set.range p).Finite)
    (k : ClosureOperator P) (hk : ∀ c d, p c = p d ↔ k c = k d) :
    ∃ v : RuleSet (SupersetRule P E), v.Antihomophonous ∧
      ∀ c, v.realize (g ∘ stored) c = some (p c) := by
  obtain ⟨v, hv, -, -, h⟩ := SubsetRule.exists_realize_eq (P := Pᵒᵈ) (p := p ∘ OrderDual.ofDual)
    (g := g ∘ OrderDual.ofDual) (fun _ _ hab ↦ hg hab)
    ((OrderDual.ofDual.surjective.range_comp p).symm ▸ hp) (OrderHom.dual k.toOrderHom)
    (fun c ↦ k.le_closure c.ofDual) (fun c ↦ congrArg OrderDual.toDual (k.idempotent c.ofDual))
    fun c d ↦ (hk c.ofDual d.ofDual).trans
      ⟨congrArg OrderDual.toDual, congrArg OrderDual.ofDual⟩
  exact ⟨v.map equivSubsetRule.symm, hv.map fun _ ↦ rfl, fun c ↦
    (realize_map_symm v _ c).trans (h (.toDual c))⟩

end Generable

/-! ### Spellout over a chain -/

section LinearOrder

variable [LinearOrder P] {v : RuleSet (SupersetRule P E)} {e : SupersetRule P E} {c c' : P} {φ : E}

/-- Over a chain of structures, spellout realizes at each structure the exponent of the matching
entry storing the least, the first listed on ties, and `none` where no entry matches. -/
abbrev spellout (v : RuleSet (SupersetRule P E)) : P → Option E :=
  v.realize (OrderDual.toDual ∘ stored)

theorem spellout_eq_of_le_stored (h : v.selectBy (OrderDual.toDual ∘ stored) c = some e)
    (hc : c ≤ c') (he : c' ≤ e.stored) : spellout v c' = spellout v c :=
  congrArg (Option.map _) <|
    (RuleSet.selectBy_eq_some_of_applies (fun _ _ hs ↦ le_trans hc hs) h he).trans h.symm

/-- The loss of entries extends a form downward only. If a lexicon of entries with distinct
exponents spells out a form at a structure and, after losing entries, still spells it out at a
larger one, it spelled it out there before ([bubnov-2026]). -/
theorem spellout_eq_some_of_filter_of_le (hv : v.Antihomophonous) {q : SupersetRule P E → Bool}
    (h : spellout v c = some φ) (h' : spellout (v.filter q) c' = some φ) (hc : c ≤ c') :
    spellout v c' = some φ := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e', he', hφ⟩ := Option.map_eq_some_iff.mp h'
  obtain rfl := hv (List.mem_filter.mp (RuleSet.selectMinimal_mem he')).1
    (RuleSet.selectMinimal_mem he) hφ
  rw [spellout_eq_of_le_stored he hc (RuleSet.selectMinimal_applies he'), h]

/-- A paradigm is *generable* when some lexicon of entries with distinct exponents spells it out in
full. -/
def Generable (p : P → E) : Prop :=
  ∃ v : RuleSet (SupersetRule P E), v.Antihomophonous ∧ ∀ c, spellout v c = some (p c)

/-- Over a finite chain of structures, a paradigm is spelled out in full by a lexicon of entries
with distinct exponents exactly when it is contiguous ([caha-2009]). -/
theorem isContiguous_iff_generable [Finite P] (p : P → E) : IsContiguous p ↔ Generable p := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, hv, h⟩ ↦ (isContiguous_comp_iff (Option.some_injective E)).1 <|
    (funext h : _ = some ∘ p) ▸ isContiguous_realize hv⟩
  obtain ⟨k, hk⟩ := hp.exists_closureOperator
  exact exists_realize_eq (fun _ _ h ↦ OrderDual.toDual_lt_toDual.2 h) (Set.finite_range p) k hk

instance [Fintype P] [DecidableEq E] : DecidablePred (Generable : (P → E) → Prop) :=
  fun p ↦ decidable_of_iff _ (isContiguous_iff_generable p)

end LinearOrder

end SupersetRule

end Morphology
