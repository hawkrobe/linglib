module

public import Linglib.Core.Order.Grade
public import Linglib.Morphology.Exponence.Select

/-!
# Rules of the Subset Principle

A rule specified for a bundle of features applies in the contexts extending its bundle, so that
where it applies is the principal filter of its bundle. Bundles live in any ordered type: a
privative decomposition of a paradigm is a map into `Finset K`, and of a multidimensional paradigm a
map into a product of such orders. Competition selects on a score strictly monotone in the
specification, such as the number of features, which is the grade of the bundle.

## Main definitions

* `SubsetRule`: a bundle of features with an exponent, applying in the contexts above the bundle.
* `SubsetRule.card`: the number of features of a rule, the grade of its bundle.

## Main results

* `SubsetRule.selectBy_isElsewhereWinner`: selection on a score strictly monotone in the
  specification returns an Elsewhere winner under inclusion of contexts.
* `SubsetRule.isContiguous_realize`: an antihomophonous rule set realizes a contiguous paradigm.
* `SubsetRule.forall_realize_eq_iff`: over a meet-semilattice with a least element, a triple
  $x, y, z$ escapes ABA under every antihomophonous rule set without gaps exactly when
  $x \sqcap z \le y$ and $y$ lies below $x$ or $z$, so that $y$ sits on the path from $x$ down to
  $x \sqcap z$ and up to $z$.

## References

* [halle-1997]
* [kiparsky-1973]
* [christopoulos-zompi-2023]
-/

@[expose] public section

namespace Morphology

/-- A rule of exponence specified for `features` in an ordered type: by the Subset Principle
([halle-1997]) it applies in the contexts extending them. -/
structure SubsetRule (P E : Type*) where
  /-- The features the rule is specified for. -/
  features : P
  /-- The exponent inserted. -/
  exponent : E
  deriving DecidableEq

namespace SubsetRule

variable {P E : Type*}

section LE

variable [LE P] {r : SubsetRule P E} {c : P}

instance : ExponenceRule (SubsetRule P E) P E := ⟨exponent, fun r c ↦ r.features ≤ c⟩

@[simp] theorem applies_iff : Applies r c ↔ r.features ≤ c := Iff.rfl

@[simp] theorem rule_exponent : ExponenceRule.exponent r = r.exponent := rfl

instance [DecidableLE P] : DecidableRel (Applies : SubsetRule P E → P → Prop) :=
  fun r c ↦ inferInstanceAs (Decidable (r.features ≤ c))

end LE

section Preorder

variable [Preorder P] {r s : SubsetRule P E}

theorem applySet_eq_Ici (r : SubsetRule P E) : applySet r = Set.Ici r.features := rfl

theorem monotone_applies (r : SubsetRule P E) : Monotone (Applies r) :=
  fun _ _ h hr ↦ le_trans hr h

/-- A rule applies in fewer contexts than another exactly when its specification is higher. -/
theorem applySet_subset_iff : applySet r ⊆ applySet s ↔ s.features ≤ r.features :=
  Set.Ici_subset_Ici

theorem applySet_ssubset_iff : applySet r ⊂ applySet s ↔ s.features < r.features :=
  Set.Ici_ssubset_Ici

variable [DecidableLE P] {α : Type*} [LinearOrder α] {g : P → α}
  {v : RuleSet (SubsetRule P E)} {c : P}

/-- Selection on a score strictly monotone in the specification returns an Elsewhere winner under
inclusion of contexts, so counting features refines the Elsewhere Condition of [kiparsky-1973]. -/
theorem selectBy_isElsewhereWinner (hg : StrictMono g) (h : v.selectBy (g ∘ features) c = some r) :
    v.IsElsewhereWinner applySet c r :=
  RuleSet.selectBy_isElsewhereWinner (fun _ _ _ _ hlt ↦ hg (applySet_ssubset_iff.1 hlt)) h

/-- An antihomophonous rule set realizes a contiguous paradigm along the order of bundles, whatever
the score. -/
theorem isContiguous_realize {f : SubsetRule P E → α} (hv : v.Antihomophonous) :
    IsContiguous (v.realize f) :=
  RuleSet.isContiguous_realize_of_monotone hv fun r _ ↦ monotone_applies r

end Preorder

section SemilatticeInf

variable [SemilatticeInf P] {r : SubsetRule P E} {x y z : P}

/-- A rule applying in `x` and `z` applies in any context above what they share. -/
theorem applies_of_inf_le (hx : Applies r x) (hz : Applies r z) (h : x ⊓ z ≤ y) : Applies r y :=
  (le_inf hx hz).trans h

variable [DecidableLE P] {α : Type*} [LinearOrder α] {f : SubsetRule P E → α}
  {v : RuleSet (SubsetRule P E)}

/-- There is no ABA across `y` when it takes in what `x` and `z` share and lies below `z`, whatever
the score. -/
theorem realize_eq_of_inf_le_of_le (hv : v.Antihomophonous) (hxz : x ⊓ z ≤ y) (hyz : y ≤ z)
    (h : v.realize f x = v.realize f z) : v.realize f x = v.realize f y :=
  (RuleSet.realize_eq_of_applies hv (fun _ _ hx hz ↦ applies_of_inf_le hx hz hxz)
    (fun _ _ hy ↦ le_trans hy hyz) h).symm

theorem realize_ne_of_inf_le_of_le {φ : E} (hv : v.Antihomophonous) (hxz : x ⊓ z ≤ y)
    (hyz : y ≤ z) (hz : v.realize f z = some φ) (hy : v.realize f y ≠ some φ) :
    v.realize f x ≠ some φ :=
  fun hx ↦ hy ((realize_eq_of_inf_le_of_le hv hxz hyz (hx.trans hz.symm)).symm.trans hx)

variable [OrderBot P] {g : P → α}

/-- A rule for `s` beside an elsewhere rule decides on whether the context extends `s`. -/
theorem realize_pair_bot (hg : StrictMono g) {s : P} (hs : ⊥ < s) (a b : E) (c : P) :
    RuleSet.realize [⟨s, a⟩, ⟨⊥, b⟩] (g ∘ features) c = some (if s ≤ c then a else b) := by
  have hlt : (g ∘ features) (⟨⊥, b⟩ : SubsetRule P E) < (g ∘ features) ⟨s, a⟩ := hg hs
  split_ifs with hc
  · refine RuleSet.realize_eq_of_forall_le (r := (⟨s, a⟩ : SubsetRule P E)) (by simp) hc ?_ ?_ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hlt.le⟩
    · exact ⟨fun _ _ ↦ trivial, fun _ h ↦ absurd h hlt.ne⟩
  · refine RuleSet.realize_eq_of_forall_le (r := (⟨⊥, b⟩ : SubsetRule P E))
      (by simp) bot_le ?_ ?_ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨fun h ↦ absurd h hc, fun _ ↦ le_rfl⟩
    · exact ⟨fun h ↦ absurd h hc, fun _ _ ↦ trivial⟩

/-- **The ABA characterization.** Under a score strictly monotone in the specification, a triple
escapes ABA under every antihomophonous rule set without gaps exactly when its middle takes in what
the outer two share and lies below one of them. Failing the first, a rule for `x ⊓ z` beside an
elsewhere rule realizes ABA; failing the second, a rule for `y` itself does, as a rule for the
accusative features does under No Case Containment ([christopoulos-zompi-2023]). -/
theorem forall_realize_eq_iff [Nontrivial E] (hg : StrictMono g) :
    (∀ v : RuleSet (SubsetRule P E), v.Antihomophonous →
        (∀ c, (v.realize (g ∘ features) c).isSome) →
        v.realize (g ∘ features) x = v.realize (g ∘ features) z →
          v.realize (g ∘ features) x = v.realize (g ∘ features) y) ↔
      x ⊓ z ≤ y ∧ (y ≤ x ∨ y ≤ z) := by
  refine ⟨fun h ↦ ?_, fun ⟨hxz, hy⟩ v hv _ he ↦ hy.elim (fun hyx ↦ ?_) fun hyz ↦
    realize_eq_of_inf_le_of_le hv hxz hyz he⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne E
    have key (s : P) (hs : ⊥ < s) (hxz : s ≤ x ↔ s ≤ z) : s ≤ x ↔ s ≤ y := by
      have hanti : RuleSet.Antihomophonous ([⟨s, a⟩, ⟨⊥, b⟩] : RuleSet (SubsetRule P E)) := by
        simp [RuleSet.Antihomophonous, Set.InjOn, hab, hab.symm]
      have := h _ hanti (fun c ↦ by rw [realize_pair_bot hg hs]; rfl)
        (by simp only [realize_pair_bot hg hs, hxz])
      simp only [realize_pair_bot hg hs, Option.some.injEq] at this
      split_ifs at this <;> simp_all
    refine ⟨by_contra fun hn ↦ ?_, by_contra fun hn ↦ ?_⟩
    · exact hn ((key _ (bot_lt_iff_ne_bot.2 fun h0 : x ⊓ z = ⊥ ↦ hn (h0 ▸ bot_le))
        (iff_of_true inf_le_left inf_le_right)).1 inf_le_left)
    · obtain ⟨hyx, hyz⟩ := not_or.1 hn
      exact hyx ((key y (bot_lt_iff_ne_bot.2 fun h0 : y = ⊥ ↦ hyx (h0 ▸ bot_le))
        (iff_of_false hyx hyz)).2 le_rfl)
  · exact he.trans (realize_eq_of_inf_le_of_le hv (inf_comm x z ▸ hxz) hyx he.symm)

end SemilatticeInf

/-- The number of features a rule is specified for, the score of the competition in which "only
the rule specified for the greatest number of features applies" ([christopoulos-zompi-2023]'s
(1b), after [halle-1997]). It is the grade of the bundle: `Finset.card` over one dimension, and over
several the sum across them. -/
abbrev card [Preorder P] [GradeOrder ℕ P] : SubsetRule P E → ℕ := grade ℕ ∘ features

end SubsetRule

end Morphology
