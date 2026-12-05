module

public import Linglib.Core.Order.Grade
public import Linglib.Morphology.Exponence.Select
public import Mathlib.Order.Closure
public import Mathlib.Order.Extension.Linear

/-!
# Rules of the Subset Principle

A rule specified for a bundle of features applies in the contexts extending its bundle, so that
where it applies is the principal filter of its bundle. Bundles live in any ordered type: a
privative decomposition of a paradigm is a map into `Finset K`, and of a multidimensional paradigm a
map into a product of such orders. Competition selects on a score strictly monotone in the
specification, such as the number of features, which is the grade of the bundle.

Contiguity and the exclusion of ABA hold under every score, because selection keeps its choice when
the competition shrinks around it. Under inclusion of contexts a Pāṇinian rule set realizes more:
the specification of the rule realized at a context is the greatest specification below it, which
makes selection a kernel operator. A score that counts features also decides between incomparable
specifications, and its selection is then not a kernel operator.

## Main definitions

* `SubsetRule`: a bundle of features with an exponent, applying in the contexts above the bundle.
* `SubsetRule.card`: the number of features of a rule, the grade of its bundle.

## Main results

* `SubsetRule.selectBy_isElsewhereWinner`: selection on a score strictly monotone in the
  specification returns an Elsewhere winner under inclusion of contexts.
* `SubsetRule.isContiguous_realize`: an antihomophonous rule set realizes a contiguous paradigm.
* `SubsetRule.exists_realizes_iff`: a paradigm of finitely many forms is that of a Pāṇinian rule
  set under inclusion of contexts exactly when it has the fibres of a kernel operator on contexts.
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

/-! ### Generable paradigms -/

section Generable

variable [PartialOrder P] {p : P → E}

/-- The paradigm of a Pāṇinian rule set under inclusion of contexts has the fibres of a kernel
operator on contexts, which sends a context to the specification of the rule realized there. -/
theorem exists_closureOperator_of_realizes {v : RuleSet (SubsetRule P E)}
    (hv : v.Antihomophonous) (hco : v.Coherent applySet) (hP : ∀ c, v.IsPaninian applySet c)
    (h : ∀ c, v.Realizes applySet c (p c)) :
    ∃ k : ClosureOperator Pᵒᵈ, ∀ c d, p c = p d ↔ k (.toDual c) = k (.toDual d) := by
  choose r hr hexp using h
  have hle (c : P) (s : SubsetRule P E) (hs : s ∈ v) (hsc : s.features ≤ c) :
      s.features ≤ (r c).features := by
    obtain ⟨w, hw, hws⟩ := RuleSet.exists_isElsewhereWinner_le (key := applySet) hs hsc
    exact (applySet_subset_iff.1 hws).trans (applySet_subset_iff.1 (hP c (hr c) hw))
  have hmem (c : P) : r c ∈ v := (hr c).prop.1
  have hrc (c : P) : (r c).features ≤ c := (hr c).prop.2
  refine ⟨.mk' (fun x ↦ .toDual (r x.ofDual).features)
    (fun x y hxy ↦ hle _ _ (hmem _) ((hrc _).trans hxy)) (fun x ↦ hrc _)
    (fun x ↦ hle _ _ (hmem _) le_rfl), fun c d ↦ ⟨fun hcd ↦ ?_, fun hcd ↦ ?_⟩⟩
  · exact congrArg (fun t ↦ OrderDual.toDual t.features)
      (hv (hmem c) (hmem d) ((hexp c).trans (hcd.trans (hexp d).symm)))
  · have hf : (r c).features = (r d).features := hcd
    rw [← hexp c, ← hexp d]
    exact hco _ (hmem c) _ (hmem d)
      ⟨applySet_subset_iff.2 hf.ge, applySet_subset_iff.2 hf.le⟩

variable [DecidableLE P] {α : Type*} [LinearOrder α] {g : P → α}

open Classical in
/-- A paradigm of finitely many forms with the fibres of a kernel operator on contexts is realized,
under any score strictly monotone in the specification, by the rules that specify each form for the
least context showing it. -/
theorem exists_realize_eq (hg : StrictMono g) (hp : (Set.range p).Finite)
    (k : ClosureOperator Pᵒᵈ) (hk : ∀ c d, p c = p d ↔ k (.toDual c) = k (.toDual d)) :
    ∃ v : RuleSet (SubsetRule P E), v.Antihomophonous ∧ v.Coherent applySet ∧
      (∀ c, v.IsPaninian applySet c) ∧ ∀ c, v.realize (g ∘ features) c = some (p c) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨[], by simp [RuleSet.Antihomophonous, Set.InjOn], by simp [RuleSet.Coherent],
      fun c ↦ isEmptyElim c, fun c ↦ isEmptyElim c⟩
  let κ : P → P := fun c ↦ (k (.toDual c)).ofDual
  have hκ (c d : P) : p c = p d ↔ κ c = κ d :=
    (hk c d).trans ⟨congrArg OrderDual.ofDual, congrArg OrderDual.toDual⟩
  have hκle (c : P) : κ c ≤ c := k.le_closure (.toDual c)
  have hκmono {c d : P} (h : κ d ≤ c) : κ d ≤ κ c := by
    have := k.monotone (OrderDual.toDual_le_toDual.2 h)
    rwa [show k (.toDual (κ d)) = k (.toDual d) from k.idempotent _] at this
  let rule : E → SubsetRule P E := fun e ↦ ⟨κ (Function.invFun p e), e⟩
  have hinv (e : E) (he : e ∈ hp.toFinset.toList) : p (Function.invFun p e) = e :=
    Function.invFun_eq (by simpa using he)
  have hmem (c : P) : rule (p c) ∈ hp.toFinset.toList.map rule :=
    List.mem_map.2 ⟨p c, by simp, rfl⟩
  have hfeat (c : P) : (rule (p c)).features = κ c := (hκ _ _).1 (Function.invFun_eq ⟨c, rfl⟩)
  refine ⟨hp.toFinset.toList.map rule, ?_, ?_, fun c w hw u hu ↦ ?_, fun c ↦ ?_⟩
  · rintro _ hr _ hs h
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 hs
    exact congrArg rule h
  · rintro _ hr _ hs ⟨h₁, h₂⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hs
    have := (hκ _ _).2 ((applySet_subset_iff.1 h₂).antisymm (applySet_subset_iff.1 h₁))
    rwa [hinv e he, hinv e' he'] at this
  · have key (t : SubsetRule P E) (ht : RuleSet.IsElsewhereWinner (hp.toFinset.toList.map rule) applySet c t) :
        t.features = κ c := by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht.prop.1
      refine (hκmono ht.prop.2).antisymm ?_
      have := ht.le_of_le ⟨hmem c, (hfeat c).trans_le (hκle c)⟩
        (applySet_subset_iff.2 ((hκmono ht.prop.2).trans (hfeat c).ge))
      exact (hfeat c).ge.trans (applySet_subset_iff.1 this)
    exact applySet_subset_iff.2 ((key u hu).trans (key w hw).symm).le
  · refine RuleSet.realize_eq_of_forall_le (hmem c) ((hfeat c).trans_le (hκle c))
      (fun s hs hsc ↦ ?_) fun s hs hsc hgs ↦ ?_
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hs
      exact hg.monotone ((hκmono hsc).trans (hfeat c).ge)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
      have hle : κ (Function.invFun p e) ≤ κ c := hκmono hsc
      have : κ (Function.invFun p e) = κ c :=
        hle.eq_of_not_lt fun hlt ↦ (hg hlt).ne (hgs.trans (congrArg g (hfeat c)))
      exact (hinv e he).symm.trans ((hκ _ _).2 this)

omit [DecidableLE P] in
/-- **Generability.** A paradigm of finitely many forms is the paradigm of a Pāṇinian rule set
under inclusion of contexts exactly when it has the fibres of a kernel operator on contexts: each
form has a least context, and the least contexts below a context lie below the least context of its
form. -/
theorem exists_realizes_iff (hp : (Set.range p).Finite) :
    (∃ v : RuleSet (SubsetRule P E), v.Antihomophonous ∧ v.Coherent applySet ∧
        (∀ c, v.IsPaninian applySet c) ∧ ∀ c, v.Realizes applySet c (p c)) ↔
      ∃ k : ClosureOperator Pᵒᵈ, ∀ c d, p c = p d ↔ k (.toDual c) = k (.toDual d) := by
  refine ⟨fun ⟨v, hv, hco, hP, h⟩ ↦ exists_closureOperator_of_realizes hv hco hP h,
    fun ⟨k, hk⟩ ↦ ?_⟩
  classical
  have hlin : StrictMono (toLinearExtension : P → LinearExtension P) := fun a b hab ↦
    lt_of_le_of_ne (toLinearExtension.monotone hab.le) fun h ↦ hab.ne h
  obtain ⟨v, hv, hco, hP, h⟩ := exists_realize_eq hlin hp k hk
  exact ⟨v, hv, hco, hP, fun c ↦ RuleSet.realize_realizes
    (fun _ _ _ _ hlt ↦ hlin (applySet_ssubset_iff.1 hlt)) (h c)⟩

end Generable

/-- The number of features a rule is specified for, the score of the competition in which "only
the rule specified for the greatest number of features applies" ([christopoulos-zompi-2023]'s
(1b), after [halle-1997]). It is the grade of the bundle: `Finset.card` over one dimension, and over
several the sum across them. -/
abbrev card [Preorder P] [GradeOrder ℕ P] : SubsetRule P E → ℕ := grade ℕ ∘ features

end SubsetRule

end Morphology
