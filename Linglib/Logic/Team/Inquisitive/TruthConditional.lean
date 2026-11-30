module

public import Linglib.Logic.Team.Inquisitive.Semantics

/-!
# Truth-conditional formulas of inquisitive logic

A formula is true at a world when the singleton state of the world supports it, and it is
truth-conditional in a model when its support there is truth at every world of the state, that is,
when its support set is flat. The classical formulas are truth-conditional, and a formula is
truth-conditional exactly when it is equivalent to its classical variant.

## Main definitions

* `Inquisitive.truthSet`: the worlds at which a formula is true.
* `Inquisitive.TruthConditional`: flatness of the support set.

## Main results

* `Inquisitive.truthConditional_of_isClassical`: classical formulas are truth-conditional.
* `Inquisitive.truthConditional_iff_support_cl_eq`: a modal-free formula is truth-conditional
  exactly when it has the support of its classical variant.
* `Inquisitive.not_supClosed_support_inqDisj`: inquisitive disjunction is not union closed.

## References

* [I. Ciardelli, *Inquisitive Logic: Consequence and Inference in the Realm of Questions*
  (2022)][ciardelli-2022]
* [I. Ciardelli, J. Groenendijk and F. Roelofsen, *Inquisitive Semantics*
  (2018)][ciardelli-groenendijk-roelofsen-2018]
-/

@[expose] public section

namespace Inquisitive

variable {W Atom : Type*} [DecidableEq W] (M : Model W Atom) (φ ψ : Formula Atom) (s : Finset W)
  (w : W)

/-! ### Truth-conditional formulas (§3.4) -/

/-- The truth set `|φ|_M` (§3.1) is the set of worlds at which `φ` is true, truth being support
at the singleton state. -/
def truthSet : Set W := {w | {w} ∈ support M φ}

/-- `φ` is **truth-conditional** in `M` when a state supports it iff it is true at each of its
worlds: flatness (`Team.IsFlat`) of the support set. Definitions 2.6.3 and 3.4.1 call a formula
truth-conditional, a statement, when it is truth-conditional in every model. -/
def TruthConditional : Prop := Team.IsFlat (support M φ : Set (Finset W))

theorem truthConditional_atom (p : Atom) : TruthConditional M (.atom p) := Team.isFlat_flat _

theorem truthConditional_bot : TruthConditional M (.bot : Formula Atom) := fun s ↦ by
  simp [Finset.eq_empty_iff_forall_notMem]

theorem truthConditional_nec : TruthConditional M (.nec φ) := Team.isFlat_flat _

theorem truthConditional_ent : TruthConditional M (.ent φ) := Team.isFlat_flat _

variable {M φ ψ}

theorem TruthConditional.mem_support_iff (h : TruthConditional M φ) :
    s ∈ support M φ ↔ ∀ w ∈ s, {w} ∈ support M φ :=
  h s

/-- Two statements that agree at every world have the same support. -/
theorem TruthConditional.support_eq (hφ : TruthConditional M φ) (hψ : TruthConditional M ψ)
    (h : ∀ w, {w} ∈ support M φ ↔ {w} ∈ support M ψ) : support M φ = support M ψ :=
  SetLike.ext fun _ ↦ by
    rw [hφ.mem_support_iff, hψ.mem_support_iff]; exact forall₂_congr fun w _ ↦ h w

theorem TruthConditional.conj (hφ : TruthConditional M φ) (hψ : TruthConditional M ψ) :
    TruthConditional M (.conj φ ψ) := fun s ↦ by
  show s ∈ support M (.conj φ ψ) ↔ ∀ w ∈ s, {w} ∈ support M (.conj φ ψ)
  rw [mem_support_conj, hφ.mem_support_iff, hψ.mem_support_iff]
  simp only [mem_support_conj, forall₂_and]

/-- An implication with a truth-conditional consequent is truth-conditional, whatever its
antecedent (Proposition 3.4.7). -/
theorem TruthConditional.impl (hψ : TruthConditional M ψ) (φ : Formula Atom) :
    TruthConditional M (.impl φ ψ) := fun s ↦ by
  refine ⟨fun h w hw ↦ (support M _).lower (Finset.singleton_subset_iff.2 hw) h,
    fun h ↦ (mem_support_impl M φ ψ s).2 fun t hts hφ ↦ (hψ t).2 fun w hw ↦ ?_⟩
  exact (singleton_mem_support_impl M φ ψ w).1 (h w (hts hw))
    ((support M φ).lower (Finset.singleton_subset_iff.2 hw) hφ)

variable (M φ ψ)

/-- Every negation is truth-conditional (Proposition 3.4.8). -/
theorem truthConditional_neg : TruthConditional M φ.neg := (truthConditional_bot M).impl φ

theorem truthConditional_disj : TruthConditional M (φ.disj ψ) := truthConditional_neg M _

/-- Classical formulas are truth-conditional (Proposition 3.1.8). -/
theorem truthConditional_of_isClassical (h : φ.IsClassical) : TruthConditional M φ := by
  induction φ with
  | atom p => exact truthConditional_atom M p
  | bot => exact truthConditional_bot M
  | conj φ ψ ihφ ihψ => exact (ihφ h.1).conj (ihψ h.2)
  | impl φ ψ _ ihψ => exact (ihψ h.2).impl φ
  | inqDisj φ ψ _ _ => exact h.elim
  | nec φ _ => exact truthConditional_nec M φ
  | ent φ _ => exact truthConditional_ent M φ

/-- `¬¬φ` is supported exactly where `φ` is true at every world, as the classical variant of `φ`
is (Proposition 3.4.9). -/
theorem mem_support_neg_neg : s ∈ support M φ.neg.neg ↔ ∀ w ∈ s, {w} ∈ support M φ := by
  rw [(truthConditional_neg M φ.neg).mem_support_iff]
  simp only [singleton_mem_support_neg, not_not]

theorem truthSet_neg_neg : truthSet M φ.neg.neg = truthSet M φ :=
  Set.ext fun w ↦ (mem_support_neg_neg M φ {w}).trans (by simp [truthSet])

/-- The double negation law holds exactly for statements (Proposition 3.4.10). -/
theorem truthConditional_iff_support_neg_neg :
    TruthConditional M φ ↔ support M φ.neg.neg = support M φ := by
  simp only [TruthConditional, SetLike.ext_iff, mem_support_neg_neg]
  exact forall_congr' fun s ↦ Iff.comm

/-- A modal-free formula and its classical variant are true at the same worlds
(Proposition 3.4.3). -/
theorem truthSet_cl (h : φ.IsModalFree) : truthSet M φ.cl = truthSet M φ := by
  induction φ with
  | atom _ | bot => rfl
  | conj φ ψ ihφ ihψ =>
    ext w; exact and_congr (Set.ext_iff.1 (ihφ h.1) w) (Set.ext_iff.1 (ihψ h.2) w)
  | impl φ ψ ihφ ihψ =>
    ext w
    simp only [truthSet, Set.mem_ofPred_eq, Formula.cl, singleton_mem_support_impl]
    exact imp_congr (Set.ext_iff.1 (ihφ h.1) w) (Set.ext_iff.1 (ihψ h.2) w)
  | inqDisj φ ψ ihφ ihψ =>
    ext w
    simp only [truthSet, Set.mem_ofPred_eq, Formula.cl, singleton_mem_support_disj,
      mem_support_inqDisj]
    exact or_congr (Set.ext_iff.1 (ihφ h.1) w) (Set.ext_iff.1 (ihψ h.2) w)
  | nec _ _ | ent _ _ => exact h.elim

/-- A modal-free formula is truth-conditional iff it is equivalent to its classical variant
(Proposition 3.4.4), so every statement of InqB is equivalent to a classical formula
(Corollary 3.4.5). -/
theorem truthConditional_iff_support_cl_eq (h : φ.IsModalFree) :
    TruthConditional M φ ↔ support M φ.cl = support M φ := by
  refine ⟨fun hφ ↦ (truthConditional_of_isClassical M _ φ.isClassical_cl).support_eq hφ
    fun w ↦ Set.ext_iff.1 (truthSet_cl M φ h) w, fun e ↦ ?_⟩
  rw [TruthConditional, ← e]
  exact truthConditional_of_isClassical M _ φ.isClassical_cl

/-- For a statement `α`, `α → ψ` is supported at `s` iff `ψ` is supported at the `α`-worlds of `s`
(Proposition 2.5.2). -/
theorem mem_support_impl_iff_of_truthConditional [DecidableRel M.val] {α : Formula Atom}
    (hα : TruthConditional M α) :
    s ∈ support M (.impl α ψ) ↔ s.filter (fun w ↦ {w} ∈ support M α) ∈ support M ψ := by
  rw [mem_support_impl]
  refine ⟨fun h ↦ h _ (Finset.filter_subset _ _) ((hα _).2 fun _ hw ↦ (Finset.mem_filter.1 hw).2),
    fun h t hts hαt ↦ (support M ψ).lower ?_ h⟩
  exact fun w hw ↦ Finset.mem_filter.2 ⟨hts hw, (hα t).1 hαt w hw⟩

/-- For a statement `α`, `α → ψ ⩒ χ` and `(α → ψ) ⩒ (α → χ)` have the same support, the split
equivalence (Corollary 3.7.14). -/
theorem support_impl_inqDisj_of_truthConditional {α : Formula Atom} (hα : TruthConditional M α)
    (χ : Formula Atom) :
    support M (.impl α (.inqDisj ψ χ)) = support M (.inqDisj (.impl α ψ) (.impl α χ)) := by
  classical
  exact SetLike.ext fun s ↦ by
    simp only [mem_support_inqDisj, fun θ ↦ mem_support_impl_iff_of_truthConditional M θ s hα]

/-! ### Union closure -/

/-- Inquisitive disjunction breaks union closure. With `p` true only at `w₁` and `q` only at
`w₂`, the singletons support `p \\/ q` but their union supports neither disjunct. -/
theorem not_supClosed_support_inqDisj {p q : Atom} {w₁ w₂ : W}
    (hp₁ : M.val p w₁) (hq₁ : ¬ M.val q w₁) (hp₂ : ¬ M.val p w₂) (hq₂ : M.val q w₂) :
    ¬ SupClosed (support M (.inqDisj (.atom p) (.atom q)) : Set (Finset W)) := fun h ↦ by
  have := h (a := {w₁}) (b := {w₂}) (by simp [hp₁]) (by simp [hq₂])
  simp [hp₂, hq₁] at this

end Inquisitive
