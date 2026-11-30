module

public import Linglib.Logic.Team.Inquisitive.TruthConditional

/-!
# The modalities of inquisitive modal logic

The modality `□φ` is supported by a state when the set of states related to each of its worlds has
a union supporting `φ`, and `⊞φ` when each of those states supports `φ`. Both are
truth-conditional, both commute with conjunction and satisfy the distribution axiom, and they
agree on truth-conditional arguments.

## References

* [I. Ciardelli, *Inquisitive Logic: Consequence and Inference in the Realm of Questions*
  (2022)][ciardelli-2022]
* [I. Ciardelli, *Modalities in the realm of questions: Axiomatizing inquisitive epistemic
  logic* (2014)][ciardelli-2014]
* [I. Ciardelli and F. Roelofsen, *Inquisitive dynamic epistemic logic*
  (2015)][ciardelli-roelofsen-2015]
-/

@[expose] public section

namespace Inquisitive

variable {W Atom : Type*} [DecidableEq W] (M : Model W Atom) (φ ψ : Formula Atom) (s : Finset W)
  (w : W)

/-! ### Modalities (§8.2, §8.3) -/

/-- `□` commutes with `∧` (§8.2). -/
theorem support_nec_conj : support M (.nec (.conj φ ψ)) = support M (.conj (.nec φ) (.nec ψ)) :=
  SetLike.ext fun _ ↦ by simp [imp_and, forall_and]

/-- The K axiom for `□` (§8.2). -/
theorem support_nec_impl_nec :
    support M (.impl (.nec (.impl φ ψ)) (.impl (.nec φ) (.nec ψ))) = ⊤ :=
  top_unique fun _ _ ↦ by
    simp only [SetLike.mem_coe, mem_support_impl, mem_support_nec]
    exact fun _ _ ht _ hut hu w hw ↦ ht w (hut hw) _ subset_rfl (hu w hw)

/-- Necessitation for `□` (§8.2). -/
theorem support_nec_of_eq_top (h : support M φ = ⊤) : support M (.nec φ) = ⊤ :=
  top_unique fun _ _ _ _ ↦ h ▸ trivial

/-- `□` pseudo-commutes with inquisitive disjunction, `□(φ \\/ ψ) ≡ □φ ∨ □ψ` (§8.2). -/
theorem support_nec_inqDisj :
    support M (.nec (.inqDisj φ ψ)) = support M ((Formula.nec φ).disj (.nec ψ)) :=
  (truthConditional_nec M _).support_eq (truthConditional_disj M _ _) fun w ↦ by
    rw [singleton_mem_support_disj]; simp

/-- `⊞` commutes with `∧` (§8.3). -/
theorem support_ent_conj : support M (.ent (.conj φ ψ)) = support M (.conj (.ent φ) (.ent ψ)) :=
  SetLike.ext fun _ ↦ by simp [imp_and, forall_and]

/-- The K axiom for `⊞` (§8.3). -/
theorem support_ent_impl_ent :
    support M (.impl (.ent (.impl φ ψ)) (.impl (.ent φ) (.ent ψ))) = ⊤ :=
  top_unique fun _ _ ↦ by
    simp only [SetLike.mem_coe, mem_support_impl, mem_support_ent]
    exact fun _ _ ht _ hut hu w hw v hv ↦ ht w (hut hw) v hv _ subset_rfl (hu w hw v hv)

/-- Necessitation for `⊞` (§8.3). -/
theorem support_ent_of_eq_top (h : support M φ = ⊤) : support M (.ent φ) = ⊤ :=
  top_unique fun _ _ _ _ _ _ ↦ h ▸ trivial

/-- `□φ` entails `⊞φ`, since each related state lies in the epistemic state and support is
persistent (§8.3). -/
theorem support_nec_le_ent : support M (.nec φ) ≤ support M (.ent φ) :=
  fun _ h w hw _ ht ↦ (support M φ).lower (M.subset_access ht) (h w hw)

/-- On statements the two modalities coincide (§8.3). -/
theorem support_ent_eq_nec_of_truthConditional (h : TruthConditional M φ) :
    support M (.ent φ) = support M (.nec φ) :=
  le_antisymm (fun _ hent w hw ↦ (h _).2 fun v hv ↦ by
      obtain ⟨t, ht, hvt⟩ := M.mem_access.1 hv
      exact (h t).1 (hent w hw t ht) v hvt)
    (support_nec_le_ent M φ)

/-- When each world's epistemic state is among the states related to it, knowledge settles every
issue and `⊞` coincides with `□`. -/
theorem support_ent_eq_nec_of_access_mem (h : ∀ w, M.access w ∈ M.inq w) :
    support M (.ent φ) = support M (.nec φ) :=
  le_antisymm (fun _ hs w hw ↦ hs w hw _ (h w)) (support_nec_le_ent M φ)

/-- On a Kripke model `⊞` is `□`, the only related state being `R[w]`. -/
theorem support_ent_toInquisitive (M : ModalLogic.KripkeModel W Atom) :
    support M.toInquisitive (.ent φ) = support M.toInquisitive (.nec φ) :=
  support_ent_eq_nec_of_access_mem _ φ fun w ↦ by
    simp [ModalLogic.KripkeModel.toInquisitive, Model.access]

/-- The support of a classical formula depends only on the valuation and the induced
accessibility, so the classical fragment is standard modal logic with `⊞` collapsing onto `□`
(§8.3). -/
theorem support_eq_of_isClassical {M M' : Model W Atom} (hval : M.val = M'.val)
    (hacc : M.access = M'.access) :
    ∀ {φ : Formula Atom}, φ.IsClassical → support M φ = support M' φ
  | .atom p, _ => by simp only [support, hval]
  | .bot, _ => rfl
  | .conj φ ψ, h => by
    simp only [support, support_eq_of_isClassical hval hacc h.1,
      support_eq_of_isClassical hval hacc h.2]
  | .impl φ ψ, h => by
    simp only [support, support_eq_of_isClassical hval hacc h.1,
      support_eq_of_isClassical hval hacc h.2]
  | .inqDisj _ _, h => h.elim
  | .nec φ, h => by simp only [support, hacc, support_eq_of_isClassical hval hacc (φ := φ) h]
  | .ent φ, h => by
    rw [support_ent_eq_nec_of_truthConditional M φ (truthConditional_of_isClassical M φ h),
      support_ent_eq_nec_of_truthConditional M' φ (truthConditional_of_isClassical M' φ h)]
    simp only [support, hacc, support_eq_of_isClassical hval hacc (φ := φ) h]

end Inquisitive
