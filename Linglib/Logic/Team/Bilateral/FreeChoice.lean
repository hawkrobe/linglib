module

public import Linglib.Logic.Team.Bilateral.Enrichment

/-!
# Free choice in bilateral state-based modal logic

A pragmatically enriched disjunction needs a non-empty state for each disjunct. Under a
possibility modal this gives narrow-scope free choice, `[◇(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β`, in every model.
Enrichment has no effect under negation, which gives dual prohibition,
`[¬◇(α ∨ β)]⁺ ⊨ ¬◇α ∧ ¬◇β`, and under a double negation free choice returns. With a state-based
accessibility relation an enriched disjunction by itself gives the possibility of each disjunct,
and with an indisputable one so does a disjunction of possibilities.

## Main results

* `Bilateral.narrowScopeFC`: narrow-scope free choice.
* `Bilateral.dualProhibition`: dual prohibition.
* `Bilateral.doubleNegationFC`: free choice under a double negation.
* `Bilateral.modalDisjunction`: an enriched disjunction gives both possibilities on a state-based
  relation.
* `Bilateral.wideScopeFC`: wide-scope free choice on an indisputable relation.

## References

* [aloni-2022]
-/

@[expose] public section

open scoped Bilattice

namespace Bilateral

open Team ModalLogic

variable {W Atom : Type*} [DecidableEq W] {M : KripkeModel W Atom} {α β : Formula Atom}
  {s : Finset W}

/-- Narrow-scope free choice, `[◇(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022] Fact 4). -/
theorem narrowScopeFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (Formula.poss (.disj α β)).enrich s) :
    support M (.poss α) s ∧ support M (.poss β) s :=
  (poss_sups_diff_empty _ _ _).subset (poss_mono (pro_enrich_disj_subset hα hβ) h.1)

/-- Dual prohibition, `[¬◇(α ∨ β)]⁺ ⊨ ¬◇α ∧ ¬◇β`. -/
theorem dualProhibition (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (Formula.neg (.poss (.disj α β))).enrich s) :
    support M (.neg (.poss α)) s ∧ support M (.neg (.poss β)) s :=
  have h' := fun w hw ↦ antiSupport_of_antiSupport_enrich (φ := .disj α β) (.disj hα hβ)
    (antiSupport_conj_ne.1 h.1 w hw)
  ⟨fun w hw ↦ (h' w hw).1, fun w hw ↦ (h' w hw).2⟩

/-- Free choice under a double negation, `[¬¬◇(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β`. -/
theorem doubleNegationFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (Formula.neg (.neg (.poss (.disj α β)))).enrich s) :
    support M (.poss α) s ∧ support M (.poss β) s :=
  narrowScopeFC hα hβ (antiSupport_conj_ne.1 h.1)

/-- Modal disjunction: on a state-based relation, `[α ∨ β]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022] Fact 3). -/
theorem modalDisjunction (hα : α.IsClassical) (hβ : β.IsClassical)
    (hR : IsStateBased M.access s) (h : support M (Formula.disj α β).enrich s) :
    support M (.poss α) s ∧ support M (.poss β) s :=
  have h' := Set.sups_subset_inter_upperClosure _ _ (pro_enrich_disj_subset hα hβ h)
  ⟨hR.mem_poss h'.1, hR.mem_poss h'.2⟩

/-- Wide-scope free choice: on an indisputable relation, `[◇α ∨ ◇β]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022]
Fact 5). -/
theorem wideScopeFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (hR : IsIndisputable M.access s) (h : support M (Formula.disj (.poss α) (.poss β)).enrich s) :
    support M (.poss α) s ∧ support M (.poss β) s := by
  obtain ⟨t, ⟨ht, htne⟩, u, ⟨hu, hune⟩, rfl⟩ :=
    pro_enrich_disj_subset hα.poss hβ.poss h
  exact ⟨hR.mem_poss Finset.subset_union_left (Finset.nonempty_iff_ne_empty.2 htne) ht,
    hR.mem_poss Finset.subset_union_right (Finset.nonempty_iff_ne_empty.2 hune) hu⟩

end Bilateral
