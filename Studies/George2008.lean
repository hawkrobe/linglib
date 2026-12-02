module

public import Linglib.Logic.Trivalent.Supervaluation
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Logic.Trivalent.Powerset
public import Linglib.Semantics.Quantifier.NumberTree.DependsOn
public import Linglib.Core.Logic.Function.DependsOn

/-!
# George (2008): a new predictive theory of presupposition projection

George derives the projection behaviour of an operator from its classical meaning. A three-valued
argument `g` of a quantifier `Q` has two repairs, the repair by falsehood `posExt g` and the repair
by truth `(negExt g)ᶜ`. The first is always available, and the second where `g` is true of nothing
in a set that `Q` depends on. The deployment of `Q` on `g` is the value `Q` takes at every available
repair, and is undefined where they differ. An argument is disappointing when no argument failing
where it fails deploys `Q` to truth, though some argument does, and deployment with concern for
disappointment is undefined at a disappointing argument and is deployment elsewhere.

With concern for disappointment *each* and *none* are Weak Kleene over the restrictor, undefined
where the scope is undefined of one of its individuals, and *at least one* is the Strong Kleene
existential. *Exactly n* is true where the scope is true of exactly `n` individuals of the
restrictor, and undefined where it is defined of fewer than `n`, or true of none and undefined of
exactly `n`. Conjunction becomes Peters' Middle Kleene conjunction, and disjunction stays Strong
Kleene.

## Implementation notes

* The definitions are stated for the nuclear scope of a determiner, the quantifier it makes of a
  classical restrictor, which is its own only repair. A relevant set is one the quantifier
  `Set.DependsOn`, and the repair by truth is available where some relevant set holds no individual
  of which the argument is true, which is the paper's note 10 reading of "the relevant set". Where
  there is a least relevant set this is Definition 4 as printed.

## TODO

* Presuppositional restrictors (§3.1): deployment on a three-valued restrictor.

## References

* [george-2008]
* [peters-1979]
-/

@[expose] public section

namespace George2008

open Quantifier Trivalent

variable {E : Type*}

/-! ### Repairs and deployment: Definitions 1–4 -/

/-- The available repairs of an argument of `Q` (Definition 4): the repair by falsehood, George's
`g^{0/#}`, and the repair by truth, his `g^{1/#}`, where the argument is true of nothing in some set
that `Q` depends on, a relevant set (Definitions 2 and 3). -/
def availableRepairs (Q : Set E → Prop) (g : E → Trivalent) : Set (Set E) :=
  {X | X = posExt g ∨ (∃ Y, Set.DependsOn Q Y ∧ Disjoint Y (posExt g)) ∧ X = (negExt g)ᶜ}

/-- The deployment of `Q` on an argument (Definition 1): the value every available repair gives,
and failure where they differ. -/
noncomputable def deploy (Q : Set E → Prop) (g : E → Trivalent) : Trivalent :=
  supervaluationOn (availableRepairs Q g) Q

section Deploy

variable {Q : Set E → Prop} {g : E → Trivalent} {R : Set E}

theorem posExt_mem_availableRepairs : posExt g ∈ availableRepairs Q g :=
  .inl rfl

theorem compl_negExt_mem_availableRepairs (hQ : Set.DependsOn Q R) (hg : Disjoint R (posExt g)) :
    (negExt g)ᶜ ∈ availableRepairs Q g :=
  .inr ⟨⟨R, hQ, hg⟩, rfl⟩

theorem availableRepairs_eq_singleton (hR : R ∈ lowerBounds {Y | Set.DependsOn Q Y})
    (hg : (R ∩ posExt g).Nonempty) : availableRepairs Q g = {posExt g} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨posExt_mem_availableRepairs, ?_⟩
  rintro X (rfl | ⟨⟨Y, hY, hYg⟩, -⟩)
  · rfl
  · exact absurd (hYg.mono_left (hR hY)) (Set.not_disjoint_iff_nonempty_inter.2 hg)

theorem deploy_eq_true_iff : deploy Q g = .true ↔ ∀ X ∈ availableRepairs Q g, Q X :=
  supervaluationOn_eq_true_iff

theorem apply_posExt_of_deploy_eq_true (h : deploy Q g = .true) : Q (posExt g) :=
  deploy_eq_true_iff.1 h _ posExt_mem_availableRepairs

private theorem apply_iff_apply_posExt (hQ : Set.DependsOn Q R)
    (hg : ∀ x ∈ R, g x ≠ .undefined) {X : Set E} (hX : X ∈ availableRepairs Q g) :
    Q X ↔ Q (posExt g) := by
  rcases hX with rfl | ⟨-, rfl⟩
  · rfl
  · refine Iff.of_eq (Set.dependsOn_iff_forall_mem.1 hQ fun x hx ↦ ?_)
    have := hg x hx
    cases hgx : g x <;> simp_all

open Classical in
theorem deploy_of_dependsOn (hQ : Set.DependsOn Q R) (hg : ∀ x ∈ R, g x ≠ .undefined) :
    deploy Q g = ofProp (Q (posExt g)) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [deploy_eq_true_iff, ofProp_eq_true_iff]
    exact ⟨fun h ↦ h _ posExt_mem_availableRepairs,
      fun h X hX ↦ (apply_iff_apply_posExt hQ hg hX).2 h⟩
  · rw [deploy, supervaluationOn_eq_false_iff, ofProp_eq_false_iff]
    exact ⟨fun h ↦ h.2 _ posExt_mem_availableRepairs, fun h ↦ ⟨⟨_, posExt_mem_availableRepairs⟩,
      fun X hX hQX ↦ h ((apply_iff_apply_posExt hQ hg hX).1 hQX)⟩⟩

end Deploy

/-! ### Disappointment: Definitions 5–7 -/

/-- An argument is disappointing (Definition 6) when no argument presupposition-equivalent to it,
failing where it fails (Definition 5), deploys `Q` to truth, though some argument does. -/
def Disappointing (Q : Set E → Prop) (g : E → Trivalent) : Prop :=
  (∀ g' : E → Trivalent, gapExt g' = gapExt g → deploy Q g' ≠ .true) ∧ ∃ d, deploy Q d = .true

open Classical in
/-- Deployment with concern for disappointment (Definition 7): failure where the argument is
disappointing, and deployment otherwise. -/
noncomputable def deployWithConcern (Q : Set E → Prop) (g : E → Trivalent) : Trivalent :=
  if Disappointing Q g then .undefined else deploy Q g

open Classical in
/-- The argument that fails where `g` fails and elsewhere is true on `T` and false off it. -/
private noncomputable def onGaps (g : E → Trivalent) (T : Set E) : E → Trivalent :=
  fun x ↦ if g x = .undefined then .undefined else ofProp (x ∈ T)

section Disappointing

variable {Q : Set E → Prop} {g : E → Trivalent} {R T : Set E}

private theorem gapExt_onGaps : gapExt (onGaps g T) = gapExt g := by
  ext x; by_cases h : g x = .undefined <;> simp [onGaps, h]

@[simp] private theorem onGaps_eq_true_iff {x : E} :
    onGaps g T x = .true ↔ g x ≠ .undefined ∧ x ∈ T := by
  by_cases h : g x = .undefined <;> simp [onGaps, h]

theorem not_disappointing_of_deploy_eq_true (h : deploy Q g = .true) : ¬ Disappointing Q g :=
  fun hd ↦ hd.1 g rfl h

theorem deployWithConcern_of_disappointing (h : Disappointing Q g) :
    deployWithConcern Q g = .undefined := by
  simp [deployWithConcern, h]

theorem deployWithConcern_of_not_disappointing (h : ¬ Disappointing Q g) :
    deployWithConcern Q g = deploy Q g := by
  simp [deployWithConcern, h]

theorem deployWithConcern_eq_true_iff : deployWithConcern Q g = .true ↔ deploy Q g = .true := by
  by_cases h : Disappointing Q g
  · rw [deployWithConcern_of_disappointing h]
    exact iff_of_false (by simp) fun h' ↦ not_disappointing_of_deploy_eq_true h' h
  · rw [deployWithConcern_of_not_disappointing h]

theorem deployWithConcern_eq_undefined_iff :
    deployWithConcern Q g = .undefined ↔ Disappointing Q g ∨ deploy Q g = .undefined := by
  by_cases h : Disappointing Q g
  · simp [deployWithConcern_of_disappointing h, h]
  · simp [deployWithConcern_of_not_disappointing h, h]

theorem not_disappointing_of_dependsOn (hQ : Set.DependsOn Q R)
    (hg : ∀ x ∈ R, g x ≠ .undefined) : ¬ Disappointing Q g := by
  classical
  rintro ⟨h, d, hd⟩
  refine h (onGaps g (posExt d)) gapExt_onGaps ?_
  have key : Q (posExt (onGaps g (posExt d))) = Q (posExt d) :=
    Set.dependsOn_iff_forall_mem.1 hQ fun x hx ↦ by simp [hg x hx]
  rw [deploy_of_dependsOn hQ fun x hx ↦ by simp [onGaps, hg x hx], ofProp_eq_true_iff, key]
  exact apply_posExt_of_deploy_eq_true hd

open Classical in
/-- At an argument defined throughout a relevant set, deployment with concern for disappointment is
the classical value of the quantifier: the gaps of the argument outside the set are filtered. -/
theorem deployWithConcern_of_dependsOn (hQ : Set.DependsOn Q R)
    (hg : ∀ x ∈ R, g x ≠ .undefined) : deployWithConcern Q g = ofProp (Q (posExt g)) := by
  rw [deployWithConcern_of_not_disappointing (not_disappointing_of_dependsOn hQ hg),
    deploy_of_dependsOn hQ hg]

end Disappointing

/-! ### Predictions for quantifiers: §3 -/

section Predictions

variable [Finite E] {R : Set E} {g : E → Trivalent}

/-! #### *each* -/

-- §2.2.3
theorem deploy_all_eq_true_iff :
    deploy (NumberTree.all.toDet R) g = .true ↔ ∀ x ∈ R, g x = .true := by
  refine ⟨fun h ↦ NumberTree.toDet_all_iff.1 (apply_posExt_of_deploy_eq_true h),
    fun h ↦ deploy_eq_true_iff.2 ?_⟩
  rintro X (rfl | ⟨-, rfl⟩)
  · exact NumberTree.toDet_all_iff.2 h
  · exact NumberTree.toDet_all_iff.2 fun x hx ↦ by simp [h x hx]

-- §2.2.3: deployment alone gives *each* an existential presupposition
theorem deploy_all_eq_undefined_iff :
    deploy (NumberTree.all.toDet R) g = .undefined ↔ R.Nonempty ∧ ∀ x ∈ R, g x = .undefined := by
  rw [deploy, supervaluationOn_eq_undefined_iff]
  constructor
  · rintro ⟨⟨X, hX, hQX⟩, X', hX', hQX'⟩
    have hR : R.Nonempty := by
      by_contra hR
      exact hQX' (NumberTree.toDet_all_iff.2 (by simp [Set.not_nonempty_iff_eq_empty.1 hR]))
    have hpos : ¬ R ⊆ posExt g := by
      rcases hX' with rfl | ⟨-, rfl⟩
      · exact fun h ↦ hQX' (NumberTree.toDet_all_iff.2 h)
      · exact fun h ↦ hQX' (NumberTree.toDet_all_iff.2 fun x hx ↦ by simp [mem_posExt.1 (h hx)])
    rcases hX with rfl | ⟨⟨Y, hY, hYg⟩, rfl⟩
    · exact absurd (NumberTree.toDet_all_iff.1 hQX) hpos
    · have hRY : R ⊆ Y := (NumberTree.isLeast_dependsOn_toDet (NumberTree.not_constantOnRow_iff.2
        ⟨0, R.ncard - 1, by have := hR.ncard_pos; omega, by simp [NumberTree.all]⟩)).2 hY
      refine ⟨hR, fun x hx ↦ ?_⟩
      have h₁ : g x ≠ .true := fun h ↦ Set.disjoint_left.1 hYg (hRY hx) h
      have h₂ : g x ≠ .false := NumberTree.toDet_all_iff.1 hQX hx
      rcases trichotomy (g x) with h | h | h <;> simp_all
  · rintro ⟨⟨y, hy⟩, h⟩
    have hd : Disjoint R (posExt g) := Set.disjoint_left.2 fun x hx hgx ↦ by simp_all
    exact ⟨⟨_, compl_negExt_mem_availableRepairs (NumberTree.dependsOn_toDet _ R) hd,
        NumberTree.toDet_all_iff.2 fun x hx ↦ by simp [h x hx]⟩,
      _, posExt_mem_availableRepairs,
      fun hQ ↦ by simpa [h y hy] using NumberTree.toDet_all_iff.1 hQ hy⟩

theorem disappointing_all_iff :
    Disappointing (NumberTree.all.toDet R) g ↔ ∃ x ∈ R, g x = .undefined := by
  refine ⟨fun hd ↦ by_contra fun hc ↦ ?_, fun ⟨y, hy, hgy⟩ ↦ ⟨fun g' hg' h ↦ ?_, fun _ ↦ .true, ?_⟩⟩
  · push Not at hc
    exact not_disappointing_of_dependsOn (NumberTree.dependsOn_toDet _ R) hc hd
  · have hy' : g' y = .undefined := (Set.ext_iff.1 hg' y).2 hgy
    simpa [hy'] using deploy_all_eq_true_iff.1 h y hy
  · exact deploy_all_eq_true_iff.2 fun _ _ ↦ rfl

-- §3.3
theorem deployWithConcern_all_eq_true_iff :
    deployWithConcern (NumberTree.all.toDet R) g = .true ↔ ∀ x ∈ R, g x = .true := by
  rw [deployWithConcern_eq_true_iff, deploy_all_eq_true_iff]

-- §3.3
theorem deployWithConcern_all_eq_undefined_iff :
    deployWithConcern (NumberTree.all.toDet R) g = .undefined ↔ ∃ x ∈ R, g x = .undefined := by
  refine ⟨fun h ↦ by_contra fun hc ↦ ?_,
    fun h ↦ deployWithConcern_of_disappointing (disappointing_all_iff.2 h)⟩
  push Not at hc
  classical
  rw [deployWithConcern_of_dependsOn (NumberTree.dependsOn_toDet _ R) hc] at h
  exact ofProp_ne_undefined h

/-- §3.3: with concern for disappointment *each* is the Weak Kleene universal over its restrictor,
presupposing that the scope is defined of every individual of the restrictor. -/
theorem deployWithConcern_all :
    deployWithConcern (NumberTree.all.toDet R) g = forallWeak fun x : R ↦ g x :=
  eq_of_eq_undefined_iff_of_eq_true_iff (by simp [deployWithConcern_all_eq_undefined_iff])
    (by simp [deployWithConcern_all_eq_true_iff])

/-! #### *none* -/

theorem disappointing_no_iff :
    Disappointing (NumberTree.no.toDet R) g ↔ ∃ x ∈ R, g x = .undefined := by
  classical
  refine ⟨fun hd ↦ by_contra fun hc ↦ ?_,
    fun ⟨y, hy, hgy⟩ ↦ ⟨fun g' hg' h ↦ ?_, fun _ ↦ .false, ?_⟩⟩
  · push Not at hc
    exact not_disappointing_of_dependsOn (NumberTree.dependsOn_toDet _ R) hc hd
  · have hy' : g' y = .undefined := (Set.ext_iff.1 hg' y).2 hgy
    by_cases ht : Disjoint R (posExt g')
    · exact NumberTree.toDet_no_iff.1 (deploy_eq_true_iff.1 h _
        (compl_negExt_mem_availableRepairs (NumberTree.dependsOn_toDet _ R) ht))
        ⟨y, hy, by simp [hy']⟩
    · exact NumberTree.toDet_no_iff.1 (apply_posExt_of_deploy_eq_true h)
        (Set.not_disjoint_iff_nonempty_inter.1 ht)
  · rw [deploy_of_dependsOn (NumberTree.dependsOn_toDet _ R) fun _ _ ↦ by simp, ofProp_eq_true_iff]
    exact NumberTree.toDet_no_iff.2 fun ⟨_, _, h⟩ ↦ by simp at h

-- §3.4
theorem deployWithConcern_no_eq_undefined_iff :
    deployWithConcern (NumberTree.no.toDet R) g = .undefined ↔ ∃ x ∈ R, g x = .undefined := by
  refine ⟨fun h ↦ by_contra fun hc ↦ ?_,
    fun h ↦ deployWithConcern_of_disappointing (disappointing_no_iff.2 h)⟩
  push Not at hc
  classical
  rw [deployWithConcern_of_dependsOn (NumberTree.dependsOn_toDet _ R) hc] at h
  exact ofProp_ne_undefined h

-- §3.4
theorem deployWithConcern_no_eq_true_iff :
    deployWithConcern (NumberTree.no.toDet R) g = .true ↔ ∀ x ∈ R, g x = .false := by
  classical
  constructor
  · intro h x hx
    have hu : g x ≠ .undefined := fun hu ↦ by
      rw [deployWithConcern_no_eq_undefined_iff.2 ⟨x, hx, hu⟩] at h; simp at h
    have ht : g x ≠ .true := fun ht ↦ NumberTree.toDet_no_iff.1
      (apply_posExt_of_deploy_eq_true (deployWithConcern_eq_true_iff.1 h)) ⟨x, hx, ht⟩
    rcases trichotomy (g x) with h' | h' | h' <;> simp_all
  · intro h
    rw [deployWithConcern_of_dependsOn (NumberTree.dependsOn_toDet _ R) fun x hx ↦ by simp [h x hx],
      ofProp_eq_true_iff]
    exact NumberTree.toDet_no_iff.2 fun ⟨x, hx, hxB⟩ ↦ by simp [h x hx] at hxB

-- §3.4
theorem deployWithConcern_no :
    deployWithConcern (NumberTree.no.toDet R) g = forallWeak fun x : R ↦ (g x)ᶜ :=
  eq_of_eq_undefined_iff_of_eq_true_iff (by simp [deployWithConcern_no_eq_undefined_iff])
    (by simp [deployWithConcern_no_eq_true_iff])

/-! #### *at least one* -/

-- §3.2
theorem deploy_some : deploy (NumberTree.some.toDet R) g = existsStrong fun x : R ↦ g x := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [existsStrong_eq_true_iff]
    refine ⟨fun h ↦ ?_, fun ⟨⟨x, hx⟩, hgx⟩ ↦ deploy_eq_true_iff.2 ?_⟩
    · obtain ⟨x, hx, hgx⟩ := NumberTree.toDet_some_iff.1 (apply_posExt_of_deploy_eq_true h)
      exact ⟨⟨x, hx⟩, hgx⟩
    · rintro X (rfl | ⟨-, rfl⟩)
      · exact NumberTree.toDet_some_iff.2 ⟨x, hx, hgx⟩
      · exact NumberTree.toDet_some_iff.2 ⟨x, hx, by simp [show g x = .true from hgx]⟩
  · rw [deploy, supervaluationOn_eq_false_iff, existsStrong_eq_false_iff]
    refine ⟨fun ⟨_, h⟩ ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨⟨_, posExt_mem_availableRepairs⟩, ?_⟩⟩
    · have hd : Disjoint R (posExt g) := Set.disjoint_iff_inter_eq_empty.2 <|
        Set.not_nonempty_iff_eq_empty.1 fun hne ↦
          h _ posExt_mem_availableRepairs (NumberTree.toDet_some_iff.2 hne)
      by_contra hgx
      exact h _ (compl_negExt_mem_availableRepairs (NumberTree.dependsOn_toDet _ R) hd)
        (NumberTree.toDet_some_iff.2 ⟨x, hx, hgx⟩)
    · rintro X (rfl | ⟨-, rfl⟩) hQ
      · obtain ⟨x, hx, hgx⟩ := NumberTree.toDet_some_iff.1 hQ
        simp [show g x = .false from h ⟨x, hx⟩] at hgx
      · obtain ⟨x, hx, hgx⟩ := NumberTree.toDet_some_iff.1 hQ
        exact hgx (h ⟨x, hx⟩)

/-- §3.2: *at least one* is the Strong Kleene existential over its restrictor, with or without
concern for disappointment: it is true where the scope is true of an individual of the restrictor
and false where the scope is false of them all. -/
theorem deployWithConcern_some :
    deployWithConcern (NumberTree.some.toDet R) g = existsStrong fun x : R ↦ g x := by
  by_cases hd : Disappointing (NumberTree.some.toDet R) g
  · rw [deployWithConcern_of_disappointing hd, eq_comm, ← deploy_some]
    obtain ⟨h, d, hd'⟩ := hd
    have hR : ∀ x ∈ R, g x = .undefined := fun x hx ↦ by_contra fun hu ↦
      h (onGaps g Set.univ) gapExt_onGaps <| by
        rw [deploy_some, existsStrong_eq_true_iff]
        exact ⟨⟨x, hx⟩, onGaps_eq_true_iff.2 ⟨hu, trivial⟩⟩
    obtain ⟨y, hy, -⟩ := NumberTree.toDet_some_iff.1 (apply_posExt_of_deploy_eq_true hd')
    rw [deploy_some, existsStrong_eq_undefined_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ by simp [hR x hx], ⟨y, hy⟩, hR y hy⟩
  · rw [deployWithConcern_of_not_disappointing hd, deploy_some]

/-! #### *exactly n* -/

variable {n : ℕ}

omit [Finite E] in
theorem toDet_cardinal_iff {B : Set E} :
    (NumberTree.cardinal {n}).toDet R B ↔ (R ∩ B).ncard = n := by
  simp [NumberTree.toDet_apply]

-- §2.2.1: with both repairs always available, *exactly n* would be true only of a scope defined
-- throughout the restrictor
theorem supervaluationOn_pair_cardinal_eq_true_iff :
    supervaluationOn {posExt g, (negExt g)ᶜ} ((NumberTree.cardinal {n}).toDet R) = .true ↔
      (R ∩ posExt g).ncard = n ∧ ∀ x ∈ R, g x ≠ .undefined := by
  simp only [supervaluationOn_eq_true_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, toDet_cardinal_iff]
  refine and_congr_right fun h ↦ ⟨fun h' x hx hu ↦ ?_, fun h' ↦ ?_⟩
  · have hsub : R ∩ posExt g ⊆ R ∩ (negExt g)ᶜ :=
      Set.inter_subset_inter_right _ (disjoint_posExt_negExt g).subset_compl_right
    have hx' : x ∈ R ∩ posExt g :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) ▸ ⟨hx, by simp [hu]⟩
    simp [hu] at hx'
  · rw [← h]
    congr 1
    ext x
    have := h' x
    cases hgx : g x <;> simp_all

-- §2.2.2: the relevant set of *exactly n* with a restrictor of at least `n` is the restrictor
private theorem isLeast_dependsOn_cardinal (hn : 1 ≤ n) (hnR : n ≤ R.ncard) :
    IsLeast {Y | Set.DependsOn ((NumberTree.cardinal {n}).toDet R) Y} R :=
  NumberTree.isLeast_dependsOn_toDet <| NumberTree.not_constantOnRow_iff.2
    ⟨R.ncard - n, n - 1, by omega, by simp; omega⟩

theorem deploy_cardinal_eq_true_iff (hn : 1 ≤ n) :
    deploy ((NumberTree.cardinal {n}).toDet R) g = .true ↔ (R ∩ posExt g).ncard = n := by
  refine ⟨fun h ↦ toDet_cardinal_iff.1 (apply_posExt_of_deploy_eq_true h), fun h ↦ ?_⟩
  have hle : n ≤ R.ncard := h ▸ Set.ncard_le_ncard Set.inter_subset_left
  rw [deploy, availableRepairs_eq_singleton (isLeast_dependsOn_cardinal hn hle).2
    (Set.nonempty_of_ncard_ne_zero (by omega)), supervaluationOn_eq_true_iff]
  rintro X rfl
  exact toDet_cardinal_iff.2 h

-- §3.5
theorem deploy_cardinal_eq_undefined_iff (hn : 1 ≤ n) (hnR : n ≤ R.ncard) :
    deploy ((NumberTree.cardinal {n}).toDet R) g = .undefined ↔
      Disjoint R (posExt g) ∧ (R ∩ gapExt g).ncard = n := by
  classical
  by_cases hd : Disjoint R (posExt g)
  · have hpos : R ∩ posExt g = ∅ := Set.disjoint_iff_inter_eq_empty.1 hd
    have hgap : R ∩ (negExt g)ᶜ = R ∩ gapExt g := Set.ext fun x ↦ and_congr_right fun hx ↦ by
      have : g x ≠ .true := fun h ↦ Set.disjoint_left.1 hd hx h
      rcases trichotomy (g x) with h | h | h <;> simp_all
    rw [deploy, supervaluationOn_eq_undefined_iff, and_iff_right hd]
    constructor
    · rintro ⟨⟨X, hX | ⟨-, hX⟩, hQX⟩, -⟩ <;> subst hX <;> have := toDet_cardinal_iff.1 hQX
      · rw [hpos, Set.ncard_empty] at this; omega
      · rwa [hgap] at this
    · exact fun h ↦ ⟨⟨_, compl_negExt_mem_availableRepairs (NumberTree.dependsOn_toDet _ R) hd,
        toDet_cardinal_iff.2 (hgap ▸ h)⟩, _, posExt_mem_availableRepairs, fun hQ ↦ by
          have := toDet_cardinal_iff.1 hQ
          rw [hpos, Set.ncard_empty] at this; omega⟩
  · rw [deploy, availableRepairs_eq_singleton (isLeast_dependsOn_cardinal hn hnR).2
      (Set.not_disjoint_iff_nonempty_inter.1 hd), supervaluationOn_singleton]
    simp [hd]

-- §3.5
theorem deployWithConcern_cardinal_eq_true_iff (hn : 1 ≤ n) :
    deployWithConcern ((NumberTree.cardinal {n}).toDet R) g = .true ↔
      (R ∩ posExt g).ncard = n := by
  rw [deployWithConcern_eq_true_iff, deploy_cardinal_eq_true_iff hn]

-- §3.5
theorem disappointing_cardinal_iff (hn : 1 ≤ n) (hnR : n ≤ R.ncard) :
    Disappointing ((NumberTree.cardinal {n}).toDet R) g ↔ (R \ gapExt g).ncard < n := by
  classical
  constructor
  · rintro ⟨hd, -⟩
    by_contra hlt
    obtain ⟨T, hT, hTn⟩ := Set.exists_subset_card_eq (not_lt.1 hlt)
    refine hd (onGaps g T) gapExt_onGaps ((deploy_cardinal_eq_true_iff hn).2 ?_)
    rw [← hTn]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, mem_posExt, onGaps_eq_true_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(hT h).1, (hT h).2, h⟩⟩
  · refine fun hlt ↦ ⟨fun g' hg' h ↦ ?_, ?_⟩
    · have hsub : R ∩ posExt g' ⊆ R \ gapExt g := fun x ⟨hx, hgx⟩ ↦ ⟨hx, fun hu ↦ by
        have : g' x = .undefined := (Set.ext_iff.1 hg' x).2 hu
        simp [mem_posExt.1 hgx] at this⟩
      have := Set.ncard_le_ncard hsub
      have := (deploy_cardinal_eq_true_iff hn).1 h
      omega
    · obtain ⟨T, hT, hTn⟩ := Set.exists_subset_card_eq hnR
      refine ⟨fun x ↦ ofProp (x ∈ T), (deploy_cardinal_eq_true_iff hn).2 ?_⟩
      rw [← hTn]
      congr 1
      ext x
      simpa using fun h ↦ hT h

/-- §3.5: *exactly n* is undefined where the scope is defined of fewer than `n` individuals of the
restrictor, by disappointment, or is true of none and undefined of exactly `n`: a weaker than
universal presupposition. -/
theorem deployWithConcern_cardinal_eq_undefined_iff (hn : 1 ≤ n) (hnR : n ≤ R.ncard) :
    deployWithConcern ((NumberTree.cardinal {n}).toDet R) g = .undefined ↔
      (R \ gapExt g).ncard < n ∨ Disjoint R (posExt g) ∧ (R ∩ gapExt g).ncard = n := by
  rw [deployWithConcern_eq_undefined_iff, disappointing_cardinal_iff hn hnR,
    deploy_cardinal_eq_undefined_iff hn hnR]

end Predictions

/-! ### Connectives: §2.1 and §2.3.1 -/

section Connectives

/-- Deployment on two truth values (Definition 1): the supervaluation of a binary truth function
over the pairs of their repairs, both `0` and `1` for `#` (`Trivalent.toFinset`), as note 11 has it
for truth values. -/
def deploy₂ (f : Bool → Bool → Bool) (a b : Trivalent) : Trivalent :=
  supervaluation (a.toFinset ×ˢ b.toFinset) fun p ↦ f p.1 p.2

/-- A first truth value is disappointing (Definition 6) when no value failing where it fails
deploys the function to truth, whatever follows, though some pair of values does. -/
def DisappointingLeft (f : Bool → Bool → Bool) (a : Trivalent) : Prop :=
  (∀ a', (a' = .undefined ↔ a = .undefined) → ∀ c, deploy₂ f a' c ≠ .true) ∧
    ∃ d₁ d₂, deploy₂ f d₁ d₂ = .true

/-- A second truth value is disappointing after `a` when no value failing where it fails deploys
the function to truth after `a`, though some value does. -/
def DisappointingRight (f : Bool → Bool → Bool) (a b : Trivalent) : Prop :=
  (∀ b', (b' = .undefined ↔ b = .undefined) → deploy₂ f a b' ≠ .true) ∧
    ∃ d, deploy₂ f a d = .true

instance (f : Bool → Bool → Bool) (a : Trivalent) : Decidable (DisappointingLeft f a) := by
  unfold DisappointingLeft; infer_instance

instance (f : Bool → Bool → Bool) (a b : Trivalent) : Decidable (DisappointingRight f a b) := by
  unfold DisappointingRight; infer_instance

/-- Deployment on two truth values with concern for disappointment (Definition 7). -/
def deployWithConcern₂ (f : Bool → Bool → Bool) (a b : Trivalent) : Trivalent :=
  if DisappointingLeft f a ∨ DisappointingRight f a b then .undefined else deploy₂ f a b

-- §2.1
theorem deploy₂_and : deploy₂ (· && ·) = (· ⊓ ·) := by
  funext a b; revert a b; decide

theorem deploy₂_or : deploy₂ (· || ·) = (· ⊔ ·) := by
  funext a b; revert a b; decide

/-- With concern for disappointment conjunction becomes Peters' Middle Kleene conjunction, which
filters a presupposition of its second conjunct and not of its first (§2.3.1). -/
theorem deployWithConcern₂_and : deployWithConcern₂ (· && ·) = meetMiddle := by
  funext a b; revert a b; decide

-- §2.3.1
theorem deployWithConcern₂_or : deployWithConcern₂ (· || ·) = (· ⊔ ·) := by
  funext a b; revert a b; decide

end Connectives

end George2008
