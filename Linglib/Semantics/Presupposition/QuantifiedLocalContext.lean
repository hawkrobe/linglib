module

public import Linglib.Semantics.Presupposition.LocalContext.Dependence
public import Linglib.Semantics.Quantifier.NumberTree
public import Linglib.Logic.Trivalent.Deployment

/-!
# Local contexts in quantified sentences

A trigger may stand in the scope or in the restrictor of a quantifier, as *its king* stands in the
scope of *every nation* in the first example below and *his king* in the restrictor of *everyone*
in the second.

Examples [heim-1983]: (7); (23)

A quantifier on van Benthem's tree of numbers holds of a restrictor and a scope according to how
many individuals of the restrictor are outside and inside the scope. A predicate in its scope or
restrictor denotes a set of world–individual pairs, so the local context of that position is a set
of such pairs, and by `isLocalContext_of_dependsOn` it is the set of pairs on which the sentence's
truth value depends. At a world, a quantifier depends on whether an individual is in its scope iff
the individual is in the restrictor and the quantifier is not constant on the row of the
restrictor's size. So the local context of the nuclear scope is the restrictor's individuals at the
worlds of the context where that row is not constant. A presupposition triggered in the scope
projects universally over the restrictor, except at worlds where the sentence's truth value does not
depend on its scope at all. A trigger in the scope is transparent at its own assertion iff the
quantifier gives one value to every scope that resolves the trigger, at each world of the context.
With every scope as a continuation, as the incremental theory has it, the local context of the
restrictor is every individual unless the quantifier is constant on the whole triangle below the
size of the universe, and a presupposition triggered in the restrictor projects universally over the
domain.

These are Schlenker's derivations of universal projection, in Anti-Dynamics and in Local Contexts,
stated world by world. The conditions under which those papers prove them, that the restrictor and
the domain have constant sizes across the context and that the quantifier is not constant on the
relevant points of the tree there, become the condition at each world under which the
presupposition is required.

## Main results

* `isLocalContext_scopeTruth`, `transparent_scopeTruth_iff`: universal projection from the
  nuclear scope.
* `transparentAt_scopeTruth_iff`: definedness by supervaluation of a trigger in the nuclear scope.
* `isLocalContext_restrictorTruth`, `transparent_restrictorTruth_iff`: universal projection from
  the restrictor, with every scope as a continuation.

## Implementation notes

The domain is a finite type, the same at every world, and the quantifier is the same at every
world. A restrictor is a set of individuals at each world. The denotation of the gap is a set of
world–individual pairs, so that the local context of the position is the least set of pairs the
truth value depends on (`Set.DependsOn`).

## References

* [van-benthem-1984]
* [heim-1983]
* [schlenker-2007]
* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

open Quantifier

variable {W E : Type*}

/-- The truth set of `(Q A. _)`, as a function of the denotation of its scope, is the set of worlds
at which `q` holds of the restrictor and of the scope's individuals there. -/
def scopeTruth (q : NumberTree) (A : W → Set E) (d : Set (W × E)) : Set W :=
  {w | q.toDet (A w) (Prod.mk w ⁻¹' d)}

/-- The truth set of `(Q _. B)` as a function of the denotation of its restrictor. -/
def restrictorTruth (q : NumberTree) (B : W → Set E) (d : Set (W × E)) : Set W :=
  {w | q.toDet (Prod.mk w ⁻¹' d) (B w)}

theorem dependsOn_slice_iff {β : Type*} {w v : W} {e : E} {g : Set E → β} :
    Set.DependsOn (fun d : Set (W × E) ↦ g (Prod.mk w ⁻¹' d)) {(v, e)}ᶜ ↔
      (v = w → Set.DependsOn g {e}ᶜ) := by
  simp only [Set.dependsOn_compl_singleton_iff]
  refine ⟨fun h hv X ↦ ?_, fun h d ↦ ?_⟩
  · subst hv
    have := h (Prod.mk v '' X)
    rwa [show Prod.mk v ⁻¹' (Prod.mk v '' X \ {(v, e)}) = X \ {e} from by ext x; simp,
      Set.preimage_image_eq _ (Prod.mk_right_injective v)] at this
  · by_cases hv : v = w
    · subst hv
      rw [show Prod.mk v ⁻¹' (d \ {(v, e)}) = Prod.mk v ⁻¹' d \ {e} from by ext x; simp]
      exact h rfl _
    · rw [show Prod.mk w ⁻¹' (d \ {(v, e)}) = Prod.mk w ⁻¹' d from by ext x; simp [Ne.symm hv]]

theorem dependsOn_slice [Finite E] {β : Type*} (w : W) (g : Set E → β) :
    ∃ s : Set (W × E), s.Finite ∧ Set.DependsOn (fun d ↦ g (Prod.mk w ⁻¹' d)) s :=
  ⟨_, Set.finite_univ.image _, (Set.dependsOn_univ g).comp_preimage _⟩

/-- A trigger in the nuclear scope that presupposes `P` and asserts `a` is transparent at `a` iff at
each world of the context the quantifier gives one value to every scope that agrees with `a` on
the individuals that satisfy `P` there. -/
theorem transparentAt_scopeTruth_iff {q : NumberTree} {A : W → Set E} {C : Set W}
    {P a : Set (W × E)} :
    TransparentAt C {scopeTruth q A} P a ↔ ∀ w ∈ C, ∀ D D' : Set E,
      (∀ e, (w, e) ∈ P → (e ∈ D ↔ (w, e) ∈ a)) → (∀ e, (w, e) ∈ P → (e ∈ D' ↔ (w, e) ∈ a)) →
        (q.toDet (A w) D ↔ q.toDet (A w) D') := by
  classical
  simp only [transparentAt_iff, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun h w hw D D' hD hD' ↦ ?_, fun h d d' hd hd' w hw ↦ ?_⟩
  · let ext (D : Set E) : Set (W × E) := {p | if p.1 = w then p.2 ∈ D else p ∈ a}
    have hpre (D : Set E) : Prod.mk w ⁻¹' ext D = D := by ext e; simp [ext]
    have hext {D : Set E} (hD : ∀ e, (w, e) ∈ P → (e ∈ D ↔ (w, e) ∈ a)) :
        P ⊓ ext D = P ⊓ a := Set.ext fun ⟨u, e⟩ ↦ and_congr_right fun hp ↦ by
      by_cases hu : u = w
      · subst hu; simpa [ext] using hD e hp
      · simp [ext, hu]
    simpa [scopeTruth, hpre] using h _ _ (hext hD) (hext hD') w hw
  · have agree {d : Set (W × E)} (hd : P ⊓ d = P ⊓ a) (e : E) (hp : (w, e) ∈ P) :
        (w, e) ∈ d ↔ (w, e) ∈ a := by
      simpa [hp] using congrArg ((w, e) ∈ ·) hd
    exact h w hw (Prod.mk w ⁻¹' d) (Prod.mk w ⁻¹' d') (agree hd) (agree hd')

/-! ### Deployment -/

open Trivalent in
/-- A trigger in the nuclear scope is transparent at its assertion iff the quantifier deployed on
the trigger's trivalent meaning is defined at every world of the context. -/
theorem transparentAt_scopeTruth_iff_deployQuantifier {q : NumberTree} {A : W → Set E}
    {C : Set W} (p : W × E → Trivalent) :
    TransparentAt C {scopeTruth q A} (gapExt p)ᶜ (posExt p) ↔
      ∀ w ∈ C, deployQuantifier (q.toDet (A w)) (fun e ↦ p (w, e)) ≠ .undefined := by
  rw [transparentAt_scopeTruth_iff]
  refine forall₂_congr fun w _ ↦ ?_
  rw [deployQuantifier_ne_undefined_iff]
  have key (D : Set E) : (∀ e, (w, e) ∈ (gapExt p)ᶜ → (e ∈ D ↔ (w, e) ∈ posExt p)) ↔
      D ∈ Trivalent.interval fun e ↦ p (w, e) := by
    change (∀ e, p (w, e) ≠ .undefined → (e ∈ D ↔ p (w, e) = .true)) ↔
      (∀ e, p (w, e) = .true → e ∈ D) ∧ ∀ e, e ∈ D → ¬ p (w, e) = .false
    refine ⟨fun h ↦ ⟨fun e he ↦ (h e (he ▸ by decide)).2 he, fun e hD hn ↦ ?_⟩,
      fun h e hdef ↦ ⟨fun hD ↦ ?_, h.1 e⟩⟩
    · exact absurd (hn.symm.trans ((h e (hn ▸ by decide)).1 hD)) (by decide)
    · rcases (p (w, e)).trichotomy with hf | hd | ht
      exacts [absurd hf (h.2 e hD), absurd hd hdef, ht]
  exact ⟨fun h X hX Y hY ↦ h X Y ((key X).2 hX) ((key Y).2 hY),
    fun h D D' hD hD' ↦ h D ((key D).1 hD) D' ((key D').1 hD')⟩

open Trivalent in
/-- A presupposition of the nuclear scope is transparent iff the deployed quantifier is defined
at every world of the context whatever a trigger with that presupposition asserts. -/
theorem transparent_scopeTruth_iff_forall_deployQuantifier {q : NumberTree} {A : W → Set E}
    {C : Set W} {P : Set (W × E)} :
    Transparent C {scopeTruth q A} P ↔ ∀ p : W × E → Trivalent, (gapExt p)ᶜ = P →
      ∀ w ∈ C, deployQuantifier (q.toDet (A w)) (fun e ↦ p (w, e)) ≠ .undefined := by
  classical
  rw [transparent_iff_forall_transparentAt]
  refine ⟨fun h p hp ↦ ?_, fun h a ↦ ?_⟩
  · subst hp
    exact (transparentAt_scopeTruth_iff_deployQuantifier p).1 (h (posExt p))
  · have hgap : (gapExt fun x ↦ if x ∈ P then ofProp (x ∈ a) else .undefined)ᶜ = P := by
      ext x
      by_cases hx : x ∈ P <;> simp [hx]
    have hpos : posExt (fun x ↦ if x ∈ P then ofProp (x ∈ a) else .undefined) = P ⊓ a := by
      ext x
      by_cases hx : x ∈ P <;> simp [hx]
    have := (transparentAt_scopeTruth_iff_deployQuantifier _).2 (h _ hgap)
    rw [hgap, hpos] at this
    exact fun f hf d hd ↦ this f hf d (by rw [hd, ← inf_assoc, inf_idem])

section Finite

variable [Finite E] (q : NumberTree) {C : Set W}

/-! ### The nuclear scope -/

/-- The local context of the nuclear scope of `(Q A. _)` is the individuals of the restrictor, at
the worlds of the context where `q` is not constant on the row of the restrictor's size. -/
theorem isLocalContext_scopeTruth (A : W → Set E) (C : Set W) :
    IsLocalContext C {scopeTruth q A}
      {p | p.1 ∈ C ∧ p.2 ∈ A p.1 ∧ ¬ q.ConstantOnRow (A p.1).ncard} := by
  convert isLocalContext_of_dependsOn (C := C) (env := {scopeTruth q A}) fun f hf w _ ↦
    (Set.mem_singleton_iff.1 hf) ▸ dependsOn_slice w (q.toDet (A w)) using 1
  ext ⟨v, e⟩
  simp only [mem_image_dependence, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
  change _ ↔ ∃ w ∈ C, ¬ Set.DependsOn (fun d : Set (W × E) ↦ q.toDet (A w) (Prod.mk w ⁻¹' d)) _
  simp only [dependsOn_slice_iff, NumberTree.dependsOn_toDet_compl_singleton_iff, not_imp]
  exact ⟨fun ⟨hv, ha, hc⟩ ↦ ⟨v, hv, rfl, ha, hc⟩, fun ⟨_, hw, rfl, ha, hc⟩ ↦ ⟨hw, ha, hc⟩⟩

/-- A presupposition triggered in the nuclear scope projects universally over the restrictor. It
is transparent iff at each world of the context where `q` is not constant on the row of the
restrictor's size, every individual of the restrictor satisfies it. -/
theorem transparent_scopeTruth_iff {A : W → Set E} {P : Set (W × E)} :
    Transparent C {scopeTruth q A} P ↔
      ∀ w ∈ C, ¬ q.ConstantOnRow (A w).ncard → ∀ e ∈ A w, (w, e) ∈ P := by
  rw [← (isLocalContext_scopeTruth q A C).satisfied_iff_transparent,
    IsLocalContext.satisfied_iff (isLocalContext_scopeTruth q A C)]
  exact ⟨fun h w hw hc e he ↦ h ⟨hw, he, hc⟩, fun h ⟨w, e⟩ ⟨hw, he, hc⟩ ↦ h w hw hc e he⟩

/-! ### The restrictor -/

/-- With every scope as a continuation, the local context of the restrictor is every individual at
every world of the context, unless `q` is constant below the size of the universe. -/
theorem isLocalContext_restrictorTruth (C : Set W) :
    IsLocalContext C (Set.range (restrictorTruth q))
      {p : W × E | p.1 ∈ C ∧ ¬ q.ConstantBelow (Nat.card E)} := by
  convert isLocalContext_of_dependsOn (C := C) (env := Set.range (restrictorTruth q))
    (fun f hf w _ ↦ by
      obtain ⟨B, rfl⟩ := hf
      exact dependsOn_slice (E := E) w (q.toDet · (B w))) using 1
  ext ⟨v, e⟩
  simp only [mem_image_dependence, Set.mem_ofPred_eq, Set.exists_range_iff]
  refine ⟨fun ⟨hv, hc⟩ ↦ ?_, fun ⟨B, w, hw, hB⟩ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (NumberTree.exists_not_dependsOn_toDet_restrictor_iff e).2 hc
    exact ⟨fun _ ↦ B, v, hv, fun h ↦ hB ((dependsOn_slice_iff (g := (q.toDet · B))).1 h rfl)⟩
  · obtain rfl : v = w := by_contra fun hv ↦
      hB ((dependsOn_slice_iff (g := (q.toDet · (B w)))).2 fun h ↦ (hv h).elim)
    exact ⟨hw, (NumberTree.exists_not_dependsOn_toDet_restrictor_iff e).1
      ⟨B v, fun h ↦ hB ((dependsOn_slice_iff (g := (q.toDet · (B v)))).2 fun _ ↦ h)⟩⟩

/-- A presupposition triggered in the restrictor, with every scope as a continuation, projects
universally over the domain. It is transparent iff every individual satisfies it at each world of
the context, unless `q` is constant below the size of the universe. -/
theorem transparent_restrictorTruth_iff {P : Set (W × E)} :
    Transparent C (Set.range (restrictorTruth q)) P ↔
      (¬ q.ConstantBelow (Nat.card E) → ∀ w ∈ C, ∀ e, (w, e) ∈ P) := by
  rw [← (isLocalContext_restrictorTruth q C).satisfied_iff_transparent,
    IsLocalContext.satisfied_iff (isLocalContext_restrictorTruth q C)]
  exact ⟨fun h hc w hw e ↦ h ⟨hw, hc⟩, fun h ⟨w, e⟩ ⟨hw, hc⟩ ↦ h hc w hw e⟩

end Finite

end Presupposition
