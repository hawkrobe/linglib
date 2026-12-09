module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Core.Order.Argmax
public import Linglib.Core.Order.PiLex
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Filtration

Optimality-theoretic evaluation is filtration: the candidates are passed through the constraints
one at a time, most dominant first, and each constraint keeps the candidates that violate it
least. The [filtration](##OptimalityTheory.filtration) of a candidate set along a list of
constraints is defined for any list, so it evaluates the prefix of a ranking, a ranking of some of
the constraints, or a whole ranking alike. Its survivors are
[the candidates whose violations along the list are lexicographically
least](##OptimalityTheory.mem_filtration), and along a whole ranking they are
[the optimal candidates](##OptimalityTheory.Ranking.Enumeration.optimal_eq_filtration).
Filtration never empties a non-empty candidate set, a longer list keeps a subset of what its
prefix keeps, and the survivors agree on every constraint of the list. A candidate that some
ranking selects and that survives a prefix
[is selected by a completion of the prefix](##OptimalityTheory.mem_filtration_append_filter).

A hierarchy whose constraints are read at several loci, as at each word of a paradigm, is
evaluated either by its recursions, a copy of the hierarchy for each locus with the copies ranked
in the order of the loci, or by its summation, each constraint `H` replaced by the sum
`∑ i ∈ t, H i` of its readings at the loci. Under recursions the first locus chooses first; under summation a candidate that satisfies
the top constraints at every locus forces every winner to.

## References

* [prince-smolensky-1993]
* [merchant-prince-2022]
* [benua-1997]
* [prince-2015]
-/

@[expose] public section

namespace OptimalityTheory

variable {C ι : Type*} {T : Tableau C ι} {s : Finset C} {l l₁ l₂ : List ι} {c d : C} {k : ι}

/-- The filtration of the candidates `s` along a list of constraints, most dominant first: each
constraint in turn keeps the candidates that violate it least. -/
def filtration (T : Tableau C ι) (s : Finset C) : List ι → Finset C
  | [] => s
  | k :: l => filtration T (s.argmin (T · k)) l

@[simp] theorem filtration_nil : filtration T s [] = s := rfl

@[simp] theorem filtration_cons :
    filtration T s (k :: l) = filtration T (s.argmin (T · k)) l := rfl

/-- Filtration along a concatenation filters along the first list and then along the second. -/
theorem filtration_append :
    filtration T s (l₁ ++ l₂) = filtration T (filtration T s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons k l ih => exact ih

/-- Filtration along a list minimizes the violations along the list lexicographically. -/
theorem filtration_eq_argmin : filtration T s l = s.argmin fun c ↦ l.map (T c) := by
  induction l generalizing s with
  | nil => simp
  | cons k l ih =>
    rw [filtration_cons, ih, Finset.argmin_argmin s (T · k) fun c ↦ l.map (T c)]
    ext c
    simp only [Finset.mem_argmin, Prod.Lex.toLex_le_toLex, List.map_cons, List.cons_le_cons_iff']

/-- The survivors of filtration are the candidates whose violations along the list are
lexicographically least. -/
theorem mem_filtration :
    c ∈ filtration T s l ↔ c ∈ s ∧ ∀ d ∈ s, l.map (T c) ≤ l.map (T d) := by
  rw [filtration_eq_argmin, Finset.mem_argmin]

theorem filtration_subset : filtration T s l ⊆ s := fun _ h ↦ (mem_filtration.1 h).1

/-- Telescoping: a longer list keeps a subset of what its prefix keeps. -/
theorem filtration_append_subset : filtration T s (l₁ ++ l₂) ⊆ filtration T s l₁ := by
  rw [filtration_append]
  exact filtration_subset

/-- Forced choice: filtration never empties a non-empty candidate set. -/
theorem filtration_nonempty (h : s.Nonempty) : (filtration T s l).Nonempty := by
  induction l generalizing s with
  | nil => exact h
  | cons k l ih => exact ih (Finset.argmin_nonempty h)

/-- Survivor sameness: the survivors agree on every constraint of the list. -/
theorem apply_eq_of_mem_filtration (hc : c ∈ filtration T s l) (hd : d ∈ filtration T s l)
    (hk : k ∈ l) : T c k = T d k := by
  have h₁ := (mem_filtration.1 hc).2 d (mem_filtration.1 hd).1
  have h₂ := (mem_filtration.1 hd).2 c (mem_filtration.1 hc).1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  have h := congrArg (fun x ↦ x[i]?) (le_antisymm h₁ h₂)
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi] using h

/-- A constraint on which the candidates all agree filters nothing. -/
theorem filtration_cons_of_forall_eq (h : ∀ a ∈ s, ∀ b ∈ s, T a k = T b k) :
    filtration T s (k :: l) = filtration T s l := by
  rw [filtration_cons, Finset.argmin_eq_self_of_forall_le fun a ha b hb ↦ (h a ha b hb).le]

/-- Constraints on which the candidates all agree, ranked above the others, filter nothing. -/
theorem filtration_append_of_forall_eq (h : ∀ k ∈ l₁, ∀ a ∈ s, ∀ b ∈ s, T a k = T b k) :
    filtration T s (l₁ ++ l₂) = filtration T s l₂ := by
  induction l₁ with
  | nil => rfl
  | cons k l ih =>
    rw [List.cons_append, filtration_cons_of_forall_eq (h k List.mem_cons_self),
      ih fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')]

@[simp] theorem filtration_singleton : filtration T {c} l = {c} :=
  Finset.Subset.antisymm filtration_subset <| Finset.singleton_subset_iff.2 <| by
    obtain ⟨d, hd⟩ := filtration_nonempty (T := T) (l := l) (Finset.singleton_nonempty c)
    exact Finset.mem_singleton.1 (filtration_subset hd) ▸ hd

/-- A candidate that does strictly best on the most dominant constraint is the sole survivor. -/
theorem filtration_cons_eq_singleton (hc : c ∈ s) (h : ∀ d ∈ s, d ≠ c → T c k < T d k) :
    filtration T s (k :: l) = {c} := by
  rw [filtration_cons, Finset.argmin_eq_singleton_iff.2 ⟨hc, h⟩, filtration_singleton]

/-- If some candidate has no violation of the constraints ranked above the others, neither has
any survivor. -/
theorem eq_zero_of_mem_filtration_append (hc : c ∈ filtration T s (l₁ ++ l₂)) (hd : d ∈ s)
    (h0 : ∀ k ∈ l₁, T d k = 0) : ∀ k ∈ l₁, T c k = 0 := by
  induction l₁ generalizing s with
  | nil => simp
  | cons k l ih =>
    rw [List.cons_append, filtration_cons] at hc
    have hk : T d k = 0 := h0 k List.mem_cons_self
    refine List.forall_mem_cons.2
      ⟨Nat.le_zero.1 (hk ▸ (Finset.mem_argmin.1 (filtration_subset hc)).2 d hd), ih hc ?_
        fun k' hk' ↦ h0 k' (List.mem_cons_of_mem _ hk')⟩
    exact Finset.mem_argmin.2 ⟨hd, fun _ _ ↦ hk ▸ Nat.zero_le _⟩

/-- Dropping the constraints on which two candidates agree does not change which of them does
better along a list. -/
theorem map_filter_le_map_filter_iff {p : ι → Prop} [DecidablePred p]
    (h : ∀ k ∈ l, ¬ p k → T c k = T d k) :
    (l.filter p).map (T c) ≤ (l.filter p).map (T d) ↔ l.map (T c) ≤ l.map (T d) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    have ih := ih fun k hk ↦ h k (List.mem_cons_of_mem _ hk)
    by_cases hk : p k
    · rw [List.filter_cons_of_pos (by simp [hk])]
      simp only [List.map_cons, List.cons_le_cons_iff', ih]
    · have he := h k List.mem_cons_self hk
      rw [List.filter_cons_of_neg (by simp [hk])]
      simp only [List.map_cons, List.cons_le_cons_iff', ih, he, lt_irrefl, true_and, false_or]

/-- A candidate is the sole survivor iff its violations along the list are lexicographically
least, strictly. -/
theorem filtration_eq_singleton_iff :
    filtration T s l = {c} ↔ c ∈ s ∧ ∀ d ∈ s, d ≠ c → l.map (T c) < l.map (T d) := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, h⟩ ↦ ?_⟩
  · have hc : c ∈ filtration T s l := h ▸ Finset.mem_singleton_self c
    refine ⟨filtration_subset hc, fun d hd hne ↦ ?_⟩
    have hd' : d ∉ filtration T s l := h ▸ fun hd' ↦ hne (Finset.mem_singleton.1 hd')
    rw [mem_filtration, not_and, not_forall₂] at hd'
    obtain ⟨e, he, hlt⟩ := hd' hd
    exact ((mem_filtration.1 hc).2 e he).trans_lt (not_le.1 hlt)
  · have hc' : c ∈ filtration T s l := mem_filtration.2 ⟨hc, fun d hd ↦ by
      rcases eq_or_ne d c with rfl | hne
      exacts [le_rfl, (h d hd hne).le]⟩
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hc', fun d hd ↦ by_contra fun hne ↦ ?_⟩
    exact ((mem_filtration.1 hd).2 c hc).not_gt (h d (filtration_subset hd) hne)

/-- A candidate that violates each constraint of the list at least as often as a competitor,
and one of them more often, does not survive: it is harmonically bounded. -/
theorem notMem_filtration_of_forall_le (hc : c ∈ s) (hle : ∀ k ∈ l, T c k ≤ T d k)
    (hlt : ∃ k ∈ l, T c k < T d k) : d ∉ filtration T s l := by
  induction l generalizing s with
  | nil => simp at hlt
  | cons k l ih =>
    rw [filtration_cons]
    intro hd
    have hdk := Finset.mem_argmin.1 (filtration_subset hd)
    have hck : T c k = T d k := le_antisymm (hle k List.mem_cons_self) (hdk.2 c hc)
    refine ih (Finset.mem_argmin.2 ⟨hc, fun b hb ↦ hck ▸ hdk.2 b hb⟩)
      (fun j hj ↦ hle j (List.mem_cons_of_mem _ hj)) ?_ hd
    obtain ⟨j, hj, hjlt⟩ := hlt
    rcases List.mem_cons.1 hj with rfl | hj
    · exact absurd hjlt hck.not_lt
    · exact ⟨j, hj, hjlt⟩

/-- No Dead Man Walking ([merchant-prince-2022]): a candidate that survives filtration along
a list `l`, such as a whole ranking, and also along a list `l₁`, survives along `l₁` followed
by the constraints of `l` that are not in `l₁`. A possible optimum that passes a prefix is
selected by some completion of the prefix. -/
theorem mem_filtration_append_filter [DecidableEq ι] (hl : c ∈ filtration T s l)
    (hl₁ : c ∈ filtration T s l₁) : c ∈ filtration T s (l₁ ++ l.filter (· ∉ l₁)) := by
  rw [filtration_append, mem_filtration]
  refine ⟨hl₁, fun d hd ↦ ?_⟩
  rw [map_filter_le_map_filter_iff fun k _ hk ↦
    apply_eq_of_mem_filtration hl₁ hd (not_not.1 hk)]
  exact (mem_filtration.1 hl).2 d (filtration_subset hd)

/-! ### Evaluation along a list of constraints -/

section Eval

variable {F : Constraint C} {Fs Gs : List (Constraint C)}

/-- Eval: the candidates of `s` that are optimal under the constraints `Fs`, most dominant first.
It is filtration with each constraint counting its own violations. -/
def Constraint.eval (s : Finset C) (Fs : List (Constraint C)) : Finset C :=
  filtration Function.eval s Fs

@[simp] theorem Constraint.eval_nil : Constraint.eval s [] = s := rfl

theorem Constraint.eval_cons :
    Constraint.eval s (F :: Fs) = Constraint.eval (s.argmin F) Fs := rfl

theorem Constraint.eval_append :
    Constraint.eval s (Fs ++ Gs) = Constraint.eval (Constraint.eval s Fs) Gs :=
  filtration_append

theorem Constraint.eval_subset : Constraint.eval s Fs ⊆ s := filtration_subset

/-- A candidate that does strictly best on the most dominant constraint is the sole winner. -/
theorem Constraint.eval_cons_eq_singleton (hc : c ∈ s) (h : ∀ d ∈ s, d ≠ c → F c < F d) :
    Constraint.eval s (F :: Fs) = {c} :=
  filtration_cons_eq_singleton hc h

/-- A candidate is optimal under the constraints iff its violations along the list are
lexicographically at most every candidate's. -/
theorem Constraint.mem_eval :
    c ∈ Constraint.eval s Fs ↔ c ∈ s ∧ ∀ d ∈ s, Fs.map (· c) ≤ Fs.map (· d) :=
  mem_filtration

/-- A candidate is the sole winner iff its violations along the list are lexicographically
strictly below every other candidate's. -/
theorem Constraint.eval_eq_singleton_iff :
    Constraint.eval s Fs = {c} ↔ c ∈ s ∧ ∀ d ∈ s, d ≠ c → Fs.map (· c) < Fs.map (· d) :=
  filtration_eq_singleton_iff

theorem Constraint.eval_cons_of_forall_eq (h : ∀ c ∈ s, ∀ d ∈ s, F c = F d) :
    Constraint.eval s (F :: Fs) = Constraint.eval s Fs :=
  filtration_cons_of_forall_eq h

/-- Constraints that rate every candidate alike, ranked above the others, do not change the
winners. -/
theorem Constraint.eval_append_of_forall_eq (h : ∀ F ∈ Fs, ∀ c ∈ s, ∀ d ∈ s, F c = F d) :
    Constraint.eval s (Fs ++ Gs) = Constraint.eval s Gs :=
  filtration_append_of_forall_eq h

/-- A constraint on which the candidates agree chooses among them at no rank. -/
theorem Constraint.eval_append_cons_of_forall_eq (h : ∀ c ∈ s, ∀ d ∈ s, F c = F d) :
    Constraint.eval s (Fs ++ F :: Gs) = Constraint.eval s (Fs ++ Gs) := by
  rw [eval_append, eval_append,
    eval_cons_of_forall_eq fun c hc d hd ↦ h c (eval_subset hc) d (eval_subset hd)]

/-- If some candidate satisfies every constraint ranked above the others, so does every
winner. -/
theorem Constraint.eq_zero_of_mem_eval_append (hc : c ∈ Constraint.eval s (Fs ++ Gs))
    (hd : d ∈ s) (h0 : ∀ F ∈ Fs, F d = 0) : ∀ F ∈ Fs, F c = 0 :=
  eq_zero_of_mem_filtration_append hc hd h0

/-- A candidate that violates each constraint at least as often as a competitor, and one of
them more often, is not optimal. -/
theorem Constraint.notMem_eval_of_forall_le (hc : c ∈ s) (hle : ∀ F ∈ Fs, F c ≤ F d)
    (hlt : ∃ F ∈ Fs, F c < F d) : d ∉ Constraint.eval s Fs :=
  notMem_filtration_of_forall_le hc hle hlt

/-! ### Candidates named by labels -/

variable {L : Type*} {cand : L → C} {labels : Finset L}

/-- Eval over candidates named by labels: the labels in `labels` whose candidates, `cand l` for
the label `l`, are optimal under the constraints `Fs`. -/
def Constraint.evalOn (cand : L → C) (labels : Finset L) (Fs : List (Constraint C)) : Finset L :=
  Constraint.eval labels (Fs.map (Constraint.comap cand))

theorem Constraint.evalOn_append :
    Constraint.evalOn cand labels (Fs ++ Gs) =
      Constraint.evalOn cand (Constraint.evalOn cand labels Fs) Gs := by
  rw [evalOn, List.map_append, eval_append]
  rfl

theorem Constraint.evalOn_append_cons_of_forall_eq
    (h : ∀ x ∈ labels, ∀ y ∈ labels, F (cand x) = F (cand y)) :
    Constraint.evalOn cand labels (Fs ++ F :: Gs) = Constraint.evalOn cand labels (Fs ++ Gs) := by
  simp only [evalOn, List.map_append, List.map_cons]
  exact eval_append_cons_of_forall_eq h

/-! ### Constraints read at several loci -/

variable {κ : Type*} {loci : List κ} {t : Finset κ} {Hs Ks : List (κ → Constraint C)}
  {H : κ → Constraint C} {i : κ} {x y : L}

/-- The *recursions* of a hierarchy whose constraints are read at each of the loci: a copy of the
hierarchy for each locus, the copies ranked in the order of the loci. -/
def Constraint.recursions (loci : List κ) (Hs : List (κ → Constraint C)) : List (Constraint C) :=
  loci.flatMap fun i ↦ Hs.map (· i)

/-- The *summation* of a hierarchy whose constraints are read at each of the loci: each
constraint counts its violations at all the loci. -/
def Constraint.summation (t : Finset κ) (Hs : List (κ → Constraint C)) : List (Constraint C) :=
  Hs.map fun H ↦ ∑ i ∈ t, H i

theorem Constraint.recursions_cons :
    recursions (i :: loci) Hs = Hs.map (· i) ++ recursions loci Hs := rfl

theorem Constraint.summation_append :
    summation t (Hs ++ Ks) = summation t Hs ++ summation t Ks := List.map_append

theorem Constraint.recursions_map_comap (f : L → C) :
    (recursions loci Hs).map (comap f) = recursions loci (Hs.map fun H i ↦ (H i).comap f) := by
  simp only [recursions, List.map_flatMap, List.map_map]
  rfl

theorem Constraint.summation_map_comap (f : L → C) :
    (summation t Hs).map (comap f) = summation t (Hs.map fun H i ↦ (H i).comap f) := by
  simp only [summation, List.map_map]
  exact List.map_congr_left fun H _ ↦ funext fun c ↦ by simp [comap, Finset.sum_apply]

/-- The first locus chooses first: the winners under the recursions of a hierarchy are the
winners at the later loci among the winners at the first. -/
theorem Constraint.eval_recursions_cons :
    eval s (recursions (i :: loci) Hs) = eval (eval s (Hs.map (· i))) (recursions loci Hs) := by
  rw [recursions_cons, eval_append]

theorem Constraint.eval_recursions_cons_subset :
    eval s (recursions (i :: loci) Hs) ⊆ eval s (Hs.map (· i)) :=
  eval_recursions_cons.trans_subset eval_subset

theorem Constraint.evalOn_recursions_cons_subset :
    evalOn cand labels (recursions (i :: loci) Hs) ⊆ evalOn cand labels (Hs.map (· i)) := by
  rw [evalOn, recursions_map_comap, evalOn, List.map_map]
  refine eval_recursions_cons_subset.trans_eq ?_
  rw [List.map_map]
  rfl

/-- Under summation, if some candidate satisfies every constraint ranked above the others at
every locus, so does every winner. -/
theorem Constraint.eq_zero_of_mem_eval_summation_append
    (hc : c ∈ eval s (summation t (Hs ++ Ks))) (hd : d ∈ s)
    (h0 : ∀ H ∈ Hs, ∀ i ∈ t, H i d = 0) : ∀ H ∈ Hs, ∀ i ∈ t, H i c = 0 := by
  rw [summation_append] at hc
  have key := eq_zero_of_mem_eval_append hc hd (by
    simp only [summation, List.mem_map]
    rintro _ ⟨H, hH, rfl⟩
    simpa [Finset.sum_apply, Finset.sum_eq_zero_iff] using h0 H hH)
  intro H hH
  simpa [Finset.sum_apply, Finset.sum_eq_zero_iff] using key _ (List.mem_map.2 ⟨H, hH, rfl⟩)

theorem Constraint.notMem_eval_summation_append (hd : d ∈ s)
    (h0 : ∀ H ∈ Hs, ∀ i ∈ t, H i d = 0) (hH : H ∈ Hs) (hi : i ∈ t) (hc : H i c ≠ 0) :
    c ∉ eval s (summation t (Hs ++ Ks)) := fun h ↦
  hc (eq_zero_of_mem_eval_summation_append h hd h0 H hH i hi)

theorem Constraint.notMem_evalOn_summation_append (hx : x ∈ labels)
    (h0 : ∀ H ∈ Hs, ∀ i ∈ t, H i (cand x) = 0) (hH : H ∈ Hs) (hi : i ∈ t)
    (hy : H i (cand y) ≠ 0) : y ∉ evalOn cand labels (summation t (Hs ++ Ks)) := by
  rw [evalOn, summation_map_comap, List.map_append]
  exact notMem_eval_summation_append hx (by simpa using h0) (List.mem_map_of_mem hH) hi hy

end Eval

end OptimalityTheory
