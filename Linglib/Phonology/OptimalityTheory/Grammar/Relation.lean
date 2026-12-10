module

public import Linglib.Phonology.OptimalityTheory.Grammar.Antimatroid
public import Linglib.Phonology.OptimalityTheory.Ranking.LinearExtension

/-!
# The grammar of a relation on the constraints

A relation on the constraints presents a grammar: each related pair is an ERC with one
winner-preferring and one loser-preferring constraint, and the rankings satisfying them all are
the linear extensions of the relation. The feasible sets of the grammar are the sets closed
upward under the relation, and for a transitive antisymmetric relation its ERCs are those in
which every loser-preferring constraint is below a winner-preferring one. Not every grammar with
a ranking is the grammar of a relation.

## Main definitions

* `OptimalityTheory.ERC.ofRel`: the ERCs of a relation, one for each related pair.
* `OptimalityTheory.Grammar.Enumeration.ofRel`: the grammar of a relation on the constraints.

## Main results

* `OptimalityTheory.Grammar.Enumeration.mem_extent_ofRel`: the rankings of the grammar of a
  relation are its linear extensions.
* `OptimalityTheory.Grammar.Enumeration.ofRel_transGen`: a relation and its transitive closure
  present the same grammar.
* `OptimalityTheory.Grammar.Enumeration.isFeasible_ofRel`: the feasible sets of the grammar of a
  relation are the sets closed upward under it.
* `OptimalityTheory.Grammar.Enumeration.mem_intent_ofRel`: the ERCs of the grammar of a transitive
  antisymmetric relation are those in which every loser-preferring constraint is below a
  winner-preferring one.
* `OptimalityTheory.Grammar.Enumeration.ofRel_le_ofWinner_iff`: the grammar of such a relation
  lies below the grammar of a winner iff each of the winner's ERCs holds of the relation.
* `OptimalityTheory.Grammar.Enumeration.exists_notMem_range_ofRel`: over three constraints the
  grammar of the single ERC `(W, W, L)` is the grammar of no relation.

## References

* [N. Merchant, J. Riggle, *OT grammars, beyond partial orders: ERC sets and antimatroids*
  (2016)][merchant-riggle-2016]
* [R. P. Dilworth, *Lattices with unique irreducible decompositions* (1940)][dilworth-1940]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ}

variable [DecidableEq ι] {r : ι → ι → Prop} {σ : Ranking.Enumeration ι n}

/-- The ERCs of a relation: the simple ERC `a ≫ b` for each related pair, which is trivial when
`a = b`. -/
def ERC.ofRel (r : ι → ι → Prop) : Set (ERC ι) :=
  {α | ∃ a b, r a b ∧ simpleERC a b = α}

theorem ERC.forall_mem_ofRel_satisfiedBy_iff :
    (∀ α ∈ ERC.ofRel r, α.SatisfiedBy σ) ↔ σ.IsLinearExtension r := by
  refine ⟨fun h a b hab ↦ (simpleERC_satisfiedBy_toRel_iff a b σ).1 (h _ ⟨a, b, hab, rfl⟩),
    fun h α hα ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := hα
  exact (simpleERC_satisfiedBy_toRel_iff a b σ).2 (h a b hab)

theorem ERC.isSimple_or_isTrivial_of_mem_ofRel {α : ERC ι} (hα : α ∈ ERC.ofRel r) :
    α.IsSimple ∨ α.IsTrivial := by
  obtain ⟨a, b, -, rfl⟩ := hα
  exact simpleERC_isSimple_or_isTrivial a b

/-- The grammar of a relation on the constraints, whose rankings are its linear extensions. -/
def Grammar.Enumeration.ofRel (r : ι → ι → Prop) : Grammar.Enumeration ι n := .ofERCs (ERC.ofRel r)

@[simp] theorem Grammar.Enumeration.mem_extent_ofRel :
    σ ∈ (Grammar.Enumeration.ofRel r).extent ↔ σ.IsLinearExtension r :=
  ERC.forall_mem_ofRel_satisfiedBy_iff

omit [DecidableEq ι] in
/-- An ERC that holds of a relation is satisfied by every ranking extending the relation. -/
theorem ERC.Holds.satisfiedBy {α : ERC ι} (h : α.Holds r) (hσ : σ.IsLinearExtension r) :
    α.SatisfiedBy σ :=
  (ERC.satisfiedBy_iff_holds σ α).2 fun j hj ↦ by
    obtain ⟨i, hi, hij⟩ := h j hj
    have hne : i ≠ j := by rintro rfl; rw [hi] at hj; exact absurd hj (by decide)
    exact ⟨i, hi, hσ.dominates hij hne⟩

theorem Grammar.Enumeration.extent_ofRel [Fintype ι] (r : ι → ι → Prop) [DecidableRel r] :
    (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent =
      ↑(Ranking.Enumeration.linearExtensions (n := n) r) := by
  ext σ
  rw [Grammar.Enumeration.mem_extent_ofRel, Finset.mem_coe,
    Ranking.Enumeration.mem_linearExtensions]

/-- A ranking is the only ranking of the grammar of its own order. -/
theorem Grammar.Enumeration.extent_ofRel_toRel (σ : Ranking.Enumeration ι n) :
    (Grammar.Enumeration.ofRel σ.toRel).extent = {σ} := by
  ext τ
  rw [Grammar.Enumeration.mem_extent_ofRel, Set.mem_singleton_iff,
    Ranking.Enumeration.IsLinearExtension,
    Ranking.Enumeration.toRel_le_toRel_iff, eq_comm]

/-- A relation and its transitive closure present the same grammar, so that the grammar of an
order may be given by the edges of its diagram. -/
theorem Grammar.Enumeration.ofRel_transGen (r : ι → ι → Prop) :
    (Grammar.Enumeration.ofRel (Relation.TransGen r) : Grammar.Enumeration ι n) =
      Grammar.Enumeration.ofRel r :=
  Concept.ext <| Set.ext fun _ ↦ Grammar.Enumeration.mem_extent_ofRel.trans <|
    Iff.trans ⟨fun h a b hab ↦ h a b (.single hab), Ranking.Enumeration.IsLinearExtension.transGen⟩
      Grammar.Enumeration.mem_extent_ofRel.symm

/-- The grammar of a transitive antisymmetric relation has a ranking. -/
theorem Grammar.Enumeration.extent_ofRel_nonempty [Fintype ι] (r : ι → ι → Prop)
    [IsTrans ι r] [Std.Antisymm r] (hn : Fintype.card ι = n := by simp) :
    (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent.Nonempty :=
  (Ranking.Enumeration.exists_isLinearExtension r hn).imp fun _ ↦
    Grammar.Enumeration.mem_extent_ofRel.2

private theorem forall_isFeasible_ofRel_iff [Fintype ι]
    (h : (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent.Nonempty)
    {S : Finset ι} :
    (∀ α ∈ ERC.ofRel r,
        (Grammar.Enumeration.ofERCs {α} : Grammar.Enumeration ι n).IsFeasible (S : Set ι)) ↔
      ∀ a b, r a b → b ∈ S → a ∈ S := by
  obtain ⟨σ, hσ⟩ := h
  have hsat : ∀ α ∈ ERC.ofRel r, ∃ σ : Ranking.Enumeration ι n, ERC.SatisfiedBy σ α :=
    fun α hα ↦ ⟨σ, hσ hα⟩
  refine ⟨fun h a b hrel hbS ↦ ?_, fun h α hα ↦ ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · exact hbS
    · have hα : simpleERC a b ∈ ERC.ofRel r := ⟨a, b, hrel, rfl⟩
      obtain ⟨w, hwS, hwW⟩ :=
        (Grammar.Enumeration.isFeasible_ofERCs_singleton_iff (hsat _ hα) S).mp (h _ hα)
          ⟨b, hbS, simpleERC_apply_L hab⟩
      rwa [(simpleERC_eq_W_iff w).mp hwW] at hwS
  · rw [Grammar.Enumeration.isFeasible_ofERCs_singleton_iff (hsat α hα)]
    obtain ⟨a, b, hrel, rfl⟩ := hα
    rintro ⟨l, hlS, hlL⟩
    have hab : a ≠ b := by rintro rfl; exact simpleERC_self_isTrivial a l hlL
    rw [(simpleERC_eq_L_iff hab l).mp hlL] at hlS
    exact ⟨a, h a b hrel hlS, simpleERC_apply_W⟩

/-- The feasible sets of the grammar of a relation are the sets containing every constraint
that the relation ranks above one of their members: the order ideals of a partial order
([dilworth-1940], [merchant-riggle-2016]). -/
theorem Grammar.Enumeration.isFeasible_ofRel [Fintype ι]
    (h : (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent.Nonempty)
    {S : Set ι} :
    (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).IsFeasible S ↔
      ∀ a b, r a b → b ∈ S → a ∈ S := by
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact (Grammar.Enumeration.isFeasible_ofERCs_iff_forall_singleton_of_simple (E := ERC.ofRel r) h
    (fun _ ↦ ERC.isSimple_or_isTrivial_of_mem_ofRel) S).trans (forall_isFeasible_ofRel_iff h)

/-- The ERCs of the grammar of a transitive antisymmetric relation are those in which every
loser-preferring constraint is below some winner-preferring one. -/
theorem Grammar.Enumeration.mem_intent_ofRel [Fintype ι] [IsTrans ι r] [Std.Antisymm r]
    {α : ERC ι} (hn : Fintype.card ι = n := by simp) :
    α ∈ (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).intent ↔ α.Holds r := by
  have h := Grammar.Enumeration.extent_ofRel_nonempty (n := n) r hn
  rw [Grammar.Enumeration.mem_intent_iff_forall_isFeasible]
  refine ⟨fun H j hj ↦ ?_, fun H S hS l hl hL ↦ ?_⟩
  · obtain ⟨w, hw, hW⟩ := H {a | a = j ∨ r a j}
      ((Grammar.Enumeration.isFeasible_ofRel h).2 fun a b hab hb ↦
        hb.elim (fun e ↦ .inr (e ▸ hab)) fun hbj ↦ .inr (_root_.trans hab hbj)) j (.inl rfl) hj
    exact ⟨w, hW, hw.resolve_left fun e ↦ by rw [e, hj] at hW; exact absurd hW (by decide)⟩
  · obtain ⟨i, hi, hij⟩ := H l hL
    exact ⟨i, (Grammar.Enumeration.isFeasible_ofRel h).1 hS i l hij hl, hi⟩

omit [DecidableEq ι] in
/-- An ERC holds of a transitive antisymmetric relation, such as a partial order on the
constraints, iff every ranking extending the relation satisfies it. -/
theorem ERC.holds_iff_forall_satisfiedBy [Fintype ι] [IsTrans ι r] [Std.Antisymm r]
    {α : ERC ι} (hn : Fintype.card ι = n := by simp) :
    α.Holds r ↔ ∀ σ : Ranking.Enumeration ι n, σ.IsLinearExtension r → α.SatisfiedBy σ := by
  classical
  rw [← Grammar.Enumeration.mem_intent_ofRel hn, ← Concept.upperPolar_extent]
  exact forall_congr' fun σ ↦ by rw [Grammar.Enumeration.mem_extent_ofRel]

/-- The grammar of a diagram lies below the grammar of a winner iff each of the winner's ERCs
holds of the diagram: the winner is optimal under every ranking that extends the diagram. -/
theorem Grammar.Enumeration.ofRel_le_ofWinner_iff [Fintype ι] [IsTrans ι r] [Std.Antisymm r]
    {C : Type*} {T : Tableau C ι} {candidates : Finset C} {w : C}
    (hn : Fintype.card ι = n := by simp) :
    (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n) ≤
        Grammar.Enumeration.ofWinner T candidates w ↔
      ∀ d ∈ candidates, (ercOfProfiles (T w) (T d)).Holds r := by
  rw [Grammar.Enumeration.ofWinner, Concept.le_ofAttributes_iff]
  exact ⟨fun h d hd ↦ (Grammar.Enumeration.mem_intent_ofRel hn).1 (h ⟨d, Finset.mem_coe.2 hd, rfl⟩),
    by rintro h _ ⟨d, hd, rfl⟩; exact (Grammar.Enumeration.mem_intent_ofRel hn).2 (h d hd)⟩

/-- Some grammar with a ranking is the grammar of no relation on the constraints: over three
constraints, the grammar of the ERC `(W, W, L)`, whose rankings share no ranking of two
constraints. -/
theorem Grammar.Enumeration.exists_notMem_range_ofRel :
    ∃ G : Grammar.Enumeration (Fin 3) 3,
      G.extent.Nonempty ∧ G ∉ Set.range Grammar.Enumeration.ofRel := by
  let α : ERC (Fin 3) := ![.W, .W, .L]
  have key : ∀ a b : Fin 3,
      (∀ σ : Ranking.Enumeration (Fin 3) 3, α.SatisfiedBy σ → σ.toRel a b) → a = b := by
    decide +kernel
  refine ⟨.ofERCs {α}, ⟨Equiv.refl _, fun _ h ↦ h ▸ by decide +kernel⟩, ?_⟩
  rintro ⟨r, hr⟩
  have hsub : ∀ a b, r a b → a = b := fun a b hab ↦ key a b fun σ hσ ↦
    Grammar.Enumeration.mem_extent_ofRel.1 (hr ▸ fun _ h ↦ h ▸ hσ) a b hab
  have hmem : Equiv.swap (0 : Fin 3) 2 ∈
      (Grammar.Enumeration.ofRel r : Grammar.Enumeration (Fin 3) 3).extent :=
    Grammar.Enumeration.mem_extent_ofRel.2 fun a b hab ↦ hsub a b hab ▸ le_refl _
  rw [hr] at hmem
  exact absurd (hmem (Set.mem_singleton α)) (by decide +kernel)

end OptimalityTheory
