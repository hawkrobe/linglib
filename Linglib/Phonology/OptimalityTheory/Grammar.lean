module

public import Linglib.Phonology.OptimalityTheory.ElementaryRankingCondition.Antimatroid
public import Linglib.Phonology.OptimalityTheory.Ranking.LinearExtension
public import Linglib.Phonology.OptimalityTheory.Filtration
public import Mathlib.Order.Concept

/-!
# Optimality-theoretic grammars

A set of elementary ranking conditions delimits the rankings that satisfy all of them, and a set
of rankings delimits the conditions that all of them satisfy. An Optimality-theoretic grammar over
`n` constraints is a set of rankings closed under this correspondence together with its
conditions: a formal concept of the satisfaction relation between rankings and ERCs. Its extent is
the set of its rankings and its intent the set of ERCs they all satisfy, so that distinct sets of
conditions can present the same grammar.

Grammars are a complete lattice under inclusion of their rankings, mathlib's concept lattice. The
meet of two grammars has the rankings they share, the join is the least grammar containing the
rankings of both, the top has every ranking, and the bottom is the grammar of all conditions.
The ERCs of the join are those of both grammars, their shared ranking information, and its
feasible sets are the unions of a feasible set of each.

A grammar with a ranking determines an antimatroid on the constraints, whose feasible sets are the
top segments of its rankings, and an ERC belongs to the grammar exactly when every feasible set
containing one of its loser-preferring constraints contains one of its winner-preferring ones.
Merchant and Riggle's correspondence is an order isomorphism between the grammars with a ranking
and the antimatroids on all the constraints. A relation on the constraints presents the grammar
of its linear extensions, whose feasible sets are the sets closed upward under the relation, and
some grammars are presented by no relation.

## Main definitions

* `OptimalityTheory.Grammar.Enumeration`, `OptimalityTheory.Grammar`: the grammars over the
  constraints `ι`.
* `OptimalityTheory.Grammar.Enumeration.ofERCs`: the grammar presented by a set of ERCs.
* `OptimalityTheory.Grammar.Enumeration.toAntimatroid`,
  `OptimalityTheory.Grammar.Enumeration.ofAntimatroid`: the antimatroid of a grammar with a
  ranking and the grammar of an antimatroid.
* `OptimalityTheory.Grammar.Enumeration.antimatroidIso`: the order isomorphism between the
  grammars with a ranking and the antimatroids on all the constraints.
* `OptimalityTheory.Grammar.Enumeration.ofWinner`: the grammar under which a candidate of a
  tableau is optimal.
* `OptimalityTheory.Grammar.Enumeration.ofRel`: the grammar of a relation on the constraints.

## Main results

* `OptimalityTheory.Grammar.Enumeration.mem_intent_iff_forall_isFeasible`: the ERCs of a grammar
  are read off the feasible sets of its antimatroid.
* `OptimalityTheory.Grammar.Enumeration.toAntimatroid_le_toAntimatroid_iff`: a grammar lies below
  another iff its feasible sets are feasible for the other.
* `OptimalityTheory.Grammar.Enumeration.toAntimatroid_sup_isFeasible`: the feasible sets of the
  join of two grammars are the unions of a feasible set of each.
* `OptimalityTheory.Grammar.Enumeration.toAntimatroid_ofRel_isFeasible`: the feasible sets of the
  grammar of a relation are the sets closed upward under it.
* `OptimalityTheory.Grammar.Enumeration.mem_intent_ofRel`: the ERCs of the grammar of a transitive
  antisymmetric relation are those in which every loser-preferring constraint is below a
  winner-preferring one.
* `OptimalityTheory.Grammar.Enumeration.exists_notMem_range_ofRel`: over three constraints the
  grammar of the single ERC `(W, W, L)` is the grammar of no relation.
* `OptimalityTheory.ConstraintSystem.isExtent_setOf_typology`: each class of a typology is the
  set of rankings of a grammar.

## Implementation notes

A grammar need not have a ranking: the grammar of an inconsistent set of conditions is the
bottom of the lattice, where Merchant and Riggle consider consistent sets only. Consistency is the
hypothesis `G.extent.Nonempty` of the statements that need it, and the subtype of the isomorphism.

Antimatroids are ordered by inclusion of their feasible sets. Merchant and Riggle order them by
inclusion of their maximal chains, which is the same order, since every feasible set lies on a
maximal chain.

## References

* [N. Merchant, J. Riggle, *OT grammars, beyond partial orders: ERC sets and antimatroids*
  (2016)][merchant-riggle-2016]
* [R. P. Dilworth, *Lattices with unique irreducible decompositions* (1940)][dilworth-1940]
* [N. Merchant and A. Prince, *The Mother of All Tableaux* (2022)][merchant-prince-2022]
* [A. Prince, *Entailed Ranking Arguments* (2002)][prince-2002]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ}

/-- An *Optimality-theoretic grammar* over the constraints `ι`: a formal concept of the satisfaction
relation between rankings and ERCs. Its extent is the set of its rankings and its intent the set
of ERCs that all of them satisfy. -/
abbrev Grammar.Enumeration (ι : Type*) (n : ℕ) :=
  Concept (Ranking.Enumeration ι n) (ERC ι) ERC.SatisfiedBy

/-- The grammars over the constraints `ι`, with rankings given by the constraints alone. What is
proved of a `Grammar.Enumeration ι n` holds of it. -/
abbrev Grammar (ι : Type*) [Fintype ι] := Grammar.Enumeration ι (Fintype.card ι)

namespace Grammar.Enumeration

variable {E E' : Set (ERC ι)} {σ : Ranking.Enumeration ι n} {G : Grammar.Enumeration ι n}

/-- The grammar presented by a set of ERCs, whose rankings are those satisfying all of them. -/
abbrev ofERCs (E : Set (ERC ι)) : Grammar.Enumeration ι n := Concept.ofAttributes _ E

theorem mem_extent_ofERCs : σ ∈ (ofERCs E).extent ↔ ∀ α ∈ E, α.SatisfiedBy σ := Iff.rfl

theorem coe_linearExtensions [Fintype ι] [DecidableEq ι] (E : Finset (ERC ι)) :
    ((ERC.linearExtensions E : Finset (Ranking.Enumeration ι n)) : Set (Ranking.Enumeration ι n)) =
      (ofERCs (E : Set (ERC ι))).extent := by
  ext σ
  rw [Finset.mem_coe, ERC.mem_linearExtensions, mem_extent_ofERCs]
  rfl

/-- Two sets of ERCs present the same grammar iff the same rankings satisfy them. -/
theorem ofERCs_eq_iff : (ofERCs E : Grammar.Enumeration ι n) = ofERCs E' ↔
    ∀ σ : Ranking.Enumeration ι n, (∀ α ∈ E, α.SatisfiedBy σ) ↔ ∀ α ∈ E', α.SatisfiedBy σ :=
  Concept.extent_injective.eq_iff.symm.trans Set.ext_iff

/-- Over at least one constraint the bottom grammar has no ranking, since no ranking satisfies
the ERC with every constraint loser-preferring. -/
theorem extent_bot [Nonempty ι] : (⊥ : Grammar.Enumeration ι n).extent = ∅ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_
  have h : ERC.SatisfiedBy σ (fun _ ↦ .L) :=
    Concept.extent_subset_extent_iff.2 (bot_le (a := ofERCs {fun _ ↦ .L})) hσ
      (Set.mem_singleton _)
  obtain ⟨w, hw, -⟩ := (ERC.satisfiedBy_iff_dominance σ _).1 h i rfl
  exact absurd hw (by decide)

/-- A grammar over at least one constraint is inconsistent iff it has no ranking. -/
theorem eq_bot_iff_extent [Nonempty ι] : G = ⊥ ↔ G.extent = ∅ :=
  ⟨fun h ↦ h ▸ extent_bot, fun h ↦ Concept.ext (h.trans extent_bot.symm)⟩

/-- Two grammars share no ranking when an ERC of the one and an ERC of the other fuse to an ERC
with an `L` and no `W`. -/
theorem ofERCs_inf_ofERCs_eq_bot [Nonempty ι] {α β : ERC ι} (hα : α ∈ E) (hβ : β ∈ E')
    (h : (α.fuse β).IsContradictory) : (ofERCs E ⊓ ofERCs E' : Grammar.Enumeration ι n) = ⊥ :=
  eq_bot_iff_extent.2 <| Set.eq_empty_of_forall_notMem fun _ ⟨h₁, h₂⟩ ↦
    ERC.not_satisfiedBy_of_isContradictory_fuse h (h₁ hα) (h₂ hβ)

/-! ### The antimatroid of a grammar -/

section Antimatroid

variable [Fintype ι] {H : Grammar.Enumeration ι n} {A : Antimatroid ι}

/-- The antimatroid of a grammar with a ranking: the antimatroid of its conditions, whose feasible
sets are the top segments of its rankings. -/
def toAntimatroid (G : Grammar.Enumeration ι n) (h : G.extent.Nonempty) : Antimatroid ι :=
  ERC.toAntimatroid G.intent (h.imp fun _ hσ _ hα ↦ G.rel_extent_intent hσ hα)

theorem toAntimatroid_isFeasible (h : G.extent.Nonempty) (S : Set ι) :
    (G.toAntimatroid h).IsFeasible S ↔ ∃ σ ∈ G.extent, ∃ k : Fin (n + 1), ↑(σ.take k) = S := by
  rw [toAntimatroid, ERC.toAntimatroid_isFeasible, ← G.lowerPolar_intent]
  rfl

/-- The antimatroid of the grammar that a set of ERCs presents is the antimatroid of the set. -/
theorem toAntimatroid_ofERCs_isFeasible
    (h : (ofERCs E : Grammar.Enumeration ι n).extent.Nonempty) (S : Set ι) :
    ((ofERCs E).toAntimatroid h).IsFeasible S ↔ ERC.IsFeasible n E S :=
  toAntimatroid_isFeasible h S

/-- An ERC belongs to a grammar iff every feasible set that contains one of its loser-preferring
constraints contains one of its winner-preferring constraints. -/
theorem mem_intent_iff_forall_isFeasible (h : G.extent.Nonempty) {α : ERC ι} :
    α ∈ G.intent ↔
      ∀ S, (G.toAntimatroid h).IsFeasible S → ∀ l ∈ S, α l = .L → ∃ w ∈ S, α w = .W := by
  refine ⟨fun hα S hS l hl hL ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨σ, hσ, k, rfl⟩ := (toAntimatroid_isFeasible h S).1 hS
    obtain ⟨w, hw, hd⟩ := (ERC.satisfiedBy_iff_dominance σ α).1 (G.rel_extent_intent hσ hα) l hL
    exact ⟨w, Finset.mem_coe.2 (σ.mem_take_of_dominates hd (Finset.mem_coe.1 hl)), hw⟩
  · rw [← G.upperPolar_extent]
    refine fun σ hσ ↦ (ERC.satisfiedBy_iff_dominance σ α).2 fun l hL ↦ ?_
    obtain ⟨w, hw, hW⟩ := H _ ((toAntimatroid_isFeasible h _).2 ⟨σ, hσ, (σ.symm l).succ, rfl⟩)
      l (by simp) hL
    have hle : (σ.symm w : ℕ) < (σ.symm l : ℕ) + 1 := by simpa using hw
    have hne : w ≠ l := by rintro rfl; rw [hW] at hL; exact absurd hL (by decide)
    exact ⟨w, hW, Fin.lt_def.2 <| lt_of_le_of_ne (Nat.lt_succ_iff.1 hle) fun e ↦
      hne (σ.symm.injective (Fin.ext e))⟩

/-- A grammar lies below another iff each of its feasible sets is feasible for the other. -/
theorem toAntimatroid_le_toAntimatroid_iff (hG : G.extent.Nonempty) (hH : H.extent.Nonempty) :
    G.toAntimatroid hG ≤ H.toAntimatroid hH ↔ G ≤ H := by
  refine ⟨fun h ↦ Concept.extent_subset_extent_iff.1 fun σ hσ ↦ ?_, fun h S hS ↦ ?_⟩
  · rw [← H.lowerPolar_intent]
    exact fun α hα ↦ (ERC.satisfiedBy_iff_forall_isFeasible_take σ).2 (fun k ↦
      Antimatroid.le_def.1 h _ ((toAntimatroid_isFeasible hG _).2 ⟨σ, hσ, k, rfl⟩)) α hα
  · obtain ⟨σ, hσ, k, rfl⟩ := (toAntimatroid_isFeasible hG S).1 hS
    exact (toAntimatroid_isFeasible hH _).2 ⟨σ, Concept.extent_subset_extent_iff.2 h hσ, k, rfl⟩

private theorem mem_intent_of_forall_notMem [DecidableEq ι] (hG : G.extent.Nonempty)
    {τ : Ranking.Enumeration ι n} {k : Fin (n + 1)} {x : ι} (hxk : x ∈ τ.take k)
    (hx : ∀ F, (G.toAntimatroid hG).IsFeasible F → F ⊆ ↑(τ.take k) → x ∉ F) :
    (fun c ↦ if c = x then .L else if τ.Dominates x c then .W else .e : ERC ι) ∈ G.intent := by
  rw [mem_intent_iff_forall_isFeasible hG]
  intro F hF l hl hL
  obtain rfl : l = x := by
    by_contra hne
    simp only [hne, ↓reduceIte] at hL
    split_ifs at hL
  by_contra hno
  refine hx F hF (fun w hw ↦ ?_) hl
  rw [Finset.mem_coe, Ranking.Enumeration.mem_take]
  rw [Ranking.Enumeration.mem_take] at hxk
  rcases eq_or_ne w l with rfl | hwl
  · exact hxk
  · have hle := Fin.le_def.1 (not_lt.1 fun hd : τ.Dominates l w ↦
      hno ⟨w, hw, by simp only [hwl, hd, ↓reduceIte]⟩)
    omega

/-- The feasible sets of the join of two grammars are the unions of a feasible set of the one
with a feasible set of the other, the shared ranking information of the two
([merchant-riggle-2016]). -/
theorem toAntimatroid_sup_isFeasible (hG : G.extent.Nonempty) (hH : H.extent.Nonempty)
    (h : (G ⊔ H).extent.Nonempty) (U : Set ι) :
    ((G ⊔ H).toAntimatroid h).IsFeasible U ↔ ∃ S T, (G.toAntimatroid hG).IsFeasible S ∧
      (H.toAntimatroid hH).IsFeasible T ∧ S ∪ T = U := by
  classical
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨τ, hτ, k, rfl⟩ := (toAntimatroid_isFeasible h U).1 hU
    refine ⟨⋃₀ {F | (G.toAntimatroid hG).IsFeasible F ∧ F ⊆ ↑(τ.take k)},
      ⋃₀ {F | (H.toAntimatroid hH).IsFeasible F ∧ F ⊆ ↑(τ.take k)},
      Antimatroid.isFeasible_sUnion _ (Set.toFinite _) (by rintro _ ⟨hF, -⟩; exact hF),
      Antimatroid.isFeasible_sUnion _ (Set.toFinite _) (by rintro _ ⟨hF, -⟩; exact hF),
      (Set.union_subset (Set.sUnion_subset (by rintro _ ⟨-, hF⟩; exact hF))
        (Set.sUnion_subset (by rintro _ ⟨-, hF⟩; exact hF))).antisymm fun x hx ↦ ?_⟩
    by_contra hxST
    have hα := mem_intent_of_forall_notMem hG (Finset.mem_coe.1 hx) fun F hF hFU hxF ↦
      hxST (.inl ⟨F, ⟨hF, hFU⟩, hxF⟩)
    have hβ := mem_intent_of_forall_notMem hH (Finset.mem_coe.1 hx) fun F hF hFU hxF ↦
      hxST (.inr ⟨F, ⟨hF, hFU⟩, hxF⟩)
    obtain ⟨w, hw, hd⟩ := (ERC.satisfiedBy_iff_dominance τ _).1
      ((G ⊔ H).rel_extent_intent hτ (by rw [Concept.intent_sup]; exact ⟨hα, hβ⟩)) x
      (by simp only [↓reduceIte])
    split_ifs at hw with h₁ h₂
    exact lt_asymm hd h₂
  · rintro ⟨S, T, hS, hT, rfl⟩
    exact ((G ⊔ H).toAntimatroid h).union_closed _ _
      (Antimatroid.le_def.1 ((toAntimatroid_le_toAntimatroid_iff hG h).2 le_sup_left) S hS)
      (Antimatroid.le_def.1 ((toAntimatroid_le_toAntimatroid_iff hH h).2 le_sup_right) T hT)

/-- The grammar of an antimatroid, presented by the ERCs of its rooted circuits. -/
noncomputable def ofAntimatroid (A : Antimatroid ι) : Grammar.Enumeration ι n :=
  ofERCs (ERC.ofAntimatroid A)

/-- The rankings of the grammar of an antimatroid on all the constraints are those whose top
segments are feasible. -/
theorem mem_extent_ofAntimatroid (hE : A.E = Set.univ) :
    σ ∈ (ofAntimatroid A).extent ↔ ∀ k, A.IsFeasible ↑(σ.take k) :=
  mem_extent_ofERCs.trans (ERC.satisfiedBy_ofAntimatroid_iff hE σ)

theorem extent_ofAntimatroid_nonempty (hn : Fintype.card ι = n) (hE : A.E = Set.univ) :
    (ofAntimatroid A : Grammar.Enumeration ι n).extent.Nonempty :=
  (ERC.exists_satisfiedBy_ofAntimatroid hn hE).imp fun _ h ↦ mem_extent_ofERCs.2 h

/-- An antimatroid on all the constraints is the antimatroid of its grammar. -/
theorem toAntimatroid_ofAntimatroid (hn : Fintype.card ι = n) (hE : A.E = Set.univ) :
    (ofAntimatroid A : Grammar.Enumeration ι n).toAntimatroid
      (extent_ofAntimatroid_nonempty hn hE) = A :=
  Antimatroid.ext hE.symm <| funext fun S ↦ propext <|
    (toAntimatroid_ofERCs_isFeasible _ S).trans (ERC.isFeasible_ofAntimatroid_iff hn hE S)

/-- A grammar with a ranking is the grammar of its antimatroid. -/
theorem ofAntimatroid_toAntimatroid (h : G.extent.Nonempty) :
    ofAntimatroid (G.toAntimatroid h) = G :=
  Concept.ext <| Set.ext fun σ ↦ (mem_extent_ofAntimatroid rfl).trans <|
    (ERC.satisfiedBy_iff_forall_isFeasible_take σ).symm.trans <| by
      rw [← G.lowerPolar_intent]; rfl

/-- The grammars with a ranking are order isomorphic to the antimatroids on all the constraints,
a grammar going to the antimatroid of the top segments of its rankings
([merchant-riggle-2016]). -/
noncomputable def antimatroidIso (hn : Fintype.card ι = n) :
    {G : Grammar.Enumeration ι n // G.extent.Nonempty} ≃o
      {A : Antimatroid ι // A.E = Set.univ} where
  toFun G := ⟨G.val.toAntimatroid G.property, rfl⟩
  invFun A := ⟨ofAntimatroid A.val, extent_ofAntimatroid_nonempty hn A.property⟩
  left_inv G := Subtype.ext (ofAntimatroid_toAntimatroid G.property)
  right_inv A := Subtype.ext (toAntimatroid_ofAntimatroid hn A.property)
  map_rel_iff' {G H} := toAntimatroid_le_toAntimatroid_iff G.property H.property

@[simp] theorem coe_antimatroidIso_apply (hn : Fintype.card ι = n)
    (G : {G : Grammar.Enumeration ι n // G.extent.Nonempty}) :
    (antimatroidIso hn G : Antimatroid ι) = G.val.toAntimatroid G.property :=
  rfl

@[simp] theorem coe_antimatroidIso_symm_apply (hn : Fintype.card ι = n)
    (A : {A : Antimatroid ι // A.E = Set.univ}) :
    ((antimatroidIso hn).symm A : Grammar.Enumeration ι n) = ofAntimatroid A.val :=
  rfl

end Antimatroid

end Grammar.Enumeration

/-! ### The grammar of a winner -/

section Winner

variable {C : Type*} {T : Tableau C ι} {candidates : Finset C} {w : C}
  {σ : Ranking.Enumeration ι n}

/-- The grammar of a winner among the candidates of a tableau, presented by its ERC against each
candidate. `T c k` is the number of violations of the constraint `k` by the candidate `c`. -/
def Grammar.Enumeration.ofWinner (T : Tableau C ι) (candidates : Finset C)
    (w : C) : Grammar.Enumeration ι n :=
  .ofERCs ((fun l ↦ ercOfProfiles (T w) (T l)) '' candidates)

/-- The rankings of the grammar of a winner are those under which it is optimal. -/
theorem Grammar.Enumeration.mem_extent_ofWinner (hw : w ∈ candidates) :
    σ ∈ (Grammar.Enumeration.ofWinner T candidates w).extent ↔
      w ∈ filtration T candidates (List.ofFn σ) := by
  rw [← Ranking.Enumeration.optimal_eq_filtration, σ.mem_optimal_iff_satisfiedBy,
    and_iff_right hw]
  exact ⟨fun h l hl ↦ h ⟨l, Finset.mem_coe.2 hl, rfl⟩, by rintro h _ ⟨l, hl, rfl⟩; exact h l hl⟩

/-- Two winners are optimal together under no ranking when an ERC of the one and an ERC of the
other fuse to an ERC with an `L` and no `W`. -/
theorem Grammar.Enumeration.ofWinner_inf_ofWinner_eq_bot [Nonempty ι] {C' : Type*}
    {T' : Tableau C' ι} {candidates' : Finset C'} {w' : C'} {d : C} {d' : C'}
    (hd : d ∈ candidates) (hd' : d' ∈ candidates')
    (h : ((ercOfProfiles (T w) (T d)).fuse
      (ercOfProfiles (T' w') (T' d'))).IsContradictory) :
    (Grammar.Enumeration.ofWinner T candidates w ⊓
      Grammar.Enumeration.ofWinner T' candidates' w' : Grammar.Enumeration ι n) =
      ⊥ :=
  Grammar.Enumeration.ofERCs_inf_ofERCs_eq_bot ⟨d, Finset.mem_coe.2 hd, rfl⟩
    ⟨d', Finset.mem_coe.2 hd', rfl⟩ h

end Winner

/-! ### The grammars of a typology -/

/-- Each class of a typology is the set of rankings of a grammar: the rankings with a given
language are those satisfying its ERC grammar ([merchant-prince-2022]). -/
theorem ConstraintSystem.isExtent_setOf_typology {I O ι : Type*} (S : ConstraintSystem I O ι)
    (r : Ranking.Enumeration ι n) : Order.IsExtent ERC.SatisfiedBy {r' | S.typology r r'} :=
  ⟨S.ercGrammar r, Set.ext fun _ ↦
    ConstraintSystem.forall_ercGrammar_satisfiedBy_iff.trans eq_comm⟩

/-! ### The grammar of a relation

Each related pair of a relation on the constraints is a simple ERC, and the rankings satisfying
them all are the linear extensions of the relation. -/

section Rel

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
    (∀ α ∈ ERC.ofRel r, ERC.IsFeasible n {α} (S : Set ι)) ↔
      ∀ a b, r a b → b ∈ S → a ∈ S := by
  obtain ⟨σ, hσ⟩ := h
  have hsat : ∀ α ∈ ERC.ofRel r, ∃ σ : Ranking.Enumeration ι n, ERC.SatisfiedBy σ α :=
    fun α hα ↦ ⟨σ, hσ hα⟩
  refine ⟨fun h a b hrel hbS ↦ ?_, fun h α hα ↦ ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · exact hbS
    · have hα : simpleERC a b ∈ ERC.ofRel r := ⟨a, b, hrel, rfl⟩
      obtain ⟨w, hwS, hwW⟩ := (ERC.isFeasible_singleton_iff (hsat _ hα) S).mp (h _ hα)
        ⟨b, hbS, simpleERC_apply_L hab⟩
      rwa [(simpleERC_eq_W_iff w).mp hwW] at hwS
  · rw [ERC.isFeasible_singleton_iff (hsat α hα)]
    obtain ⟨a, b, hrel, rfl⟩ := hα
    rintro ⟨l, hlS, hlL⟩
    have hab : a ≠ b := by rintro rfl; exact simpleERC_self_isTrivial a l hlL
    rw [(simpleERC_eq_L_iff hab l).mp hlL] at hlS
    exact ⟨a, h a b hrel hlS, simpleERC_apply_W⟩

/-- The feasible sets of the grammar of a relation are the sets containing every constraint
that the relation ranks above one of their members: the order ideals of a partial order
([dilworth-1940], [merchant-riggle-2016]). -/
theorem Grammar.Enumeration.toAntimatroid_ofRel_isFeasible [Fintype ι]
    (h : (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).extent.Nonempty)
    {S : Set ι} :
    ((Grammar.Enumeration.ofRel r).toAntimatroid h).IsFeasible S ↔
      ∀ a b, r a b → b ∈ S → a ∈ S := by
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  refine (Grammar.Enumeration.toAntimatroid_ofERCs_isFeasible (E := ERC.ofRel r) h _).trans ?_
  rw [ERC.isFeasible_iff_forall_singleton_of_simple h
    fun _ ↦ ERC.isSimple_or_isTrivial_of_mem_ofRel]
  exact forall_isFeasible_ofRel_iff h

/-- The ERCs of the grammar of a transitive antisymmetric relation are those in which every
loser-preferring constraint is below some winner-preferring one. -/
theorem Grammar.Enumeration.mem_intent_ofRel [Fintype ι] [IsTrans ι r] [Std.Antisymm r]
    {α : ERC ι} (hn : Fintype.card ι = n := by simp) :
    α ∈ (Grammar.Enumeration.ofRel r : Grammar.Enumeration ι n).intent ↔ α.Holds r := by
  have h := Grammar.Enumeration.extent_ofRel_nonempty (n := n) r hn
  rw [Grammar.Enumeration.mem_intent_iff_forall_isFeasible h]
  refine ⟨fun H j hj ↦ ?_, fun H S hS l hl hL ↦ ?_⟩
  · obtain ⟨w, hw, hW⟩ := H {a | a = j ∨ r a j}
      ((Grammar.Enumeration.toAntimatroid_ofRel_isFeasible h).2 fun a b hab hb ↦
        hb.elim (fun e ↦ .inr (e ▸ hab)) fun hbj ↦ .inr (_root_.trans hab hbj)) j (.inl rfl) hj
    exact ⟨w, hW, hw.resolve_left fun e ↦ by rw [e, hj] at hW; exact absurd hW (by decide)⟩
  · obtain ⟨i, hi, hij⟩ := H l hL
    exact ⟨i, (Grammar.Enumeration.toAntimatroid_ofRel_isFeasible h).1 hS i l hij hl, hi⟩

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

end Rel

end OptimalityTheory
