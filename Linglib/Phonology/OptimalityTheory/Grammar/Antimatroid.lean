module

public import Linglib.Phonology.OptimalityTheory.Grammar.Basic
public import Linglib.Core.Combinatorics.Antimatroid
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Grammars and antimatroids

A set of constraints is feasible for a grammar when it is the set of the top `k` constraints of
one of the grammar's rankings. The rankings of a grammar are those whose top segments are all
feasible, its ERCs are those of which every feasible set containing a loser-preferring constraint
contains a winner-preferring one, and one grammar lies below another exactly when its feasible
sets are feasible for the other.

The feasible sets of a grammar with a ranking form an antimatroid on the constraints, and an
antimatroid determines a grammar, presented by one ERC for each of its rooted circuits. Merchant
and Riggle's correspondence between consistent sets of ERCs and antimatroids is an order
isomorphism between the grammars with a ranking and the antimatroids on all the constraints. The
feasible sets of the join of two grammars are the unions of a feasible set of each.

## Main definitions

* `OptimalityTheory.Grammar.Enumeration.IsFeasible`: a set of constraints is a top segment of a
  ranking of the grammar.
* `OptimalityTheory.Grammar.Enumeration.toAntimatroid`: the antimatroid of a grammar with a
  ranking.
* `OptimalityTheory.ERC.ofRootedCircuit`, `OptimalityTheory.ERC.ofAntimatroid`: the ERC of a
  rooted circuit and the ERCs of an antimatroid.
* `OptimalityTheory.Grammar.Enumeration.ofAntimatroid`: the grammar of an antimatroid.
* `OptimalityTheory.Grammar.Enumeration.antimatroidIso`: the order isomorphism between the
  grammars with a ranking and the antimatroids on all the constraints.

## Main results

* `OptimalityTheory.Grammar.Enumeration.mem_extent_iff_forall_isFeasible_take`: the rankings of a
  grammar are those whose top segments are feasible.
* `OptimalityTheory.Grammar.Enumeration.mem_intent_iff_forall_isFeasible`: the ERCs of a grammar
  are read off its feasible sets.
* `OptimalityTheory.Grammar.Enumeration.le_iff_forall_isFeasible`: a grammar lies below another
  iff its feasible sets are feasible for the other.
* `OptimalityTheory.Grammar.Enumeration.IsFeasible.union`: the union of two feasible sets is
  feasible.
* `OptimalityTheory.Grammar.Enumeration.isFeasible_sup`: the feasible sets of the join of two
  grammars are the unions of a feasible set of each.
* `OptimalityTheory.Grammar.Enumeration.mem_extent_ofAntimatroid`: the rankings of the grammar of
  an antimatroid are those whose top segments are feasible in it.
* `OptimalityTheory.Grammar.Enumeration.isFeasible_ofERCs_iff_forall_singleton_of_simple`: for
  ERCs that each rank one constraint over one other, the feasible sets are those feasible for
  each ERC alone, which
  `OptimalityTheory.Grammar.Enumeration.exists_forall_isFeasible_singleton_not_isFeasible` shows
  is not so for all ERCs.

## Implementation notes

* Feasibility is a property of the grammar and not of a set of ERCs presenting it, so the round
  trip from a grammar through its antimatroid is an equality of grammars. The ERCs of the
  antimatroid of a set of ERCs need not be that set, since the rooted circuits of a chain include
  its transitive edges.
* Rankings of a grammar are built by sorting the constraints by a key into a lexicographic
  product, and the union of two feasible sets is shown feasible by merging two rankings.
* Antimatroids carry a ground set, as mathlib's `Matroid` does; the inverse laws assume it is
  every constraint, which is the setting of Merchant and Riggle. They order antimatroids by
  inclusion of their maximal chains, which is the order by inclusion of feasible sets used here,
  since every feasible set lies on a maximal chain.

## References

* [N. Merchant, J. Riggle, *OT grammars, beyond partial orders: ERC sets and antimatroids*
  (2016)][merchant-riggle-2016]
* [B. L. Dietrich, *A circuit set characterization of antimatroids* (1987)][dietrich-1987]
-/

@[expose] public section

namespace OptimalityTheory

variable {ι : Type*} {n : ℕ} {A : Antimatroid ι}

/-! ### The ERCs of an antimatroid -/

namespace ERC

open Classical in
/-- The ERC of a rooted circuit has the other members of its carrier as winners, its root as
loser, and the constraints outside the carrier as neutral. -/
noncomputable def ofRootedCircuit {A : Antimatroid ι} (rc : A.RootedCircuit) :
    ERC ι :=
  fun k ↦ if k ∈ rc.carrier ∧ k ≠ rc.root then .W else if k = rc.root then .L else .e

/-- The ERCs of an antimatroid, one for each of its rooted circuits. -/
noncomputable def ofAntimatroid (A : Antimatroid ι) : Set (ERC ι) :=
  Set.range (ofRootedCircuit (A := A))

@[simp] theorem ofRootedCircuit_eq_L_iff (rc : A.RootedCircuit) (k : ι) :
    ofRootedCircuit rc k = .L ↔ k = rc.root := by
  unfold ofRootedCircuit; grind

@[simp] theorem ofRootedCircuit_eq_W_iff (rc : A.RootedCircuit) (k : ι) :
    ofRootedCircuit rc k = .W ↔ k ∈ rc.carrier ∧ k ≠ rc.root := by
  unfold ofRootedCircuit; grind

theorem ofRootedCircuit_eq_simpleERC [DecidableEq ι] (rc : A.RootedCircuit) {w l : ι}
    (hcarrier : rc.carrier = {w, l}) (hroot : rc.root = l) (hwl : w ≠ l) :
    ofRootedCircuit rc = simpleERC w l := by
  funext k
  simp only [ofRootedCircuit, simpleERC, hcarrier, hroot, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  by_cases hkw : k = w <;> by_cases hkl : k = l <;> simp_all

end ERC

namespace Grammar.Enumeration

open ERC

variable {G H : Grammar.Enumeration ι n} {E : Set (ERC ι)} {S T : Set ι}
  {r : Ranking.Enumeration ι n}

/-! ### The feasible sets of a grammar -/

/-- A set of constraints is feasible for a grammar when it is the set of the top `k` constraints
of one of its rankings. -/
def IsFeasible (G : Grammar.Enumeration ι n) (S : Set ι) : Prop :=
  ∃ r ∈ G.extent, ∃ k : Fin (n + 1), ↑(r.take k) = S

theorem isFeasible_take (hr : r ∈ G.extent) (k : Fin (n + 1)) : G.IsFeasible ↑(r.take k) :=
  ⟨r, hr, k, rfl⟩

theorem IsFeasible.mono (h : G ≤ H) (hS : G.IsFeasible S) : H.IsFeasible S := by
  obtain ⟨r, hr, k, hk⟩ := hS
  exact ⟨r, Concept.extent_subset_extent_iff.2 h hr, k, hk⟩

/-- The rankings of a grammar are those whose top segments are all feasible. -/
theorem mem_extent_iff_forall_isFeasible_take :
    r ∈ G.extent ↔ ∀ k, G.IsFeasible ↑(r.take k) := by
  refine ⟨fun h k ↦ isFeasible_take h k, fun h ↦ mem_extent_iff.2 fun α hα ↦ ?_⟩
  rw [satisfiedBy_iff_dominance]
  intro l hl
  obtain ⟨r', hr', k', hk'⟩ := h (r.symm l).succ
  have hlr' : l ∈ r'.take k' := by rw [← Finset.mem_coe, hk']; simp
  obtain ⟨w, hwW, hdom⟩ :=
    (satisfiedBy_iff_dominance r' α).mp (G.rel_extent_intent hr' hα) l hl
  have hw : w ∈ r.take (r.symm l).succ := by
    rw [← Finset.mem_coe, ← hk', Finset.mem_coe]; exact r'.mem_take_of_dominates hdom hlr'
  refine ⟨w, hwW, Fin.lt_def.mpr ?_⟩
  have hwl : w ≠ l := fun h ↦ lt_irrefl _ (h ▸ hdom)
  have hne : (r.symm w : ℕ) ≠ r.symm l := fun h ↦ hwl (r.symm.injective (Fin.ext h))
  simp only [Ranking.Enumeration.mem_take, Fin.val_succ] at hw
  omega

/-- A grammar lies below another iff each of its feasible sets is feasible for the other. -/
theorem le_iff_forall_isFeasible : G ≤ H ↔ ∀ S, G.IsFeasible S → H.IsFeasible S :=
  ⟨fun h _ ↦ IsFeasible.mono h, fun h ↦ Concept.extent_subset_extent_iff.1 fun _ hr ↦
    mem_extent_iff_forall_isFeasible_take.2 fun k ↦ h _ (isFeasible_take hr k)⟩

/-- An ERC belongs to a grammar iff every feasible set that contains one of its loser-preferring
constraints contains one of its winner-preferring constraints. -/
theorem mem_intent_iff_forall_isFeasible {α : ERC ι} :
    α ∈ G.intent ↔ ∀ S, G.IsFeasible S → ∀ l ∈ S, α l = .L → ∃ w ∈ S, α w = .W := by
  refine ⟨fun hα S hS l hl hL ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, k, rfl⟩ := hS
    obtain ⟨w, hw, hd⟩ := (satisfiedBy_iff_dominance r α).1 (G.rel_extent_intent hr hα) l hL
    exact ⟨w, Finset.mem_coe.2 (r.mem_take_of_dominates hd (Finset.mem_coe.1 hl)), hw⟩
  · rw [← G.upperPolar_extent]
    refine fun r hr ↦ (satisfiedBy_iff_dominance r α).2 fun l hL ↦ ?_
    obtain ⟨w, hw, hW⟩ := h _ (isFeasible_take hr (r.symm l).succ) l (by simp) hL
    have hle : (r.symm w : ℕ) < (r.symm l : ℕ) + 1 := by simpa using hw
    have hne : w ≠ l := by rintro rfl; rw [hW] at hL; exact absurd hL (by decide)
    exact ⟨w, hW, Fin.lt_def.2 <| lt_of_le_of_ne (Nat.lt_succ_iff.1 hle) fun e ↦
      hne (r.symm.injective (Fin.ext e))⟩

private theorem mem_intent_of_forall_notMem [DecidableEq ι]
    {τ : Ranking.Enumeration ι n} {k : Fin (n + 1)} {x : ι} (hxk : x ∈ τ.take k)
    (hx : ∀ F, G.IsFeasible F → F ⊆ ↑(τ.take k) → x ∉ F) :
    (fun c ↦ if c = x then .L else if τ.Dominates x c then .W else .e : ERC ι) ∈ G.intent := by
  rw [mem_intent_iff_forall_isFeasible]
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

/-- The grammar of an antimatroid, presented by the ERCs of its rooted circuits. -/
noncomputable def ofAntimatroid (A : Antimatroid ι) : Grammar.Enumeration ι n :=
  ofERCs (ERC.ofAntimatroid A)

variable [Fintype ι]

theorem isFeasible_ofERCs_coe_iff [DecidableEq ι] (E : Finset (ERC ι)) (S : Finset ι) :
    (ofERCs (E : Set (ERC ι)) : Grammar.Enumeration ι n).IsFeasible ↑S ↔
      ∃ r ∈ linearExtensions (n := n) E, ∃ k, r.take k = S :=
  exists_congr fun _ ↦ and_congr (by rw [mem_linearExtensions]; rfl)
    (exists_congr fun _ ↦ Finset.coe_inj)

/-- A set is feasible for the grammar of a satisfiable ERC iff it contains a winner-preferring
constraint of the ERC whenever it contains a loser-preferring one. -/
theorem isFeasible_ofERCs_singleton_iff {α : ERC ι}
    (hα : ∃ r : Ranking.Enumeration ι n, SatisfiedBy r α) (S : Finset ι) :
    (ofERCs {α} : Grammar.Enumeration ι n).IsFeasible ↑S ↔
      ((∃ l ∈ S, α l = .L) → ∃ w ∈ S, α w = .W) := by
  classical
  constructor
  · rintro ⟨r, hr, k, hk⟩ ⟨l, hlS, hlL⟩
    obtain ⟨w, hwW, hdom⟩ := (satisfiedBy_iff_dominance r α).mp (hr (Set.mem_singleton α)) l hlL
    rw [Finset.coe_inj] at hk
    exact ⟨w, hk ▸ r.mem_take_of_dominates hdom (hk ▸ hlS), hwW⟩
  · intro hloc
    obtain ⟨r₀, hr₀⟩ := hα
    let key : ι → ℕ ×ₗ (ℕ ×ₗ Fin n) := fun i ↦
      toLex (if i ∈ S then 0 else 1, toLex (if α i = .W then 0 else 1, r₀.symm i))
    obtain ⟨r, hr⟩ := Ranking.Enumeration.exists_dominates_iff key (fun i j h ↦ r₀.symm.injective
      (congrArg Prod.snd (toLex_inj.mp (congrArg Prod.snd (toLex_inj.mp h))))) r₀.card_eq
    obtain ⟨k, hk⟩ := r.exists_take_eq S fun i hi j hj ↦
      (hr i j).2 (Prod.Lex.lt_iff.2 (Or.inl (by simp [key, hi, hj])))
    refine ⟨r, fun β hβ ↦ ?_, k, by rw [hk]⟩
    · rw [Set.mem_singleton_iff.mp hβ, satisfiedBy_iff_dominance]
      intro l hl
      by_cases hlS : l ∈ S
      · obtain ⟨w, hwS, hwW⟩ := hloc ⟨l, hlS, hl⟩
        refine ⟨w, hwW, (hr w l).2 (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [key, hwS, hlS], ?_⟩))⟩
        exact Prod.Lex.lt_iff.2 (Or.inl (by simp [key, hwW, hl]))
      · obtain ⟨w, hwW, -⟩ := (satisfiedBy_iff_dominance r₀ α).mp hr₀ l hl
        refine ⟨w, hwW, (hr w l).2 (Prod.Lex.lt_iff.2 ?_)⟩
        by_cases hwS : w ∈ S
        · exact Or.inl (by simp [key, hwS, hlS])
        · exact Or.inr ⟨by simp [key, hwS, hlS],
            Prod.Lex.lt_iff.2 (Or.inl (by simp [key, hwW, hl]))⟩

/-! ### Union closure -/

/-- The union of two feasible sets of a grammar is feasible. -/
theorem IsFeasible.union (hS : G.IsFeasible S) (hT : G.IsFeasible T) : G.IsFeasible (S ∪ T) := by
  classical
  obtain ⟨r₁, hr₁, k₁, rfl⟩ := hS
  obtain ⟨r₂, hr₂, k₂, rfl⟩ := hT
  rw [mem_extent_iff] at hr₁ hr₂
  set S' := r₁.take k₁
  set T' := r₂.take k₂
  let b : ι → ℕ := fun i ↦ if i ∈ S' then 0 else if i ∈ T' then 1 else 2
  let g : ι → Ranking.Enumeration ι n := fun i ↦ if b i = 1 then r₂ else r₁
  have hkey : Function.Injective fun i ↦ toLex (b i, (g i).symm i) := by
    intro i j h
    obtain ⟨hb, hg⟩ := Prod.mk.inj (toLex_inj.mp h)
    rw [show g j = g i by simp only [g, hb]] at hg
    exact (g i).symm.injective hg
  obtain ⟨r, hr⟩ := Ranking.Enumeration.exists_dominates_iff _ hkey r₁.card_eq
  have hlt : ∀ w l, b w ≤ b l → (g l).Dominates w l → r.Dominates w l := by
    intro w l hb hwl
    rw [hr, Prod.Lex.lt_iff]
    rcases hb.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, show (g w).symm w < (g l).symm l by rwa [show g w = g l by simp [g, h]]⟩
  have hblock : ∀ w l, (g l).Dominates w l → b w ≤ b l := by
    intro w l hwl
    by_cases hl : l ∈ S'
    · rw [show g l = r₁ by simp [g, b, hl]] at hwl
      have hw : w ∈ S' := r₁.mem_take_of_dominates hwl hl
      simp [b, hl, hw]
    · by_cases hl' : l ∈ T'
      · by_cases hw : w ∈ S'
        · simp [b, hw, hl, hl']
        · rw [show g l = r₂ by simp [g, b, hl, hl']] at hwl
          have hw' : w ∈ T' := r₂.mem_take_of_dominates hwl hl'
          simp [b, hw, hw', hl, hl']
      · simp only [b, hl, hl', ite_false]
        split_ifs <;> omega
  have hg : ∀ i, ∀ α ∈ G.intent, SatisfiedBy (g i) α := fun i ↦ by
    simp only [g]; split_ifs; exacts [hr₂, hr₁]
  refine ⟨r, mem_extent_iff.2 fun α hα ↦ ?_, ?_⟩
  · rw [satisfiedBy_iff_dominance]
    intro l hl
    obtain ⟨w, hw, hdom⟩ := (satisfiedBy_iff_dominance _ α).mp (hg l α hα) l hl
    exact ⟨w, hw, hlt w l (hblock w l hdom) hdom⟩
  · refine (r.exists_take_eq (S' ∪ T') fun i hi j hj ↦ ?_).imp fun _ h ↦ by
      rw [h, Finset.coe_union]
    rw [hr, Prod.Lex.lt_iff]
    refine Or.inl (show b i < b j from ?_)
    simp only [Finset.mem_union, not_or] at hi hj
    rcases hi with hi | hi <;> simp [b, hi, hj.1, hj.2]; split_ifs <;> omega

/-! ### The antimatroid of a grammar -/

/-- The antimatroid of a grammar with a ranking, whose feasible sets are the top segments of its
rankings. -/
def toAntimatroid (G : Grammar.Enumeration ι n) (h : G.extent.Nonempty) : Antimatroid ι where
  E := Set.univ
  IsFeasible := G.IsFeasible
  empty_feasible := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr, 0, by simp⟩
  feasible_sub _ _ := Set.subset_univ _
  ground_feasible := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr, Fin.last n, by simp⟩
  augmentation S hS hne := by
    classical
    obtain ⟨r, hr, k, rfl⟩ := hS
    have hkn : (k : ℕ) < n := by
      by_contra hge
      refine hne ?_
      rw [show k = Fin.last n from Fin.ext
          (by have := k.isLt; simp; omega), Ranking.Enumeration.take_last,
        Finset.coe_univ]
    refine ⟨r ⟨k, hkn⟩, Set.mem_univ _, by simp, r, hr, (⟨k, hkn⟩ : Fin n).succ, ?_⟩
    rw [Ranking.Enumeration.take_succ, Finset.coe_insert]
    rfl
  removal S hS hne := by
    classical
    obtain ⟨r, hr, k, rfl⟩ := hS
    have hk0 : 0 < (k : ℕ) := by
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_coe, Ranking.Enumeration.mem_take] at hx
      omega
    let j : Fin n := ⟨k - 1, by omega⟩
    have hk : k = j.succ := Fin.ext (by simp [j]; omega)
    refine ⟨r j, by simp [hk, Ranking.Enumeration.take_succ], r, hr, j.castSucc, ?_⟩
    rw [hk, Ranking.Enumeration.take_succ, Finset.coe_insert, Set.insert_sdiff_of_mem _
        (Set.mem_singleton _),
      Set.sdiff_singleton_eq_self (by simp)]
  union_closed _ _ := IsFeasible.union

@[simp] theorem toAntimatroid_E (h : G.extent.Nonempty) : (G.toAntimatroid h).E = Set.univ :=
  rfl

@[simp] theorem toAntimatroid_isFeasible (h : G.extent.Nonempty) :
    (G.toAntimatroid h).IsFeasible S ↔ G.IsFeasible S :=
  Iff.rfl

theorem toAntimatroid_le_toAntimatroid_iff (hG : G.extent.Nonempty) (hH : H.extent.Nonempty) :
    G.toAntimatroid hG ≤ H.toAntimatroid hH ↔ G ≤ H :=
  Antimatroid.le_def.trans le_iff_forall_isFeasible.symm

/-- The feasible sets of the join of two grammars with a ranking are the unions of a feasible set
of the one with a feasible set of the other ([merchant-riggle-2016]). -/
theorem isFeasible_sup (hG : G.extent.Nonempty) (hH : H.extent.Nonempty) {U : Set ι} :
    (G ⊔ H).IsFeasible U ↔ ∃ S T, G.IsFeasible S ∧ H.IsFeasible T ∧ S ∪ T = U := by
  classical
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨τ, hτ, k, rfl⟩ := hU
    refine ⟨⋃₀ {F | G.IsFeasible F ∧ F ⊆ ↑(τ.take k)},
      ⋃₀ {F | H.IsFeasible F ∧ F ⊆ ↑(τ.take k)},
      (G.toAntimatroid hG).isFeasible_sUnion (Set.toFinite _) (by rintro _ ⟨hF, -⟩; exact hF),
      (H.toAntimatroid hH).isFeasible_sUnion (Set.toFinite _) (by rintro _ ⟨hF, -⟩; exact hF),
      (Set.union_subset (Set.sUnion_subset (by rintro _ ⟨-, hF⟩; exact hF))
        (Set.sUnion_subset (by rintro _ ⟨-, hF⟩; exact hF))).antisymm fun x hx ↦ ?_⟩
    by_contra hxST
    have hα := mem_intent_of_forall_notMem (G := G) (Finset.mem_coe.1 hx) fun F hF hFU hxF ↦
      hxST (.inl ⟨F, ⟨hF, hFU⟩, hxF⟩)
    have hβ := mem_intent_of_forall_notMem (G := H) (Finset.mem_coe.1 hx) fun F hF hFU hxF ↦
      hxST (.inr ⟨F, ⟨hF, hFU⟩, hxF⟩)
    obtain ⟨w, hw, hd⟩ := (satisfiedBy_iff_dominance τ _).1
      ((G ⊔ H).rel_extent_intent hτ (by rw [Concept.intent_sup]; exact ⟨hα, hβ⟩)) x
      (by simp only [↓reduceIte])
    split_ifs at hw with h₁ h₂
    exact lt_asymm hd h₂
  · rintro ⟨S, T, hS, hT, rfl⟩
    exact (hS.mono le_sup_left).union (hT.mono le_sup_right)

/-! ### The simple fragment

When every ERC ranks a single winner over a single loser, or imposes nothing, the ERCs encode a
partial order, and the feasible sets are its order ideals: the sets feasible for each ERC alone.
In general that intersection is strictly larger. -/

/-- For ERCs that each rank one constraint over one other, a set is feasible exactly when it is
feasible for each of them. A set feasible for each is a top segment of the ranking that lists
it first and the rest after, each in the order of a ranking satisfying all the ERCs, since each
ERC's loser in the set has its unique winner in the set. -/
theorem isFeasible_ofERCs_iff_forall_singleton_of_simple
    (hcons : (ofERCs E : Grammar.Enumeration ι n).extent.Nonempty)
    (hsimple : ∀ α ∈ E, α.IsSimple ∨ α.IsTrivial) (S : Finset ι) :
    (ofERCs E : Grammar.Enumeration ι n).IsFeasible ↑S ↔
      ∀ α ∈ E, (ofERCs {α} : Grammar.Enumeration ι n).IsFeasible ↑S := by
  classical
  refine ⟨fun h α hα ↦ h.mono (Concept.extent_subset_extent_iff.1
      fun r (hr : r ∈ (ofERCs E : Grammar.Enumeration ι n).extent) β hβ ↦
        Set.mem_singleton_iff.mp hβ ▸ hr hα),
    fun h ↦ ?_⟩
  obtain ⟨r₀, hr₀⟩ := hcons
  have hloc := fun α hα ↦ (isFeasible_ofERCs_singleton_iff ⟨r₀, hr₀ hα⟩ S).mp (h α hα)
  let key : ι → ℕ ×ₗ Fin n := fun i ↦ toLex (if i ∈ S then 0 else 1, r₀.symm i)
  obtain ⟨r, hr⟩ := Ranking.Enumeration.exists_dominates_iff key (fun i j h ↦
    r₀.symm.injective (congrArg Prod.snd (toLex_inj.mp h))) r₀.card_eq
  obtain ⟨k, hk⟩ := r.exists_take_eq S fun i hi j hj ↦
    (hr i j).2 (Prod.Lex.lt_iff.2 (Or.inl (by simp [key, hi, hj])))
  refine ⟨r, fun α hα ↦ ?_, k, by rw [hk]⟩
  rw [satisfiedBy_iff_dominance]
  intro l hl
  obtain ⟨⟨wα, -, hwα⟩, -⟩ := (hsimple α hα).resolve_right fun htriv ↦ htriv l hl
  obtain ⟨w, hw, hdom⟩ := (satisfiedBy_iff_dominance r₀ α).mp (hr₀ hα) l hl
  refine ⟨w, hw, (hr w l).2 (Prod.Lex.lt_iff.2 ?_)⟩
  by_cases hlS : l ∈ S
  · obtain ⟨w', hw'S, hw'⟩ := hloc α hα ⟨l, hlS, hl⟩
    obtain rfl : w = w' := (hwα w hw).trans (hwα w' hw').symm
    exact Or.inr ⟨by simp [key, hw'S, hlS], hdom⟩
  · by_cases hwS : w ∈ S
    · exact Or.inl (by simp [key, hwS, hlS])
    · exact Or.inr ⟨by simp [key, hwS, hlS], hdom⟩

/-- A set feasible for each of a consistent set of ERCs need not be feasible for all of them.
Two ERCs over four constraints, each with two winners, admit a set that holds a winner of each
ERC whose loser it holds and is a top segment of no ranking satisfying both. -/
theorem exists_forall_isFeasible_singleton_not_isFeasible :
    ∃ (E : Finset (ERC (Fin 4))) (S : Finset (Fin 4)),
      (ofERCs (E : Set (ERC (Fin 4))) : Grammar.Enumeration (Fin 4) 4).extent.Nonempty ∧
      (∀ α ∈ E, (ofERCs {α} : Grammar.Enumeration (Fin 4) 4).IsFeasible (S : Set (Fin 4))) ∧
        ¬ (ofERCs (E : Set (ERC (Fin 4))) : Grammar.Enumeration (Fin 4) 4).IsFeasible ↑S := by
  obtain ⟨r, hr⟩ : (linearExtensions (n := 4) ({
      fun i ↦ if i = 0 then .W else if i = 1 then .L else if i = 2 then .W else .e,
      fun i ↦ if i = 0 then .L else if i = 1 then .W else if i = 2 then .e else .W} :
        Finset (ERC (Fin 4)))).Nonempty := by decide +kernel
  refine ⟨{fun i ↦ if i = 0 then .W else if i = 1 then .L else if i = 2 then .W else .e,
    fun i ↦ if i = 0 then .L else if i = 1 then .W else if i = 2 then .e else .W}, {0, 1},
    ⟨r, fun _ hα ↦ mem_linearExtensions.mp hr _ hα⟩, fun α hα ↦ ?_,
    by rw [isFeasible_ofERCs_coe_iff]; decide +kernel⟩
  rw [isFeasible_ofERCs_singleton_iff ⟨r, mem_linearExtensions.mp hr α hα⟩]
  revert α
  decide +kernel

/-! ### The grammar of an antimatroid -/

/-- The rankings of the grammar of an antimatroid on all the constraints are those whose top
segments are feasible ([dietrich-1987]). -/
theorem mem_extent_ofAntimatroid (hE : A.E = Set.univ) :
    r ∈ (ofAntimatroid A : Grammar.Enumeration ι n).extent ↔ ∀ k, A.IsFeasible ↑(r.take k) := by
  classical
  refine (mem_extent_ofERCs (E := ERC.ofAntimatroid A)).trans ?_
  constructor
  · intro hsat k
    induction k using Fin.induction with
    | zero => simpa using A.empty_feasible
    | succ k ih =>
      rw [Ranking.Enumeration.take_succ, Finset.coe_insert]
      set P : Set ι := ↑(r.take k.castSucc)
      by_contra hnotfeas
      have hxP : r k ∉ P := by simp [P]
      have hcrit : ¬∃ F, A.IsFeasible F ∧ F ∩ (A.E \ P) = {r k} := by
        rintro ⟨F, hF, hFW⟩
        have hFE := A.feasible_sub F hF
        have hFP : F \ P = {r k} := by
          rw [← hFW]
          ext y
          simp only [Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hFE h1, h2⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩
        have hxF : r k ∈ F := (hFP.symm.subset rfl).1
        have hins : insert (r k) P = F ∪ P := by
          ext y
          simp only [Set.mem_insert_iff, Set.mem_union]
          refine ⟨?_, ?_⟩
          · rintro (rfl | h)
            exacts [Or.inl hxF, Or.inr h]
          · rintro (h | h)
            · by_cases hyP : y ∈ P
              · exact Or.inr hyP
              · exact Or.inl (show y ∈ ({r k} : Set ι) from hFP ▸ ⟨h, hyP⟩)
            · exact Or.inr h
        exact hnotfeas (hins ▸ A.union_closed F P hF ih)
      obtain ⟨rc, hroot, hcarrier⟩ := A.exists_rootedCircuit_of_critical
        (hE ▸ Set.finite_univ) Set.sdiff_subset ⟨hE ▸ Set.mem_univ _, hxP⟩ hcrit
      obtain ⟨w, hwW, hdom⟩ := (satisfiedBy_iff_dominance r _).mp (hsat _ ⟨rc, rfl⟩) rc.root
        ((ofRootedCircuit_eq_L_iff rc rc.root).mpr rfl)
      have hwP : w ∉ P := (hcarrier ((ofRootedCircuit_eq_W_iff rc w).mp hwW).1).2
      refine hwP ?_
      rw [hroot] at hdom
      simpa [P, Ranking.Enumeration.Dominates] using hdom
  · rintro hfeas α ⟨rc, rfl⟩
    rw [satisfiedBy_iff_dominance]
    intro l hl
    obtain rfl := (ofRootedCircuit_eq_L_iff rc l).mp hl
    set P : Set ι := ↑(r.take (r.symm rc.root).succ)
    have hmem : rc.root ∈ P ∩ rc.carrier := ⟨by simp [P], rc.root_mem⟩
    obtain ⟨w, hwmem, hwne⟩ : ∃ w ∈ P ∩ rc.carrier, w ≠ rc.root := by
      by_contra hall
      push Not at hall
      exact rc.not_free ⟨_, hfeas _,
        Set.Subset.antisymm (Set.singleton_subset_iff.mpr hmem) fun w hw ↦ hall w hw⟩
    refine ⟨w, (ofRootedCircuit_eq_W_iff rc w).mpr ⟨hwmem.2, hwne⟩, Fin.lt_def.mpr ?_⟩
    have hwlt : (r.symm w : ℕ) < r.symm rc.root + 1 := by simpa [P] using hwmem.1
    have hne : (r.symm w : ℕ) ≠ r.symm rc.root := fun h ↦ hwne (r.symm.injective (Fin.ext h))
    omega

private theorem exists_feasible_enum_list {S : Set ι} (hS : A.IsFeasible S) :
    ∃ l : List ι, l.Nodup ∧ {x | x ∈ l} = S ∧ ∀ i, A.IsFeasible {x | x ∈ l.take i} := by
  induction hcard : S.ncard using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases Set.eq_empty_or_nonempty S with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, fun i ↦ by simpa using A.empty_feasible⟩
    · obtain ⟨z, hz, hz_feas⟩ := A.removal S hS hne
      obtain ⟨l', hnd', hset', hfeas'⟩ := ih (S \ {z}).ncard
        (hcard ▸ Set.ncard_sdiff_singleton_lt_of_mem hz (Set.toFinite S)) hz_feas rfl
      have hzl' : z ∉ l' := fun h ↦ (hset'.subset h).2 rfl
      have hfull : {x | x ∈ l' ++ [z]} = S := by
        ext y
        simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
        refine ⟨?_, fun hy ↦ ?_⟩
        · rintro (h | rfl)
          exacts [(hset'.subset h).1, hz]
        · rcases eq_or_ne y z with rfl | hyz
          · exact Or.inr rfl
          · exact Or.inl (hset'.superset ⟨hy, hyz⟩)
      refine ⟨l' ++ [z], hnd'.append (List.nodup_singleton z)
        fun a ha hb ↦ (List.mem_singleton.mp hb ▸ hzl') ha, hfull, fun i ↦ ?_⟩
      rcases Nat.lt_or_ge l'.length i with h | h
      · rw [List.take_of_length_le (by simp; omega), hfull]
        exact hS
      · rw [List.take_append, Nat.sub_eq_zero_of_le h]
        simpa using hfeas' i

private theorem exists_feasible_ext_list (hE : A.E = Set.univ) {S : Set ι}
    (hS : A.IsFeasible S) :
    ∃ l : List ι, l.Nodup ∧ (∀ x ∈ l, x ∉ S) ∧ {x | x ∈ l} = Set.univ \ S ∧
      ∀ i, A.IsFeasible (S ∪ {x | x ∈ l.take i}) := by
  induction hcard : (Set.univ \ S).ncard using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases eq_or_ne S Set.univ with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, by simp, fun i ↦ by simpa using hS⟩
    · obtain ⟨y, _, hyS, hy_feas⟩ := A.augmentation S hS (hE ▸ hne)
      have hlt : (Set.univ \ insert y S).ncard < (Set.univ \ S).ncard :=
        Set.ncard_lt_ncard ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert y S),
          fun h ↦ (h ⟨Set.mem_univ y, hyS⟩).2 (Set.mem_insert y S)⟩ (Set.toFinite _)
      obtain ⟨l', hnd', hout', hset', hfeas'⟩ := ih _ (hcard ▸ hlt) hy_feas rfl
      have hyl' : y ∉ l' := fun h ↦ hout' y h (Set.mem_insert y S)
      refine ⟨y :: l', List.nodup_cons.mpr ⟨hyl', hnd'⟩, ?_, ?_, fun i ↦ ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hyS
        · exact fun hxS ↦ hout' x hx (Set.mem_insert_of_mem y hxS)
      · ext z
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_sdiff, Set.mem_univ, true_and]
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro (rfl | hz)
          exacts [hyS, fun hzS ↦ hout' z hz (Set.mem_insert_of_mem y hzS)]
        · rcases eq_or_ne z y with rfl | hzy
          · exact Or.inl rfl
          · refine Or.inr (hset'.superset ⟨Set.mem_univ z, fun hmem ↦ ?_⟩)
            rcases Set.mem_insert_iff.mp hmem with rfl | h
            exacts [hzy rfl, hz h]
      · cases i with
        | zero => simpa using hS
        | succ j =>
          have heq : S ∪ {x | x ∈ (y :: l').take (j + 1)} =
              insert y S ∪ {x | x ∈ l'.take j} := by
            ext z
            simp only [List.take_succ_cons, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons,
              Set.mem_insert_iff]
            tauto
          rw [heq]
          exact hfeas' j

theorem isFeasible_ofAntimatroid_iff (hn : Fintype.card ι = n) (hE : A.E = Set.univ)
    (S : Set ι) :
    (ofAntimatroid A : Grammar.Enumeration ι n).IsFeasible S ↔ A.IsFeasible S := by
  classical
  refine ⟨fun ⟨r, hsat, k, hk⟩ ↦ hk ▸ (mem_extent_ofAntimatroid hE).mp hsat k,
    fun hS ↦ ?_⟩
  obtain ⟨l₀, hnd₀, hset₀, hfeas₀⟩ := exists_feasible_enum_list hS
  obtain ⟨l₁, hnd₁, hout₁, hset₁, hfeas₁⟩ := exists_feasible_ext_list hE hS
  set l := l₀ ++ l₁ with hldef
  have hnd : l.Nodup := hnd₀.append hnd₁ fun a ha hb ↦ hout₁ a hb (hset₀.subset ha)
  have hcover : ∀ x, x ∈ l := by
    intro x
    by_cases hx : x ∈ S
    · exact List.mem_append_left _ (hset₀.superset hx)
    · exact List.mem_append_right _ (hset₁.superset ⟨Set.mem_univ x, hx⟩)
  set e := List.Nodup.getEquivOfForallMemList l hnd hcover
  have hlen : l.length = n := by simpa [hn] using Fintype.card_congr e
  have hchain : ∀ (k : ℕ) (hk : k < n + 1),
      ↑(Ranking.Enumeration.take ((finCongr hlen).symm.trans e) ⟨k, hk⟩) = {x | x ∈ l.take k} := by
    intro k hk
    ext x
    simp only [Finset.mem_coe, Ranking.Enumeration.mem_take, Set.mem_ofPred_eq]
    have hsymm : ((((finCongr hlen).symm.trans e).symm x : Fin n) : ℕ) = l.idxOf x := rfl
    rw [hsymm]
    exact (List.mem_take_iff_idxOf_lt (hcover x)).symm
  refine ⟨(finCongr hlen).symm.trans e, ?_, ?_⟩
  · rw [mem_extent_ofAntimatroid hE]
    intro k
    rw [show k = (⟨k, k.isLt⟩ : Fin (n + 1)) from rfl, hchain]
    rcases Nat.lt_or_ge l₀.length k with h | h
    · rw [hldef, List.take_append, List.take_of_length_le h.le]
      have hsplit : {x | x ∈ l₀ ++ l₁.take (k - l₀.length)} =
          S ∪ {x | x ∈ l₁.take (k - l₀.length)} := by
        rw [← hset₀]
        ext z
        simp [List.mem_append]
      rw [hsplit]
      exact hfeas₁ _
    · rw [hldef, List.take_append, Nat.sub_eq_zero_of_le h]
      simpa using hfeas₀ k
  · have hlen₀ : S.ncard = l₀.length := by
      rw [← hset₀, show {x | x ∈ l₀} = (↑l₀.toFinset : Set ι) by simp [List.coe_toFinset],
        Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd₀]
    have hcard : S.ncard ≤ n := by
      have : l₀.length ≤ l.length := by simp [hldef]
      omega
    refine ⟨⟨S.ncard, by omega⟩, ?_⟩
    rw [hchain S.ncard (by omega), hlen₀, hldef, List.take_left]
    exact hset₀

theorem extent_ofAntimatroid_nonempty (hn : Fintype.card ι = n) (hE : A.E = Set.univ) :
    (ofAntimatroid A : Grammar.Enumeration ι n).extent.Nonempty := by
  obtain ⟨r, hr, -⟩ := (isFeasible_ofAntimatroid_iff hn hE _).mpr A.ground_feasible
  exact ⟨r, hr⟩

/-! ### The isomorphism -/

/-- An antimatroid on all the constraints is the antimatroid of its grammar. -/
theorem toAntimatroid_ofAntimatroid (hn : Fintype.card ι = n) (hE : A.E = Set.univ) :
    (ofAntimatroid A : Grammar.Enumeration ι n).toAntimatroid
      (extent_ofAntimatroid_nonempty hn hE) = A :=
  Antimatroid.ext hE.symm (funext fun S ↦ propext (isFeasible_ofAntimatroid_iff hn hE S))

/-- A grammar with a ranking is the grammar of its antimatroid. -/
theorem ofAntimatroid_toAntimatroid (h : G.extent.Nonempty) :
    ofAntimatroid (G.toAntimatroid h) = G :=
  Concept.ext <| Set.ext fun _ ↦
    (mem_extent_ofAntimatroid rfl).trans mem_extent_iff_forall_isFeasible_take.symm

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

end Grammar.Enumeration

end OptimalityTheory
