module

public import Linglib.Logic.Epistemic.Basic
public import Linglib.Data.Examples.Gazdar1979
public import Linglib.Core.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Linglib.Core.Order.Coloops
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Gazdar (1979): Pragmatics: Implicature, Presupposition, and Logical Form

A context is a consistent set of propositions, the commitments of the speaker. The satisfiable
incrementation `X ∪! Y` of a set of propositions `X` by a set `Y` is `X` with the members `y` of
`Y` such that `insert y Z` is consistent for every consistent `Z ⊆ X ∪ Y`. When `X ∪ Y` is finite
these are the members of `Y` in every maximal consistent subset of `X ∪ Y`, its coloops under
consistency.

Asserting a sentence `φ` adds to the context that the speaker knows `φ`, in Hintikka's logic of
what the speaker knows and leaves possible, and increments the result by the clausal implicatures
of `φ` and then by its scalar implicatures. The clausal implicatures are that the speaker leaves
possible each part of `φ` that `φ` neither entails nor contradicts, and its negation. The scalar
implicatures are that the speaker knows false each stronger scalar alternative of a part that `φ`
entails.

## Main definitions

* `Gazdar1979.Con`: a set of propositions is consistent.
* `Gazdar1979.incr`: the satisfiable incrementation `X ∪! Y`.
* `Gazdar1979.clausal`, `Gazdar1979.scalar`: the clausal and scalar implicatures of a sentence.
* `Gazdar1979.update`: the context after an assertion.
* `Gazdar1979.OrAcceptable`: the condition on joining two sentences by *or*.

## Implementation notes

* Sentences are formulas of `EpistemicLogic` with the speaker as their one agent. In the examples a
  world pairs a valuation of two atoms with the valuations the speaker's information leaves open,
  so that knowledge is S5 there, a special case of the S4 Gazdar takes from Hintikka.
* Presuppositions are not modelled: their potential set is empty, and condition (iv) of (V), which
  refers to them, is dropped.
* A scale gives the stronger alternatives of a part, `⟨and, or⟩` and `⟨all, some⟩`.
* The potential implicature of (66), the negation of the entailing sentence, is taken as the
  scalar one that the speaker knows it false.
* Consistency of an incrementation is stated for a finite increment. An infinite increment can be
  inconsistent with every finite part of it consistent, and then has no maximal consistent subset.

## References

* [gazdar-1979]
* [hintikka-1962]
* [hurford-1974]
-/

@[expose] public section

namespace Gazdar1979

open EpistemicLogic EpistemicLogic.Formula Set

attribute [local instance] Set.decidableSubsetOfFintype

/-! ### Contexts and satisfiable incrementation -/

section Context

variable {W : Type*} {X Y Z F : Set (Set W)} {x y : Set W}

/-- (IX): a set of propositions is consistent when some world lies in all of them. -/
def Con (X : Set (Set W)) : Prop := (⋂₀ X).Nonempty

/-- (XVI): the satisfiable incrementation of `X` by `Y` adds to `X` the members of `Y` whose
addition keeps every consistent subset of `X ∪ Y` consistent. -/
def incr (X Y : Set (Set W)) : Set (Set W) :=
  X ∪ {y | y ∈ Y ∧ ∀ Z ⊆ X ∪ Y, Con (insert y Z) ↔ Con Z}

@[inherit_doc] local infixl:65 " ∪! " => incr

theorem Con.mono (h : Con X) (hZ : Z ⊆ X) : Con Z :=
  Set.Nonempty.mono (sInter_subset_sInter hZ) h

theorem con_of_forall_mem {w : W} (h : ∀ x ∈ X, w ∈ x) : Con X := ⟨w, mem_sInter.2 h⟩

theorem notMem_of_forall_mem {w : W} (h : ∀ x ∈ X, w ∈ x) (hw : w ∉ y) : y ∉ X :=
  fun hy ↦ hw (h y hy)

theorem mem_incr : y ∈ X ∪! Y ↔ y ∈ X ∨ y ∈ Y ∧ ∀ Z ⊆ X ∪ Y, Con Z → Con (insert y Z) :=
  or_congr_right <| and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨Iff.mpr, fun h ↦ ⟨fun h' ↦ h'.mono (subset_insert _ _), h⟩⟩

theorem subset_incr : X ⊆ X ∪! Y := subset_union_left

theorem incr_subset_union : X ∪! Y ⊆ X ∪ Y := union_subset_union_right X fun _ hy ↦ hy.1

theorem incr_eq_union (h : Con (X ∪ Y)) : X ∪! Y = X ∪ Y :=
  incr_subset_union.antisymm fun _ hy ↦ mem_incr.2 <| hy.imp_right fun hy ↦
    ⟨hy, fun _ hZ _ ↦ h.mono (insert_subset (.inr hy) hZ)⟩

theorem notMem_incr (hy : y ∉ X) (hZ : Z ⊆ X ∪ Y) (hc : Con Z) (hn : ¬ Con (insert y Z)) :
    y ∉ X ∪! Y :=
  fun h ↦ (mem_incr.1 h).elim hy fun h ↦ hn (h.2 Z hZ hc)

theorem notMem_incr_of_disjoint (hX : Con X) (hx : x ∈ X) (hd : Disjoint x y) : y ∉ X ∪! Y := by
  have hn {Z : Set (Set W)} (hxZ : x ∈ Z) (hyZ : y ∈ Z) : ¬ Con Z := fun ⟨_, hw⟩ ↦
    disjoint_left.1 hd (hw x hxZ) (hw y hyZ)
  exact notMem_incr (fun hy ↦ hn hx hy hX) (singleton_subset_iff.2 (.inl hx))
    (hX.mono (singleton_subset_iff.2 hx)) (hn (.inr rfl) (.inl rfl))

theorem Con.union_of_subset_incr (hZ : Con Z) (hXZ : X ⊆ Z) (hZU : Z ⊆ X ∪ Y) (hF : F.Finite)
    (hFs : F ⊆ X ∪! Y) : Con (Z ∪ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => rwa [union_empty]
  | @insert y F _ _ ih =>
    have hF : F ⊆ X ∪! Y := (subset_insert y F).trans hFs
    rw [union_insert]
    obtain hy | hy := mem_incr.1 (hFs (mem_insert y F))
    · rw [insert_eq_of_mem (mem_union_left F (hXZ hy))]
      exact ih hF
    · exact hy.2 _ (union_subset hZU (hF.trans incr_subset_union)) (ih hF)

theorem con_incr_iff (hY : Y.Finite) : Con (X ∪! Y) ↔ Con X := by
  have hF : {y | y ∈ Y ∧ ∀ Z ⊆ X ∪ Y, Con (insert y Z) ↔ Con Z}.Finite :=
    hY.subset fun _ hy ↦ hy.1
  exact ⟨fun h ↦ h.mono subset_incr, fun h ↦
    h.union_of_subset_incr subset_rfl subset_union_left hF subset_union_right⟩

/-- Satisfiable incrementation of a finite union adds the members of the increment that belong to
every maximal consistent subset of the union. -/
theorem incr_eq_union_inter_coloops (h : (X ∪ Y).Finite) :
    X ∪! Y = X ∪ Y ∩ coloops Con (X ∪ Y) :=
  Set.ext fun _ ↦ mem_incr.trans <| or_congr_right <| and_congr_right fun hy ↦
    ((h.mem_coloops_iff_forall_insert fun _ _ hc hs ↦ hc.mono hs).trans
      (and_iff_right (.inr hy))).symm

end Context

@[inherit_doc] local infixl:65 " ∪! " => incr

/-! ### Implicatures -/

section Implicatures

variable {V W : Type*} (M : Model V Unit W) {φ χ : Formula V Unit} {c : Set (Set W)}
  {s : Formula V Unit → List (Formula V Unit)}

/-- The proposition a sentence expresses, the worlds at which it is true. -/
abbrev den (φ : Formula V Unit) : Set W := {w | M.Sat φ w}

/-- The parts of a sentence, its subformulas, the `ψ` of `X⌢ψ⌢Y` in (IV) and (V). -/
def parts : Formula V Unit → List (Formula V Unit)
  | .atom v => [.atom v]
  | .neg p => .neg p :: parts p
  | .and p q => .and p q :: (parts p ++ parts q)
  | .or p q => .or p q :: (parts p ++ parts q)
  | .K a p => .K a p :: parts p
  | .P a p => .P a p :: parts p
  | .B a p => .B a p :: parts p
  | .C a p => .C a p :: parts p

/-- (V): the clausal implicatures of `φ`, that the speaker leaves possible each part `ψ` that `φ`
neither entails nor contradicts, and leaves its negation possible. -/
def clausal (φ : Formula V Unit) : Set (Set W) :=
  {x | ∃ ψ ∈ parts φ, ¬ den M φ ⊆ den M ψ ∧ ¬ den M φ ⊆ den M ∼ψ ∧
    (x = den M (P () ψ) ∨ x = den M (P () ∼ψ))}

/-- (IV): the scalar implicatures of `φ` on a scale `s` giving the stronger alternatives of a
part, that the speaker knows false each stronger alternative of a part that `φ` entails. -/
def scalar (s : Formula V Unit → List (Formula V Unit)) (φ : Formula V Unit) : Set (Set W) :=
  {x | ∃ ψ ∈ parts φ, ∃ χ ∈ s ψ, den M φ ⊆ den M ψ ∧ x = den M (K () ∼χ)}

/-- (XV) and (XVII): the context after asserting `φ` in the context `c`, which adds that the
speaker knows `φ`, then the clausal and then the scalar implicatures that fit. -/
def update (s : Formula V Unit → List (Formula V Unit)) (c : Set (Set W)) (φ : Formula V Unit) :
    Set (Set W) :=
  (insert (den M (K () φ)) c ∪! clausal M φ) ∪! scalar M s φ

theorem forall_mem_clausal {q : Set W → Prop} : (∀ x ∈ clausal M φ, q x) ↔
    ∀ ψ ∈ parts φ, ¬ den M φ ⊆ den M ψ → ¬ den M φ ⊆ den M ∼ψ →
      q (den M (P () ψ)) ∧ q (den M (P () ∼ψ)) :=
  ⟨fun h ψ hψ h₁ h₂ ↦ ⟨h _ ⟨ψ, hψ, h₁, h₂, .inl rfl⟩, h _ ⟨ψ, hψ, h₁, h₂, .inr rfl⟩⟩,
    fun h _ ⟨ψ, hψ, h₁, h₂, hx⟩ ↦ hx.elim (fun hx ↦ hx ▸ (h ψ hψ h₁ h₂).1)
      fun hx ↦ hx ▸ (h ψ hψ h₁ h₂).2⟩

theorem forall_mem_scalar {q : Set W → Prop} :
    (∀ x ∈ scalar M s φ, q x) ↔ ∀ ψ ∈ parts φ, ∀ χ ∈ s ψ, den M φ ⊆ den M ψ → q (den M (K () ∼χ)) :=
  ⟨fun h ψ hψ χ hχ hφ ↦ h _ ⟨ψ, hψ, χ, hχ, hφ, rfl⟩, fun h _ ⟨ψ, hψ, χ, hχ, hφ, hx⟩ ↦
    hx ▸ h ψ hψ χ hχ hφ⟩

theorem finite_clausal : (clausal M φ).Finite :=
  (((parts φ).finite_toSet.image fun ψ ↦ den M (P () ψ)).union
    ((parts φ).finite_toSet.image fun ψ ↦ den M (P () ∼ψ))).subset fun _ ⟨ψ, hψ, _, _, hx⟩ ↦
      hx.elim (fun hx ↦ .inl ⟨ψ, hψ, hx.symm⟩) fun hx ↦ .inr ⟨ψ, hψ, hx.symm⟩

theorem finite_scalar : (scalar M s φ).Finite :=
  (((parts φ).finite_toSet.biUnion fun ψ _ ↦ (s ψ).finite_toSet).image
    fun χ ↦ den M (K () ∼χ)).subset fun _ ⟨ψ, hψ, χ, hχ, _, hx⟩ ↦
      ⟨χ, mem_iUnion₂.2 ⟨ψ, hψ, hχ⟩, hx.symm⟩

theorem update_eq (h : Con (insert (den M (K () φ)) c ∪ clausal M φ ∪ scalar M s φ)) :
    update M s c φ = insert (den M (K () φ)) c ∪ clausal M φ ∪ scalar M s φ := by
  rw [update, incr_eq_union (h.mono subset_union_left), incr_eq_union h]

/-- (X): the context after asserting `φ` is consistent exactly when the context is consistent with
the speaker's knowing `φ`, whatever the implicatures of `φ`. -/
theorem con_update_iff : Con (update M s c φ) ↔ Con (insert (den M (K () φ)) c) := by
  rw [update, con_incr_iff (finite_scalar M), con_incr_iff (finite_clausal M)]

theorem disjoint_den_P_den_K_neg (χ : Formula V Unit) :
    Disjoint (den M (P () χ)) (den M (K () ∼χ)) :=
  disjoint_left.2 fun _ ⟨v, hv, hχ⟩ hK ↦ hK v hv hχ

theorem disjoint_den_K_den_K_neg (χ : Formula V Unit) :
    Disjoint (den M (K () χ)) (den M (K () ∼χ)) :=
  disjoint_left.2 fun w h hK ↦ hK w ((M.epi_refl ()).refl w) (h w ((M.epi_refl ()).refl w))

theorem con_clausal {w : W} (hc : ∀ x ∈ c, w ∈ x) (hK : w ∈ den M (K () φ))
    (hcl : ∀ x ∈ clausal M φ, w ∈ x) : Con (insert (den M (K () φ)) c ∪ clausal M φ) :=
  con_of_forall_mem fun x hx ↦ by
    rcases hx with (rfl | hx) | hx
    exacts [hK, hc x hx, hcl x hx]

theorem con_scalar {w : W} (hc : ∀ x ∈ c, w ∈ x) (hK : w ∈ den M (K () φ))
    (hcl : ∀ x ∈ clausal M φ, w ∈ x) (hsc : ∀ x ∈ scalar M s φ, w ∈ x) :
    Con (insert (den M (K () φ)) c ∪ clausal M φ ∪ scalar M s φ) :=
  con_of_forall_mem fun x hx ↦ by
    rcases hx with ((rfl | hx) | hx) | hx
    exacts [hK, hc x hx, hcl x hx, hsc x hx]

/-- (XVII) and p. 136: a scalar implicature that the speaker knows not `χ` is cancelled when a
clausal implicature that the speaker leaves `χ` possible is added before it. -/
theorem K_neg_notMem_update (hcon : Con (insert (den M (K () φ)) c ∪ clausal M φ))
    (hP : den M (P () χ) ∈ clausal M φ) : den M (K () ∼χ) ∉ update M s c φ := by
  rw [update, incr_eq_union hcon]
  exact notMem_incr_of_disjoint hcon (.inr hP) (disjoint_den_P_den_K_neg M χ)

-- p. 137: a scalar implicature that the speaker knows not `χ` is cancelled in a context to which
-- the speaker's knowing `χ` belongs
theorem K_neg_notMem_update_of_mem (hcon : Con (insert (den M (K () φ)) c))
    (hc : den M (K () χ) ∈ c) : den M (K () ∼χ) ∉ update M s c φ :=
  notMem_incr_of_disjoint ((con_incr_iff (finite_clausal M)).2 hcon) (subset_incr (.inr hc))
    (disjoint_den_K_den_K_neg M χ)

-- (25) and (26): asserting *φ but I do not know that φ* commits the speaker to knowing it, which
-- is necessarily false, Hintikka's solution to Moore's problem
theorem den_K_moore (φ : Formula V Unit) : den M (K () (φ ⋏ ∼K () φ)) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun w h ↦
    (h w ((M.epi_refl ()).refl w)).2 fun v hv ↦ (h v hv).1

-- p. 138: knowing a disjunction and that not both disjuncts hold is knowing that exactly one does
theorem notMem_den_K_neg_xor {a b : Formula V Unit} {w : W} (h₁ : w ∈ den M (K () (a ⋎ b)))
    (h₂ : w ∈ den M (K () ∼(a ⋏ b))) : w ∉ den M (K () ∼((a ⋎ b) ⋏ ∼(a ⋏ b))) :=
  fun h ↦ h w ((M.epi_refl ()).refl w)
    ⟨h₁ w ((M.epi_refl ()).refl w), h₂ w ((M.epi_refl ()).refl w)⟩

/-! ### Disjunctions of a sentence with one it entails -/

/-- (52), the constraint of [hurford-1974]: two sentences are joined by *or* only if neither
entails the other. -/
def HurfordAcceptable (φ ψ : Formula V Unit) : Prop :=
  ¬ den M φ ⊆ den M ψ ∧ ¬ den M ψ ⊆ den M φ

/-- (66): two sentences are joined by *or* only if, where one entails the other, the entailed
sentence has the scalar implicature that the speaker knows the entailing one false. -/
def OrAcceptable (s : Formula V Unit → List (Formula V Unit)) (φ ψ : Formula V Unit) : Prop :=
  (den M φ ⊆ den M ψ → den M (K () ∼φ) ∈ scalar M s ψ) ∧
    (den M ψ ⊆ den M φ → den M (K () ∼ψ) ∈ scalar M s φ)

theorem HurfordAcceptable.orAcceptable {ψ : Formula V Unit} (h : HurfordAcceptable M φ ψ) :
    OrAcceptable M s φ ψ :=
  ⟨fun h' ↦ (h.1 h').elim, fun h' ↦ (h.2 h').elim⟩

theorem scalar_nil : scalar M (fun _ ↦ []) φ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, hχ, _⟩ ↦ List.not_mem_nil hχ

-- without a scale (66) is the constraint (52)
theorem orAcceptable_nil_iff {ψ : Formula V Unit} :
    OrAcceptable M (fun _ ↦ []) φ ψ ↔ HurfordAcceptable M φ ψ := by
  simp only [OrAcceptable, HurfordAcceptable, scalar_nil, mem_empty_iff_false, imp_false]

end Implicatures

/-! ### The examples

A world of the examples is a valuation of two atoms with the set of valuations the speaker's
information leaves open, among the admissible ones; the speaker's alternatives to a world are the
worlds with the same set. -/

/-- The worlds over the admissible valuations `adm` of two atoms. -/
abbrev World (adm : Finset (Bool × Bool)) :=
  {p : (Bool × Bool) × Finset (Bool × Bool) // p.1 ∈ p.2 ∧ p.2 ⊆ adm}

instance (adm : Finset (Bool × Bool)) : Fintype (World adm) := Subtype.fintype _

/-- The model of the speaker's information about two atoms. -/
abbrev info (adm : Finset (Bool × Bool)) : Model (Fin 2) Unit (World adm) where
  epi _ := {x | x.1.1.2 = x.2.1.2}
  dox _ := {x | x.1.1.2 = x.2.1.2}
  val i w := (if i = 0 then w.1.1.1 else w.1.1.2) = true
  epi_refl _ := ⟨fun _ ↦ rfl⟩
  dox_serial _ := ⟨fun w ↦ ⟨w, rfl⟩⟩
  dox_le_epi _ _ h := h

instance (adm : Finset (Bool × Bool)) (φ : Formula (Fin 2) Unit) :
    DecidablePred (· ∈ den (info adm) φ) :=
  fun w ↦ (info adm).decSat φ w

/-- The scale `⟨and, or⟩` (p. 59): the stronger alternative of a disjunction is the conjunction. -/
def andOr : Formula (Fin 2) Unit → List (Formula (Fin 2) Unit)
  | .or a b => [a ⋏ b]
  | _ => []

/-- The scales `⟨and, or⟩` and `⟨xor, or⟩` of a language that also has an exclusive disjunction
(p. 138). -/
def andXorOr : Formula (Fin 2) Unit → List (Formula (Fin 2) Unit)
  | .or a b => [a ⋏ b, (a ⋎ b) ⋏ ∼(a ⋏ b)]
  | _ => []

/-- The scale `⟨all, some⟩` (52) on the atoms *some of the students were there* (`0`) and *all of
them were* (`1`). -/
def allSome : Formula (Fin 2) Unit → List (Formula (Fin 2) Unit)
  | .atom 0 => [.atom 1]
  | _ => []

/-- *John did it*, or *some of the students were there*. -/
local notation "𝐚" => (Formula.atom 0 : Formula (Fin 2) Unit)
/-- *Mary did it*, or *all of the students were there*. -/
local notation "𝐛" => (Formula.atom 1 : Formula (Fin 2) Unit)

/-- The valuations on which all of the students being there entails some being there. -/
def allToSome : Finset (Bool × Bool) := Finset.univ.filter fun v ↦ v.2 = true → v.1 = true

-- (18)-(20): *John did it or Mary did it* implicates that the speaker knows *not (John did it
-- and Mary did it)*, and the truth-conditionally equivalent *John did it or Mary did it or both of
-- them did it* does not, its clausal implicature that the speaker leaves (20) possible excluding
-- the scalar one
theorem exclusive :
    den (info .univ) (𝐚 ⋎ 𝐛) = den (info .univ) (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛)) ∧
      den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∈ update (info .univ) andOr ∅ (𝐚 ⋎ 𝐛) ∧
      den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∉ update (info .univ) andOr ∅ (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛)) := by
  set M := info .univ
  -- the speaker knows that exactly one of them did it
  let w : World .univ := ⟨((true, false), {(true, false), (false, true)}), by decide⟩
  -- the speaker knows that one of them did it and leaves every combination open
  let w' : World .univ := ⟨((true, true), {(true, false), (false, true), (true, true)}), by decide⟩
  refine ⟨by ext v; revert v; decide, ?_, ?_⟩
  · rw [update_eq M (con_scalar M (w := w) (fun _ ↦ False.elim) (by decide)
      ((forall_mem_clausal M).2 (by decide)) ((forall_mem_scalar M).2 (by decide)))]
    exact .inr ⟨𝐚 ⋎ 𝐛, by decide, 𝐚 ⋏ 𝐛, .head _, subset_rfl, rfl⟩
  · exact K_neg_notMem_update M (con_clausal M (w := w') (fun _ ↦ False.elim) (by decide)
      ((forall_mem_clausal M).2 (by decide))) ⟨𝐚 ⋏ 𝐛, by decide, by decide, by decide, .inl rfl⟩

-- (XVII), p. 132: the order is not itself explained, but it matters, for added before the
-- clausal implicatures the scalar implicature of (19) would survive
theorem K_neg_mem_of_scalar_first :
    den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∈
      (insert (den (info .univ) (K () (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛)))) ∅ ∪! scalar (info .univ) andOr
        (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛))) ∪! clausal (info .univ) (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛)) := by
  set M := info .univ
  let w : World .univ := ⟨((true, false), {(true, false), (false, true)}), by decide⟩
  have hcon : Con (insert (den M (K () (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛)))) ∅ ∪ scalar M andOr (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛))) :=
    con_of_forall_mem (w := w) fun x hx ↦ by
      rcases hx with (rfl | hx) | hx
      · decide
      · exact hx.elim
      · revert x hx; exact (forall_mem_scalar M).2 (by decide)
  rw [incr_eq_union hcon]
  exact .inl (.inr ⟨𝐚 ⋎ 𝐛, by decide, 𝐚 ⋏ 𝐛, .head _, by decide, rfl⟩)

/-- p. 138: in a language with both an inclusive and an exclusive disjunction, where a disjunction
has the stronger alternatives *and* and *xor*, asserting it adds neither scalar implicature, each
being inconsistent with the other and the speaker's knowing the disjunction. -/
theorem inclusive :
    den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∉ update (info .univ) andXorOr ∅ (𝐚 ⋎ 𝐛) ∧
      den (info .univ) (K () ∼((𝐚 ⋎ 𝐛) ⋏ ∼(𝐚 ⋏ 𝐛))) ∉
        update (info .univ) andXorOr ∅ (𝐚 ⋎ 𝐛) := by
  set M := info .univ
  -- the speaker knows that exactly one of them did it
  let w : World .univ := ⟨((true, false), {(true, false), (false, true)}), by decide⟩
  -- the speaker knows that one of them did it and leaves every combination open
  let w' : World .univ := ⟨((true, true), {(true, false), (false, true), (true, true)}), by decide⟩
  -- the speaker knows that both did it
  let u : World .univ := ⟨((true, true), {(true, true)}), by decide⟩
  have hall : ∀ x ∈ insert (den M (K () (𝐚 ⋎ 𝐛))) ∅ ∪ clausal M (𝐚 ⋎ 𝐛), w' ∈ x := fun x hx ↦ by
    rcases hx with (rfl | hx) | hx
    · decide
    · exact hx.elim
    · revert x hx; exact (forall_mem_clausal M).2 (by decide)
  have hK : den M (K () (𝐚 ⋎ 𝐛)) ∈ insert (den M (K () (𝐚 ⋎ 𝐛))) ∅ ∪ clausal M (𝐚 ⋎ 𝐛) :=
    .inl (.inl rfl)
  have hand : den M (K () ∼(𝐚 ⋏ 𝐛)) ∈ scalar M andXorOr (𝐚 ⋎ 𝐛) :=
    ⟨𝐚 ⋎ 𝐛, by decide, 𝐚 ⋏ 𝐛, .head _, subset_rfl, rfl⟩
  have hxor : den M (K () ∼((𝐚 ⋎ 𝐛) ⋏ ∼(𝐚 ⋏ 𝐛))) ∈ scalar M andXorOr (𝐚 ⋎ 𝐛) :=
    ⟨𝐚 ⋎ 𝐛, by decide, (𝐚 ⋎ 𝐛) ⋏ ∼(𝐚 ⋏ 𝐛), .tail _ (.head _), subset_rfl, rfl⟩
  rw [update, incr_eq_union (con_of_forall_mem hall)]
  refine ⟨notMem_incr (notMem_of_forall_mem hall (by decide))
      (pair_subset (.inl hK) (.inr hxor)) (con_of_forall_mem (w := u) ?_) ?_,
    notMem_incr (notMem_of_forall_mem hall (by decide))
      (pair_subset (.inl hK) (.inr hand)) (con_of_forall_mem (w := w) ?_) ?_⟩
  · rintro x (rfl | rfl) <;> decide
  · exact fun ⟨v, hv⟩ ↦ notMem_den_K_neg_xor M (hv _ (.inr (.inl rfl))) (hv _ (.inl rfl))
      (hv _ (.inr (.inr rfl)))
  · rintro x (rfl | rfl) <;> decide
  · exact fun ⟨v, hv⟩ ↦ notMem_den_K_neg_xor M (hv _ (.inr (.inl rfl))) (hv _ (.inr (.inr rfl)))
      (hv _ (.inl rfl))

-- (21)-(23): *some of the students were there* implicates that the speaker knows *not all of
-- them were*, and *some, if not all, of the students were there* does not, its clausal
-- implicature that the speaker leaves (23) possible excluding the scalar one
theorem notAll :
    den (info allToSome) 𝐚 = den (info allToSome) (∼𝐛 ⟹ 𝐚) ∧
      den (info allToSome) (K () ∼𝐛) ∈ update (info allToSome) allSome ∅ 𝐚 ∧
      den (info allToSome) (K () ∼𝐛) ∉ update (info allToSome) allSome ∅ (∼𝐛 ⟹ 𝐚) := by
  set M := info allToSome
  -- the speaker knows that some but not all were there
  let w : World allToSome := ⟨((true, false), {(true, false)}), by decide⟩
  -- the speaker knows that some were there and leaves open whether all were
  let w' : World allToSome := ⟨((true, true), {(true, false), (true, true)}), by decide⟩
  refine ⟨by ext v; revert v; decide, ?_, ?_⟩
  · rw [update_eq M (con_scalar M (w := w) (fun _ ↦ False.elim) (by decide)
      ((forall_mem_clausal M).2 (by decide)) ((forall_mem_scalar M).2 (by decide)))]
    exact .inr ⟨𝐚, by decide, 𝐛, .head _, subset_rfl, rfl⟩
  · exact K_neg_notMem_update M (con_clausal M (w := w') (fun _ ↦ False.elim) (by decide)
      ((forall_mem_clausal M).2 (by decide))) ⟨𝐛, by decide, by decide, by decide, .inl rfl⟩

-- (27): after *all of the cats talk*, *some of the cats talk* does not implicate that the speaker
-- knows *not all of them do*
theorem not_notAll_of_all :
    den (info allToSome) (K () ∼𝐛) ∉
      update (info allToSome) allSome {den (info allToSome) (K () 𝐛)} 𝐚 :=
  K_neg_notMem_update_of_mem _ (con_of_forall_mem
    (w := (⟨((true, true), {(true, true)}), by decide⟩ : World allToSome))
    (by rintro x (rfl | rfl) <;> decide)) rfl

/-- The judged readings of (18), (19), (21), (22) and (27): a sentence has the reading *not both*
or *not all* exactly when its update adds the scalar implicature. -/
theorem rows_reading :
    (Examples.reading Examples.ex_18 .notBoth = some .acceptable ↔
        den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∈ update (info .univ) andOr ∅ (𝐚 ⋎ 𝐛)) ∧
      (Examples.reading Examples.ex_19 .notBoth = some .acceptable ↔
        den (info .univ) (K () ∼(𝐚 ⋏ 𝐛)) ∈ update (info .univ) andOr ∅ (𝐚 ⋎ 𝐛 ⋎ (𝐚 ⋏ 𝐛))) ∧
      (Examples.reading Examples.ex_21 .notAll = some .acceptable ↔
        den (info allToSome) (K () ∼𝐛) ∈ update (info allToSome) allSome ∅ 𝐚) ∧
      (Examples.reading Examples.ex_22 .notAll = some .acceptable ↔
        den (info allToSome) (K () ∼𝐛) ∈ update (info allToSome) allSome ∅ (∼𝐛 ⟹ 𝐚)) ∧
      (Examples.reading Examples.ex_27_3 .notAll = some .acceptable ↔
        den (info allToSome) (K () ∼𝐛) ∈
          update (info allToSome) allSome {den (info allToSome) (K () 𝐛)} 𝐚) :=
  ⟨iff_of_true (by decide) exclusive.2.1, iff_of_false (by decide) exclusive.2.2,
    iff_of_true (by decide) notAll.2.1, iff_of_false (by decide) notAll.2.2,
    iff_of_false (by decide) not_notAll_of_all⟩

-- (62), (65), (67), (68) of Chapter 4: *or both* and *or all* are acceptable after a disjunct
-- they entail, which implicates their negation on the scales `⟨and, or⟩` and `⟨all, some⟩`,
-- and *an American or a Californian*, with no scale, is not, though (52) rules out all four
theorem rows_or :
    (Examples.ex_4_62.judgment = .acceptable ↔
        OrAcceptable (info .univ) andOr (𝐚 ⋎ 𝐛) (𝐚 ⋏ 𝐛)) ∧
      (Examples.ex_4_65.judgment = .acceptable ↔ OrAcceptable (info allToSome) allSome 𝐚 𝐛) ∧
      (∀ e ∈ [Examples.ex_4_67, Examples.ex_4_68], (e.judgment = .acceptable ↔
        OrAcceptable (info allToSome) (fun _ ↦ []) 𝐚 𝐛)) ∧
      ¬ HurfordAcceptable (info .univ) (𝐚 ⋎ 𝐛) (𝐚 ⋏ 𝐛) ∧
      ¬ HurfordAcceptable (info allToSome) 𝐚 𝐛 := by
  have h₁ : ¬ HurfordAcceptable (info .univ) (𝐚 ⋎ 𝐛) (𝐚 ⋏ 𝐛) := fun h ↦ h.2 (by decide)
  have h₂ : ¬ HurfordAcceptable (info allToSome) 𝐚 𝐛 := fun h ↦ h.2 (by decide)
  refine ⟨iff_of_true (by decide) ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨𝐚 ⋎ 𝐛, by decide, 𝐚 ⋏ 𝐛, .head _, subset_rfl, rfl⟩⟩,
    iff_of_true (by decide) ⟨fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨𝐚, by decide, 𝐛, .head _, subset_rfl, rfl⟩⟩, ?_, h₁, h₂⟩
  rw [orAcceptable_nil_iff]
  exact fun e he ↦ iff_of_false (by revert e he; decide) h₂

end Gazdar1979
