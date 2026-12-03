module

public import Linglib.Logic.Team.Inquisitive.Proposition
public import Linglib.Semantics.Questions.Hamblin.Possibility
import Mathlib.Tactic.Ring

/-!
# Ciardelli, Groenendijk and Roelofsen (2009): Attention! 'Might' in inquisitive semantics

A sentence expresses a set of possibilities, sets of worlds, computed by one recursion on its
form: a disjunction collects the possibilities of its disjuncts, a conjunction their pairwise
intersections, and an implication one possibility for each choice of a consequent possibility for
every antecedent possibility. A closure is applied at each connective. The restricted semantics
closes with `ALT`, which keeps the maximal possibilities, and the unrestricted semantics with
`PRO`, which removes the empty one. Any closure that preserves the question a set of possibilities
generates yields the proposition of inquisitive logic, so the two semantics have the same
informative and inquisitive content, and the maximal possibilities for a formula are its
restricted possibilities. The unrestricted semantics also keeps the non-maximal possibilities,
those a sentence draws attention to.

*Might φ* is the formula `⊤ ∨ φ`. In the restricted semantics it is a tautology. In the
unrestricted semantics its possibilities are the trivial one and the nonempty possibilities for
`φ`, so it is neither informative nor inquisitive, and it is attentive just when `φ` has a
nonempty possibility other than the trivial one.

Modulo the empty possibility, sets of possibilities form an idempotent commutative semiring in
which a disjunction is the sum of its disjuncts, a conjunction their product, and *might φ* is
`1 + φ`. So *might* distributes over disjunction and is idempotent, and `◇φ ∧ ◇ψ`, whose
expansion `1 + φ + ψ + φψ` also draws attention to the overlaps of a possibility for `φ` with one
for `ψ`, expresses the proposition of `◇φ ∨ ◇ψ` just when every nonempty overlap is already among
their possibilities, as when `φ` and `ψ` exclude each other. Before a consequent with one
possibility an antecedent contributes only its informative content, so `◇φ → ψ` expresses the
proposition of `ψ` and `¬◇φ` is a contradiction. After an antecedent with one possibility,
`φ → ◇ψ` expresses the proposition of `◇(φ → ψ)` when `ψ` is not a contradiction; when it is one
and `φ` is contingent, `φ → ◇ψ` is a tautology and `◇(φ → ψ)` draws attention to `¬φ`. The
non-informative closure `?φ` is attentive just when `φ` is.

## Implementation notes

* The language is the modal-free fragment of `Inquisitive.Formula`, the language of inquisitive
  logic; the modalities receive the trivial proposition, and the theorems about the proposition of
  inquisitive logic assume `Inquisitive.Formula.IsModalFree`.
* The two semantics are one recursion, `possibilities`, in the closure applied at each connective,
  where the paper gives two definitions that differ in it.
* The semiring is `Inquisitive.Unrestricted.Possibility.con`'s quotient; implication is not one
  of its operations, and the results about it are proved on sets of possibilities.
* Worlds form a finite type where the alternative closure is involved, as the indices over
  finitely many proposition letters do.
* A common ground is the type of worlds, so two sentences that exclude each other relative to a
  common ground have disjoint truth sets.

## References

* [I. Ciardelli, J. Groenendijk and F. Roelofsen, *Attention! 'Might' in inquisitive semantics*
  (2009)][ciardelli-groenendijk-roelofsen-2009]
-/

@[expose] public section

namespace CiardelliGroenendijkRoelofsen2009

open Set Inquisitive Inquisitive.Unrestricted

variable {W Atom : Type*}

/-- The possibilities for a formula, with the closure `cl` applied at each connective. -/
def possibilities (cl : Set (Set W) → Set (Set W)) (v : Atom → W → Prop) :
    Formula Atom → Set (Set W)
  | .atom p => {{w | v p w}}
  | .bot => {∅}
  | .conj φ ψ => cl (image2 (· ∩ ·) (possibilities cl v φ) (possibilities cl v ψ))
  | .impl φ ψ => cl (range fun f : possibilities cl v φ → possibilities cl v ψ ↦
      ⋂ a : possibilities cl v φ, (a : Set W)ᶜ ∪ f a)
  | .inqDisj φ ψ => cl (possibilities cl v φ ∪ possibilities cl v ψ)
  | .nec _ => {univ}
  | .ent _ => {univ}

/-- Definition 3: the proposition a formula expresses in the restricted semantics, where the
alternative closure keeps the maximal possibilities (Definition 2). -/
abbrev restricted (v : Atom → W → Prop) : Formula Atom → Set (Set W) :=
  possibilities (fun S ↦ {p | Maximal (· ∈ S) p}) v

/-- Definition 14: the proposition a formula expresses in the unrestricted semantics, where the
propositional closure removes the empty possibility (Definition 13). -/
noncomputable abbrev unrestricted (v : Atom → W → Prop) : Formula Atom → Set (Set W) :=
  possibilities pro v

/-- *Might φ* is `⊤ ∨ φ`, with `⊤` the formula `¬⊥` (§3.2). -/
abbrev might (φ : Formula Atom) : Formula Atom := .inqDisj (Formula.neg .bot) φ

/-! ### The closure at each connective -/

section Closure

variable {cl : Set (Set W) → Set (Set W)}

theorem possibilities_nonempty (hne : ∀ S, S.Nonempty → (cl S).Nonempty) (v : Atom → W → Prop) :
    ∀ φ : Formula Atom, (possibilities cl v φ).Nonempty
  | .atom _ | .bot | .nec _ | .ent _ => singleton_nonempty _
  | .conj φ ψ => hne _ ((possibilities_nonempty hne v φ).image2 (possibilities_nonempty hne v ψ))
  | .impl _ ψ => hne _ ⟨_, fun _ ↦ ⟨_, (possibilities_nonempty hne v ψ).some_mem⟩, rfl⟩
  | .inqDisj φ _ => hne _ ((possibilities_nonempty hne v φ).mono subset_union_left)

/-- With a closure that preserves the question a set of possibilities generates, the possibilities
for a formula generate the proposition it expresses in inquisitive logic. -/
theorem generate_possibilities [Fintype W] [DecidableEq W] (M : Model W Atom)
    (hne : ∀ S, S.Nonempty → (cl S).Nonempty)
    (hcl : ∀ S, Proposition.generate (cl S) = Proposition.generate S) {φ : Formula Atom}
    (hφ : φ.IsModalFree) : Proposition.generate (possibilities cl M.val φ) = proposition M φ := by
  have ne := possibilities_nonempty hne M.val
  induction φ with
  | atom p => rw [possibilities, Proposition.generate_singleton, proposition_atom]
  | bot => rw [possibilities, Proposition.generate_singleton, Proposition.ofSet_empty,
      proposition_bot]
  | conj φ ψ ihφ ihψ =>
    rw [possibilities, hcl, ← Proposition.generate_inf_generate, ihφ hφ.1, ihψ hφ.2,
      proposition_conj]
  | impl φ ψ ihφ ihψ =>
    rw [possibilities, hcl, ← Proposition.generate_himp_generate (ne ψ), ihφ hφ.1, ihψ hφ.2,
      proposition_impl]
  | inqDisj φ ψ ihφ ihψ =>
    rw [possibilities, hcl, Proposition.generate_union, ihφ hφ.1, ihψ hφ.2, proposition_inqDisj]
  | nec | ent => exact hφ.elim

end Closure

variable (v : Atom → W → Prop)

theorem isProposition_unrestricted : ∀ φ : Formula Atom, IsProposition (unrestricted v φ)
  | .atom _ | .bot | .nec _ | .ent _ => isProposition_singleton _
  | .conj φ ψ => isProposition_pro
      ((isProposition_unrestricted φ).1.image2 (isProposition_unrestricted ψ).1)
  | .impl _ ψ => isProposition_pro ⟨_, fun _ ↦ ⟨_, (isProposition_unrestricted ψ).1.some_mem⟩, rfl⟩
  | .inqDisj φ _ => isProposition_pro ((isProposition_unrestricted φ).1.mono subset_union_left)

theorem isAntichain_restricted : ∀ φ : Formula Atom, IsAntichain (· ⊆ ·) (restricted v φ)
  | .atom _ | .bot | .nec _ | .ent _ => IsAntichain.singleton
  | .conj _ _ | .impl _ _ | .inqDisj _ _ => setOfPred_maximal_antichain _

theorem restricted_nonempty [Finite W] (φ : Formula Atom) : (restricted v φ).Nonempty :=
  possibilities_nonempty (cl := fun S ↦ {p | Maximal (· ∈ S) p})
    (fun S ↦ (toFinite S).exists_maximal) v φ

/-! ### Restricted and unrestricted possibilities (§3.1) -/

section Coincidence

variable [Fintype W] [DecidableEq W] (M : Model W Atom) {φ : Formula Atom}

theorem generate_unrestricted (hφ : φ.IsModalFree) :
    Proposition.generate (unrestricted M.val φ) = proposition M φ :=
  generate_possibilities M (fun _ h ↦ (isProposition_pro h).1) (fun _ ↦ generate_pro) hφ

theorem generate_restricted (hφ : φ.IsModalFree) :
    Proposition.generate (restricted M.val φ) = proposition M φ :=
  generate_possibilities (cl := fun S ↦ {p | Maximal (· ∈ S) p}) M
    (fun S ↦ (toFinite S).exists_maximal)
    (fun S ↦ Proposition.generate_setOf_maximal (toFinite S)) hφ

/-- A possibility is maximal among the possibilities for a formula just in case it is one of the
formula's restricted possibilities (p. 99). -/
theorem setOf_maximal_unrestricted (hφ : φ.IsModalFree) :
    {p | Maximal (· ∈ unrestricted M.val φ) p} = restricted M.val φ := by
  rw [← Proposition.alt_generate (isProposition_unrestricted _ φ).1,
    generate_unrestricted M hφ, ← generate_restricted M hφ,
    Proposition.alt_generate_of_isAntichain (restricted_nonempty _ φ) (isAntichain_restricted _ φ)]

-- p. 99
theorem isInquisitive_unrestricted_iff (hφ : φ.IsModalFree) :
    IsInquisitive (unrestricted M.val φ) ↔ (restricted M.val φ).Nontrivial := by
  rw [IsInquisitive, setOf_maximal_unrestricted M hφ]

-- Proposition 15
theorem sUnion_unrestricted (hφ : φ.IsModalFree) : ⋃₀ unrestricted M.val φ = truthSet M φ := by
  rw [← Proposition.info_generate, generate_unrestricted M hφ, info_proposition]

theorem sUnion_restricted (hφ : φ.IsModalFree) : ⋃₀ restricted M.val φ = truthSet M φ := by
  rw [← Proposition.info_generate, generate_restricted M hφ, info_proposition]

end Coincidence

/-! ### The unrestricted clauses -/

section Clauses

variable (φ ψ : Formula Atom)

theorem unrestricted_atom (a : Atom) : unrestricted v (.atom a) = {{w | v a w}} := rfl

theorem unrestricted_bot : unrestricted v (.bot : Formula Atom) = {∅} := rfl

theorem unrestricted_conj : unrestricted v (.conj φ ψ) =
    pro (image2 (· ∩ ·) (unrestricted v φ) (unrestricted v ψ)) := rfl

theorem unrestricted_impl : unrestricted v (.impl φ ψ) =
    pro (range fun f : unrestricted v φ → unrestricted v ψ ↦
      ⋂ a : unrestricted v φ, (a : Set W)ᶜ ∪ f a) := rfl

theorem unrestricted_inqDisj :
    unrestricted v (.inqDisj φ ψ) = pro (unrestricted v φ ∪ unrestricted v ψ) := rfl

variable {φ ψ} {b : Set W}

-- before a consequent with one possibility an implication has one possibility
theorem unrestricted_impl_of_eq_singleton (hψ : unrestricted v ψ = {b}) :
    unrestricted v (.impl φ ψ) = {(⋃₀ unrestricted v φ)ᶜ ∪ b} := by
  have h : (fun f : unrestricted v φ → ({b} : Set (Set W)) ↦
      ⋂ a : unrestricted v φ, (a : Set W)ᶜ ∪ f a) = fun _ ↦ (⋃₀ unrestricted v φ)ᶜ ∪ b := by
    funext f
    rw [sUnion_eq_iUnion, compl_iUnion, iInter_union]
    exact iInter_congr fun a ↦ congrArg _ (f a).2
  have : Nonempty ({b} : Set (Set W)) := ⟨⟨b, rfl⟩⟩
  rw [unrestricted_impl, hψ, h, range_const, (isProposition_singleton _).pro_eq]

variable (φ) in
theorem unrestricted_neg : unrestricted v φ.neg = {(⋃₀ unrestricted v φ)ᶜ} :=
  (unrestricted_impl_of_eq_singleton v rfl).trans (by rw [union_empty])

theorem unrestricted_top : unrestricted v (Formula.neg .bot : Formula Atom) = {univ} := by
  rw [unrestricted_neg, unrestricted_bot, sUnion_singleton, compl_empty]

/-- An implication whose consequent has one possibility is unchanged when its antecedent `φ` is
replaced by the non-inquisitive closure `!φ` (Proposition 27). -/
theorem unrestricted_impl_neg_neg (hψ : unrestricted v ψ = {b}) :
    unrestricted v (.impl φ.neg.neg ψ) = unrestricted v (.impl φ ψ) := by
  rw [unrestricted_impl_of_eq_singleton v hψ, unrestricted_impl_of_eq_singleton v hψ,
    unrestricted_neg, unrestricted_neg, sUnion_singleton, sUnion_singleton, compl_compl]

-- Proposition 21: an assertion has one possibility
theorem exists_unrestricted_eq_singleton (h₁ : ¬ IsInquisitive (unrestricted v ψ))
    (h₂ : ¬ IsAttentive (unrestricted v ψ)) : ∃ b, unrestricted v ψ = {b} :=
  let ⟨b, hb⟩ := (isProposition_unrestricted v ψ).1
  ⟨b, (not_nontrivial_iff.1 (nontrivial_iff_isInquisitive_or_isAttentive.not.2
    (not_or.2 ⟨h₁, h₂⟩))).eq_singleton_of_mem hb⟩

end Clauses

/-! ### Might (§3.2) -/

section Might

variable {φ ψ : Formula Atom}

theorem proposition_might [Fintype W] [DecidableEq W] (M : Model W Atom) :
    proposition M (might φ) = ⊤ := by
  rw [proposition_inqDisj, proposition_impl, proposition_bot, himp_self, top_sup_eq]

-- p. 100: the trivial possibility includes every other
theorem restricted_might : restricted v (might φ) = {univ} := by
  have htop : univ ∈ restricted v (Formula.neg .bot : Formula Atom) ∪ restricted v φ :=
    .inl ⟨⟨id, iInter_eq_univ.2 fun _ ↦ compl_union_self _⟩, fun _ _ _ ↦ subset_univ _⟩
  ext p
  exact ⟨fun hp ↦ hp.eq_of_subset htop (subset_univ p),
    fun h ↦ h ▸ ⟨htop, fun _ _ _ ↦ subset_univ _⟩⟩

variable [Nonempty W]

/-- The possibilities for *might φ* are the trivial possibility and the nonempty possibilities
for `φ` (§3.2). -/
theorem unrestricted_might :
    unrestricted v (might φ) = insert univ (unrestricted v φ \ {∅}) := by
  rw [unrestricted_inqDisj, unrestricted_top, singleton_union,
    pro_of_univ_mem (mem_insert _ _), insert_sdiff_of_notMem _ univ_nonempty.ne_empty]

theorem univ_mem_unrestricted_might : univ ∈ unrestricted v (might φ) :=
  unrestricted_might v ▸ mem_insert _ _

theorem sUnion_unrestricted_might : ⋃₀ unrestricted v (might φ) = univ :=
  eq_univ_of_univ_subset (subset_sUnion_of_mem (univ_mem_unrestricted_might v))

-- Propositions 25 and 26: *might φ* is a conjecture
theorem might_not_informative_not_inquisitive [Finite W] :
    ¬ IsInformative (unrestricted v (might φ)) ∧ ¬ IsInquisitive (unrestricted v (might φ)) :=
  (univ_mem_iff (toFinite _) (isProposition_unrestricted v _).1).1
    (univ_mem_unrestricted_might v)

-- Proposition 25: a formula with the trivial possibility is equivalent to its *might*
theorem unrestricted_might_eq_iff :
    unrestricted v (might φ) = unrestricted v φ ↔ univ ∈ unrestricted v φ := by
  refine ⟨fun h ↦ h ▸ univ_mem_unrestricted_might v, fun h ↦ ?_⟩
  have h0 : ∅ ∉ unrestricted v φ := (isProposition_unrestricted v φ).2.resolve_right fun h' ↦
    univ_nonempty.ne_empty (h' ▸ h)
  rw [unrestricted_might, sdiff_singleton_eq_self h0, insert_eq_of_mem h]

-- Figure 2
theorem isAttentive_might_iff :
    IsAttentive (unrestricted v (might φ)) ↔ ∃ p ∈ unrestricted v φ, p.Nonempty ∧ p ≠ univ := by
  have hU : Maximal (· ∈ unrestricted v (might φ)) univ :=
    ⟨univ_mem_unrestricted_might v, fun _ _ _ ↦ subset_univ _⟩
  constructor
  · rintro ⟨q, hq, hnm⟩
    rcases unrestricted_might v ▸ hq with rfl | ⟨hq, h0⟩
    · exact (hnm hU).elim
    · exact ⟨q, hq, nonempty_iff_ne_empty.2 h0, fun h ↦ hnm (h ▸ hU)⟩
  · rintro ⟨p, hp, hpne, hpU⟩
    exact isAttentive_of_ssubset (unrestricted_might v ▸ .inr ⟨hp, hpne.ne_empty⟩) hU.1
      (ssubset_univ_iff.2 hpU)

-- Figure 2(a)
theorem isAttentive_might_atom {a : Atom} (h₁ : {w | v a w}.Nonempty) (h₂ : {w | v a w} ≠ univ) :
    IsAttentive (unrestricted v (might (.atom a))) :=
  (isAttentive_might_iff v).2 ⟨_, rfl, h₁, h₂⟩

-- (19): *might* in the antecedent of an implication with an assertive consequent is idle
theorem unrestricted_might_impl {b : Set W} (hψ : unrestricted v ψ = {b}) :
    unrestricted v (.impl (might φ) ψ) = unrestricted v ψ := by
  rw [unrestricted_impl_of_eq_singleton v hψ, sUnion_unrestricted_might, compl_univ, empty_union,
    hψ]

-- (20): the negation of *might φ* is a contradiction
theorem unrestricted_neg_might : unrestricted v (might φ).neg = {∅} :=
  unrestricted_might_impl v rfl

end Might

/-! ### Might and the connectives (§4)

Modulo the empty possibility, the possibilities for a disjunction are the sum of those for its
disjuncts and the possibilities for a conjunction their product, in the semiring of
possibilities. -/

section Connectives

variable (φ ψ : Formula Atom)

theorem mk_unrestricted_inqDisj :
    mk (unrestricted v (.inqDisj φ ψ)) = mk (unrestricted v φ) + mk (unrestricted v ψ) :=
  mk_pro _

theorem mk_unrestricted_conj :
    mk (unrestricted v (.conj φ ψ)) = mk (unrestricted v φ) * mk (unrestricted v ψ) :=
  mk_pro _

theorem mk_unrestricted_bot : mk (unrestricted v (.bot : Formula Atom)) = 0 := mk_singleton_empty

theorem mk_unrestricted_top : mk (unrestricted v (Formula.neg .bot : Formula Atom)) = 1 := by
  rw [unrestricted_top, mk_singleton_univ]

variable {φ ψ}

theorem unrestricted_eq_iff :
    unrestricted v φ = unrestricted v ψ ↔ mk (unrestricted v φ) = mk (unrestricted v ψ) :=
  (mk_eq_mk_iff_of_isProposition (isProposition_unrestricted v φ)
    (isProposition_unrestricted v ψ)).symm

-- (10) and (11): *might* distributes over disjunction
theorem unrestricted_might_inqDisj : unrestricted v (might (.inqDisj φ ψ)) =
    unrestricted v (.inqDisj (might φ) (might ψ)) := by
  simp only [unrestricted_eq_iff, mk_unrestricted_inqDisj, mk_unrestricted_top]
  rw [add_add_add_comm, Possibility.add_self]

theorem unrestricted_might_might : unrestricted v (might (might φ)) = unrestricted v (might φ) := by
  simp only [unrestricted_eq_iff, mk_unrestricted_inqDisj, mk_unrestricted_top]
  rw [← add_assoc, Possibility.add_self]

-- Proposition 26: a disjunction with a conjecture is a conjecture
theorem might_inqDisj_eq_of_might_eq (h : unrestricted v (might φ) = unrestricted v φ) :
    unrestricted v (might (.inqDisj φ ψ)) = unrestricted v (.inqDisj φ ψ) := by
  simp only [unrestricted_eq_iff, mk_unrestricted_inqDisj, mk_unrestricted_top] at h ⊢
  rw [← add_assoc, h]

-- Proposition 26: a conjunction of conjectures is a conjecture
theorem might_conj_eq_of_might_eq (h₁ : unrestricted v (might φ) = unrestricted v φ)
    (h₂ : unrestricted v (might ψ) = unrestricted v ψ) :
    unrestricted v (might (.conj φ ψ)) = unrestricted v (.conj φ ψ) := by
  simp only [unrestricted_eq_iff, mk_unrestricted_conj, mk_unrestricted_inqDisj,
    mk_unrestricted_top] at h₁ h₂ ⊢
  rw [← h₁, ← h₂, show (1 + mk (unrestricted v φ)) * (1 + mk (unrestricted v ψ)) =
      1 + (mk (unrestricted v φ) + mk (unrestricted v ψ) +
        mk (unrestricted v φ) * mk (unrestricted v ψ)) by ring,
    ← add_assoc, Possibility.add_self]

private theorem one_add_mul_one_add_eq_iff {R : Type*} [CommSemiring R] (h : ∀ x : R, x + x = x)
    (a b : R) : (1 + a) * (1 + b) = 1 + a + (1 + b) ↔ 1 + a + b + a * b = 1 + a + b := by
  rw [show 1 + a + (1 + b) = 1 + a + b by rw [add_add_add_comm, h, add_assoc],
    show (1 + a) * (1 + b) = 1 + a + b + a * b by ring]

/-- `◇φ ∧ ◇ψ` and `◇φ ∨ ◇ψ` express the same proposition just in case every nonempty overlap of
a possibility for `φ` with one for `ψ` is the trivial possibility or a possibility for one of
them (§4). -/
theorem conj_might_eq_inqDisj_might_iff :
    unrestricted v (.conj (might φ) (might ψ)) = unrestricted v (.inqDisj (might φ) (might ψ)) ↔
      ∀ a ∈ unrestricted v φ, ∀ b ∈ unrestricted v ψ, (a ∩ b).Nonempty →
        a ∩ b ∈ insert univ (unrestricted v φ ∪ unrestricted v ψ) := by
  simp only [unrestricted_eq_iff, mk_unrestricted_conj, mk_unrestricted_inqDisj,
    mk_unrestricted_top]
  rw [one_add_mul_one_add_eq_iff Possibility.add_self]
  refine (mk_add_eq_left_iff (S := ({univ} ∪ unrestricted v φ) ∪ unrestricted v ψ)
    (T := image2 (· ∩ ·) (unrestricted v φ) (unrestricted v ψ))).trans ?_
  rw [forall_mem_image2, singleton_union, insert_union]

-- (10)-(12), Figure 3(c): sentences that exclude each other
theorem conj_might_eq_inqDisj_might_of_disjoint
    (h : Disjoint (⋃₀ unrestricted v φ) (⋃₀ unrestricted v ψ)) :
    unrestricted v (.conj (might φ) (might ψ)) = unrestricted v (.inqDisj (might φ) (might ψ)) :=
  (conj_might_eq_inqDisj_might_iff v).2 fun _ ha _ hb hab ↦ (not_disjoint_iff_nonempty_inter.2 hab
    (h.mono (subset_sUnion_of_mem ha) (subset_sUnion_of_mem hb))).elim

-- (15)-(17), Figure 3(a) and (b): overlapping sentences neither of which entails the other
theorem conj_might_ne_inqDisj_might_atom {a b : Atom} (hab : ({w | v a w} ∩ {w | v b w}).Nonempty)
    (h₁ : ¬ {w | v a w} ⊆ {w | v b w}) (h₂ : ¬ {w | v b w} ⊆ {w | v a w}) :
    unrestricted v (.conj (might (.atom a)) (might (.atom b))) ≠
      unrestricted v (.inqDisj (might (.atom a)) (might (.atom b))) := fun h ↦ by
  rcases (conj_might_eq_inqDisj_might_iff v).1 h _ rfl _ rfl hab with hU | hA | hB
  · exact h₁ fun w _ ↦ (hU ▸ mem_univ w : w ∈ {w | v a w} ∩ {w | v b w}).2
  · exact h₁ (inter_eq_left.1 hA)
  · exact h₂ (inter_eq_right.1 hB)

/-! ### Might in the consequent (§4) -/

section Consequent

variable {a : Set W}

-- an implication from one possibility `a` maps the consequent's possibilities under `aᶜ ∪ ·`
theorem unrestricted_impl_of_eq_singleton_left (hφ : unrestricted v φ = {a}) :
    unrestricted v (.impl φ ψ) = pro ((aᶜ ∪ ·) '' unrestricted v ψ) := by
  have h : (range fun f : ({a} : Set (Set W)) → unrestricted v ψ ↦
      ⋂ c : ({a} : Set (Set W)), (c : Set W)ᶜ ∪ f c) = (aᶜ ∪ ·) '' unrestricted v ψ := by
    ext x
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨f ⟨a, rfl⟩, (f ⟨a, rfl⟩).2, Set.ext fun w ↦
        ⟨fun h ↦ mem_iInter.2 fun c ↦ by obtain ⟨c, rfl⟩ := c; exact h,
          fun h ↦ mem_iInter.1 h ⟨a, rfl⟩⟩⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨fun _ ↦ ⟨b, hb⟩, Set.ext fun w ↦ ⟨fun h ↦ mem_iInter.1 h ⟨a, rfl⟩,
        fun h ↦ mem_iInter.2 fun c ↦ by obtain ⟨c, rfl⟩ := c; exact h⟩⟩
  rw [unrestricted_impl, hφ, h]

variable [Nonempty W]

-- (18): with an assertive antecedent and a consequent that is not a contradiction,
-- `φ → ◇ψ` and `◇(φ → ψ)` express the same proposition
theorem unrestricted_impl_might (hφ : unrestricted v φ = {a}) (hψ : ∅ ∉ unrestricted v ψ) :
    unrestricted v (.impl φ (might ψ)) = unrestricted v (might (.impl φ ψ)) := by
  have h0 : ∅ ∉ ({univ} ∪ unrestricted v ψ : Set (Set W)) := by
    rintro (h | h)
    exacts [univ_nonempty.ne_empty h.symm, hψ h]
  have hm : unrestricted v (might ψ) = {univ} ∪ unrestricted v ψ := by
    rw [unrestricted_inqDisj, unrestricted_top]
    exact IsProposition.pro_eq ⟨⟨univ, .inl rfl⟩, .inl h0⟩
  rw [unrestricted_impl_of_eq_singleton_left v hφ, hm, image_union, image_singleton, union_univ,
    unrestricted_inqDisj, unrestricted_top, unrestricted_impl_of_eq_singleton_left v hφ]
  exact (mk_eq_mk_iff_of_isProposition (isProposition_pro ⟨univ, mem_union_left _ rfl⟩)
    (isProposition_pro ⟨univ, mem_union_left _ rfl⟩)).1
    (by rw [mk_pro, mk_pro, mk_union, mk_union, mk_pro])

-- with a contradictory consequent and a contingent antecedent the two differ:
-- `φ → ◇⊥` is a tautology and `◇(φ → ⊥)` draws attention to `¬φ`
theorem unrestricted_impl_might_bot_ne (hφ : unrestricted v φ = {a}) (h₁ : a.Nonempty)
    (h₂ : a ≠ univ) :
    unrestricted v (.impl φ (might .bot)) ≠ unrestricted v (might (.impl φ .bot)) := by
  have hL : unrestricted v (.impl φ (might .bot)) = {univ} := by
    rw [unrestricted_impl_of_eq_singleton_left v hφ, unrestricted_might, unrestricted_bot,
      sdiff_self, insert_empty_eq, image_singleton, union_univ,
      (isProposition_singleton _).pro_eq]
  have hR : aᶜ ∈ unrestricted v (might (.impl φ .bot)) := by
    rw [unrestricted_might]
    refine .inr ⟨?_, fun h ↦ h₂ (compl_empty_iff.1 h)⟩
    rw [show Formula.impl φ .bot = φ.neg from rfl, unrestricted_neg, hφ, sUnion_singleton]
    rfl
  intro h
  exact h₁.ne_empty (compl_univ_iff.1 (hL ▸ h ▸ hR : aᶜ ∈ ({univ} : Set (Set W))))

end Consequent

end Connectives

/-! ### Questions and attentiveness (§3.3) -/

theorem unrestricted_polarQ (φ : Formula Atom) :
    unrestricted v φ.polarQ = pro (unrestricted v φ ∪ {(⋃₀ unrestricted v φ)ᶜ}) := by
  rw [← unrestricted_neg]
  rfl

theorem not_isInformative_polarQ (φ : Formula Atom) :
    ¬ IsInformative (unrestricted v φ.polarQ) := by
  rw [unrestricted_polarQ, IsInformative, sUnion_pro, sUnion_union, sUnion_singleton,
    union_compl_self, not_not]

-- Proposition 24: `?φ` is a question just in case `φ` is not attentive
theorem isAttentive_polarQ_iff (φ : Formula Atom) :
    IsAttentive (unrestricted v φ.polarQ) ↔ IsAttentive (unrestricted v φ) := by
  have hS := (isProposition_unrestricted v φ).2
  rw [unrestricted_polarQ, isAttentive_pro_iff]
  constructor
  · rintro ⟨q, ⟨hq, hq0⟩, hnm⟩
    obtain ⟨r, hqr, ⟨hr, -⟩⟩ := (not_maximal_iff_exists_gt ⟨hq, hq0⟩).1 hnm
    have hq0 : q ≠ ∅ := hq0
    rcases hq with hq | rfl
    · rcases hr with hr | rfl
      · exact ⟨q, hq, fun hmax ↦ hqr.ne (hmax.eq_of_subset hr hqr.le)⟩
      · exact (hq0 (subset_empty_iff.1 fun w hw ↦ hqr.le hw (subset_sUnion_of_mem hq hw))).elim
    · rcases hr with hr | rfl
      · exact (hq0 (subset_empty_iff.1 fun w hw ↦ hw (subset_sUnion_of_mem hr (hqr.le hw)))).elim
      · exact (hqr.ne rfl).elim
  · rintro ⟨p, hp, hnm⟩
    obtain ⟨q, hpq, hq⟩ := (not_maximal_iff_exists_gt hp).1 hnm
    have hp0 : p ≠ ∅ := by
      rintro rfl
      rw [hS.resolve_left (not_not.2 hp)] at hq
      exact hpq.ne hq.symm
    exact isAttentive_of_ssubset ⟨.inl hp, hp0⟩
      ⟨.inl hq, fun h ↦ hp0 (subset_empty_iff.1 (h ▸ hpq.le))⟩ hpq

theorem not_isAttentive_polarQ_atom (a : Atom) :
    ¬ IsAttentive (unrestricted v (Formula.polarQ (.atom a))) := by
  rw [isAttentive_polarQ_iff, unrestricted_atom, not_isAttentive_iff]
  exact IsAntichain.singleton

end CiardelliGroenendijkRoelofsen2009
