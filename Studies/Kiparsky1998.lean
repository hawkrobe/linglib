module

public import Linglib.Data.Examples.Kiparsky1998
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.Finnish.Case
public import Linglib.Semantics.Mereology.Basic

/-!
# Kiparsky (1998): Partitive Case and Aspect

The partitive object of Finnish licenses unboundedness of the verb phrase. A predicate is
*unbounded* if it is divisive and cumulative and not diverse: each member that is not an atom has a
proper part in the predicate, each member that is not its supremum is a proper part of a member,
and some member is a proper part of another. A verb phrase is unbounded if its verb or its object
is, and the object of an unbounded verb phrase is partitive.

For a quantity of individuals, the pluralities whose number lies in a set of numbers, the three
conditions are conditions on that set and on how many individuals there are. A bare plural on its
inclusive reading is unbounded as soon as there are two individuals. The pluralities of at least
`k`, for `k` at least two, are bounded however many there are. *Few*, the pluralities of at most
`k`, is bounded except where there are between two and `k` individuals. In general a quantity is
unbounded exactly when it holds of one individual and of all of them and not of none, and there
are two individuals, whatever numbers lie in between.

The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own* from
the verbs' readings and the boundedness of the objects' denotations. It gives a partitive plural
object a definite and an indefinite reading under an unbounded verb and only the indefinite one
under a bounded verb. Classing the verbs by resultativity does not fit the paradigm, and neither
does the exclusive reading of the bare plural. The failure of quantization fits it as unboundedness
does.

## Implementation notes

* Diversity is Krifka's quantization, `Mereology.QUA`, so unboundedness has its negation as a
  field and no predicate of its own.
* A predicate of atoms is divisive and a predicate of one member cumulative, so the cardinal and
  the definite quantities are bounded by diversity alone.
* The verbs' boundedness is the paper's lexical classification, a function of the typed verb of
  a row. The objects' boundedness is computed in a model of four individuals, where the definite
  quantities are singletons.
* Example numbers are the paper's.

## TODO

* The partitive subjects of presentational verbs, and the coercion of bounded predicates.
* The four verbs are levels of a typed feature of the data; there is no Finnish verb fragment
  for them to be entries of.

## References

* [kiparsky-1998]
-/

@[expose] public section

namespace Kiparsky1998

open Mereology

/-! ### Boundedness -/

section Boundedness

variable {α : Type*} [PartialOrder α] [OrderBot α] (s : Set α)

/-- (35a): a predicate is *divisive* if each of its members that is not an atom has a proper part
in it. -/
def IsDivisive : Prop := ∀ x ∈ s, ¬ IsAtom x → ∃ y < x, y ∈ s

/-- (35b): a predicate is *cumulative* if each of its members that is not its supremum is a proper
part of a member. -/
def IsCumulative : Prop := ∀ x ∈ s, x ∉ upperBounds s → ∃ y, x < y ∧ y ∈ s

/-- (36): a predicate is *unbounded* if it is divisive and cumulative and not diverse, where by
(35c) a predicate is diverse if no member is a proper part of another, Krifka's quantization. -/
@[mk_iff]
structure IsUnbounded : Prop where
  divisive : IsDivisive s
  cumulative : IsCumulative s
  not_qua : ¬ QUA s

variable {s}

theorem isDivisive_iff : IsDivisive s ↔ ∀ x, Minimal (· ∈ s) x → IsAtom x := by
  refine ⟨fun h x hx ↦ by_contra fun ha ↦ ?_, fun h x hx ha ↦ ?_⟩
  · obtain ⟨y, hyx, hy⟩ := h x hx.1 ha
    exact hyx.not_ge (hx.2 hy hyx.le)
  · obtain ⟨y, hy, hyx, hxy⟩ := (not_minimal_iff hx).1 (mt (h x) ha)
    exact ⟨y, lt_of_le_not_ge hyx hxy, hy⟩

omit [OrderBot α] in
theorem isCumulative_iff : IsCumulative s ↔ ∀ x, Maximal (· ∈ s) x → x ∈ upperBounds s := by
  refine ⟨fun h x hx ↦ by_contra fun hg ↦ ?_, fun h x hx hg ↦ ?_⟩
  · obtain ⟨y, hxy, hy⟩ := h x hx.1 hg
    exact hxy.not_ge (hx.2 hy hxy.le)
  · obtain ⟨y, hy, hxy, hyx⟩ := (not_maximal_iff hx).1 (mt (h x) hg)
    exact ⟨y, lt_of_le_not_ge hxy hyx, hy⟩

theorem IsUnbounded.not_subsingleton (h : IsUnbounded s) : ¬ s.Subsingleton :=
  fun hs ↦ h.not_qua (hs.isAntichain _)

theorem IsDivisive.of_forall_le (h0 : ⊥ ∉ s) (hd : ∀ ⦃x y⦄, x ∈ s → y ≤ x → y ≠ ⊥ → y ∈ s) :
    IsDivisive s :=
  isDivisive_iff.2 fun _ hx ↦ ⟨fun h ↦ h0 (h ▸ hx.1), fun _ hb ↦ by_contra fun hb0 ↦
    hb.not_ge (hx.2 (hd hx.1 hb.le hb0) hb.le)⟩

theorem IsCumulative.of_cum {α : Type*} [SemilatticeSup α] [OrderBot α] {s : Set α}
    (hc : CUM s) : IsCumulative s :=
  isCumulative_iff.2 fun _ hx ↦ ((cum_maximal_iff_isGreatest hc).1 hx).2

-- Krifka's mass reference, cumulative and divisive but not quantized, is unbounded: here a
-- predicate of no null individual that holds of every part of a member that is not null.
theorem isUnbounded_of_cum_of_forall_le {α : Type*} [SemilatticeSup α] [OrderBot α]
    {s : Set α} (hc : CUM s) (h0 : ⊥ ∉ s) (hd : ∀ ⦃x y⦄, x ∈ s → y ≤ x → y ≠ ⊥ → y ∈ s)
    (hq : ¬ QUA s) : IsUnbounded s :=
  ⟨.of_forall_le h0 hd, .of_cum hc, hq⟩

variable [Fintype α] [DecidableEq α] [DecidableLE α] [DecidableLT α] [DecidablePred (· ∈ s)]

instance : Decidable (IsDivisive s) := inferInstanceAs (Decidable (∀ x ∈ s, _ → ∃ y < x, _))

instance : Decidable (IsCumulative s) :=
  decidable_of_iff (∀ x ∈ s, ¬ (∀ y ∈ s, y ≤ x) → ∃ y, x < y ∧ y ∈ s) Iff.rfl

instance : Decidable (QUA s) :=
  decidable_of_iff (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ x ≤ y) Iff.rfl

instance : Decidable (IsUnbounded s) := decidable_of_iff _ (isUnbounded_iff s).symm

end Boundedness

/-! ### Quantities

A quantity of individuals is the pluralities whose number lies in a set `S` of numbers, the
preimage of `S` under `Finset.card`. Whether it is divisive, cumulative or diverse depends on `S`
and on the number of individuals there are. -/

section Card

variable {ι : Type*} [Fintype ι] {S : Set ℕ}

theorem isDivisive_card_preimage_iff :
    IsDivisive (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      (∀ k ∈ S, Fintype.card ι < k) ∨ (0 ∉ S ∧ 1 ∈ S) := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    obtain ⟨hex, h01⟩ := hc
    have hex' : ∃ k, k ∈ S ∧ k ≤ Fintype.card ι := by simpa using hex
    obtain ⟨hmS, hmn⟩ := Nat.find_spec hex'
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := Nat.find hex') (by rw [Finset.card_univ]; exact hmn)
    by_cases h1 : Nat.find hex' = 1
    · refine h01 ⟨fun h0 ↦ ?_, h1 ▸ hmS⟩
      exact absurd (Nat.find_min' hex' ⟨h0, Nat.zero_le _⟩) (by omega)
    · obtain ⟨y, hy, hyS⟩ := h t (by simpa [ht] using hmS)
        (by rw [isAtom_finset_iff_card_eq_one, ht]; exact h1)
      have := Finset.card_lt_card hy
      exact absurd (Nat.find_min' hex' ⟨hyS, by omega⟩) (by omega)
  · rintro (h | ⟨h0, h1⟩) x hx ha
    · exact absurd (h _ hx) (Finset.card_le_univ x).not_gt
    · rw [isAtom_finset_iff_card_eq_one] at ha
      have hx0 : x.card ≠ 0 := fun h ↦ h0 (h ▸ hx)
      obtain ⟨y, hyx, hy⟩ := Finset.exists_subset_card_eq (s := x) (n := 1) (by omega)
      exact ⟨y, Finset.ssubset_iff_subset_ne.2 ⟨hyx, fun h ↦ ha (h ▸ hy)⟩, by simpa [hy] using h1⟩

theorem isCumulative_card_preimage_iff :
    IsCumulative (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      Fintype.card ι ∈ S ∨ ∀ k ∈ S, k ≤ Fintype.card ι → k = 0 := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hc
    rw [not_or] at hc
    obtain ⟨hn, hex⟩ := hc
    push Not at hex
    obtain ⟨k, hkS, hkn, hk0⟩ := hex
    have hex' : ∃ d, Fintype.card ι - d ∈ S ∧ d < Fintype.card ι :=
      ⟨Fintype.card ι - k, by rwa [Nat.sub_sub_self hkn], by omega⟩
    obtain ⟨hdS, hdn⟩ := Nat.find_spec hex'
    have hd0 : Nat.find hex' ≠ 0 := fun h0 ↦ hn (by simpa [h0] using hdS)
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
      (n := Fintype.card ι - Nat.find hex') (by simp)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ t := by
      by_contra hall
      push Not at hall
      have : t = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      rw [this, Finset.card_univ] at ht
      omega
    obtain ⟨u, hau, hu⟩ := Finset.exists_superset_card_eq (s := ({a} : Finset ι))
      (n := Fintype.card ι - Nat.find hex') (by simp; omega) (by omega)
    obtain ⟨y, hty, hyS⟩ := h t (by simpa [ht] using hdS) fun hub ↦
      ha (hub (show u ∈ Finset.card ⁻¹' S by simpa [hu] using hdS) (hau (by simp)))
    have h1 := Finset.card_lt_card hty
    have h2 := Finset.card_le_univ y
    refine absurd (Nat.find_min' hex' (m := Fintype.card ι - y.card) ⟨?_, by omega⟩) (by omega)
    rwa [Nat.sub_sub_self h2]
  · rintro (hn | h0) x hx hub
    · refine ⟨Finset.univ, lt_of_le_of_ne (Finset.subset_univ x) fun h ↦ hub ?_, by simpa using hn⟩
      exact h ▸ fun y _ ↦ Finset.subset_univ y
    · refine absurd (fun y hy ↦ ?_) hub
      have := h0 _ hy (Finset.card_le_univ y)
      rw [Finset.card_eq_zero.1 this]
      exact Finset.empty_subset x

theorem qua_card_preimage_iff :
    QUA (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      ∀ k ∈ S, ∀ m ∈ S, k ≤ Fintype.card ι → m ≤ Fintype.card ι → k = m := by
  refine ⟨fun h ↦ ?_, fun h x hx y hy hne hle ↦ hne ?_⟩
  · have key : ∀ k ∈ S, ∀ m ∈ S, m ≤ Fintype.card ι → ¬ k < m := fun k hk m hm hmn hkm ↦ by
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset ι)) (n := m) (by rw [Finset.card_univ]; exact hmn)
      obtain ⟨u, hut, hu⟩ := Finset.exists_subset_card_eq (s := t) (n := k) (by omega)
      exact h (show u ∈ Finset.card ⁻¹' S by simpa [hu] using hk)
        (show t ∈ Finset.card ⁻¹' S by simpa [ht] using hm) (fun he ↦ by rw [he] at hu; omega) hut
    intro k hk m hm hkn hmn
    exact le_antisymm (not_lt.1 (key m hm k hk hkn)) (not_lt.1 (key k hk m hm hmn))
  · exact Finset.eq_of_subset_of_card_le hle
      (h _ hy _ hx (Finset.card_le_univ y) (Finset.card_le_univ x)).le

/-- A quantity is unbounded exactly when it holds of a single individual and of all the
individuals together and not of none, and there are two individuals: the numbers in between do
not matter. -/
theorem isUnbounded_card_preimage_iff :
    IsUnbounded (Finset.card ⁻¹' S : Set (Finset ι)) ↔
      0 ∉ S ∧ 1 ∈ S ∧ Fintype.card ι ∈ S ∧ 2 ≤ Fintype.card ι := by
  rw [isUnbounded_iff, isDivisive_card_preimage_iff, isCumulative_card_preimage_iff,
    qua_card_preimage_iff]
  refine ⟨fun ⟨hd, hc, hq⟩ ↦ ?_, fun ⟨h0, h1, hn, h2⟩ ↦ ⟨.inr ⟨h0, h1⟩, .inl hn,
    fun hq ↦ absurd (hq 1 h1 _ hn (by omega) le_rfl) (by omega)⟩⟩
  obtain ⟨k, hk, hkn⟩ : ∃ k ∈ S, k ≤ Fintype.card ι := by
    by_contra hne
    push Not at hne
    exact hq fun k hk m _ hkn _ ↦ absurd hkn (hne k hk).not_ge
  rcases hd with hd | ⟨h0, h1⟩
  · exact absurd (hd k hk) (by omega)
  refine ⟨h0, h1, hc.resolve_right fun h ↦ h0 (h k hk hkn ▸ hk), ?_⟩
  by_contra h2
  refine hq fun a ha b hb han hbn ↦ ?_
  have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
  have hb0 : b ≠ 0 := fun h ↦ h0 (h ▸ hb)
  omega

theorem isUnbounded_card_preimage_Ici_one_iff :
    IsUnbounded (Finset.card ⁻¹' Set.Ici 1 : Set (Finset ι)) ↔ 2 ≤ Fintype.card ι := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Ici]
  omega

/-- The pluralities of at least `k` individuals, for `k` at least two, are bounded however many
individuals there are: a bare plural on its exclusive reading, *many*, a quantity above a
standard. -/
theorem not_isUnbounded_card_preimage_Ici {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsUnbounded (Finset.card ⁻¹' Set.Ici k : Set (Finset ι)) := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Ici]
  omega

-- *Few*, the pluralities of at most `k`, is bounded except where there are between two and `k`
-- individuals.
theorem isUnbounded_card_preimage_Icc_one_iff {k : ℕ} :
    IsUnbounded (Finset.card ⁻¹' Set.Icc 1 k : Set (Finset ι)) ↔
      2 ≤ Fintype.card ι ∧ Fintype.card ι ≤ k := by
  rw [isUnbounded_card_preimage_iff]
  simp only [Set.mem_Icc]
  omega

-- A quantity of one individual or all of them is unbounded, though it is not closed under
-- parts: unboundedness reads only the two ends.
theorem isUnbounded_card_preimage_pair (h : 2 ≤ Fintype.card ι) :
    IsUnbounded (Finset.card ⁻¹' {1, Fintype.card ι} : Set (Finset ι)) :=
  isUnbounded_card_preimage_iff.2 ⟨by simp; omega, by simp, by simp, h⟩

end Card

/-! ### The case of the object -/

section Model

open Finset Examples

/-- The pluralities of four individuals whose number satisfies `p`. -/
def ofCard (p : ℕ → Prop) [DecidablePred p] : Finset (Finset (Fin 4)) :=
  univ.filter fun s ↦ p s.card

theorem coe_ofCard (p : ℕ → Prop) [DecidablePred p] :
    (ofCard p : Set (Finset (Fin 4))) = Finset.card ⁻¹' {k | p k} := by
  ext; simp [ofCard]

/-- A reading of a verb, bounded or unbounded ([+B] and [−B]). -/
inductive Reading
  | bounded | unbounded
  deriving DecidableEq, Repr, Fintype

/-- A reading of an object noun phrase, which Finnish does not mark for definiteness. -/
inductive Definiteness
  | definite | indefinite
  deriving DecidableEq, Repr, Fintype

/-- The verbs of (1)-(4) by their readings: *ampua* 'shoot (dead), shoot at' has both, *saada*
'get' and *omistaa* 'own' only a bounded one and *etsiä* 'seek' only an unbounded one. -/
def readings : Verb → Finset Reading
  | .ampua => univ
  | .saada | .omistaa => {.bounded}
  | .etsia => {.unbounded}

/-- The denotation of an object on a reading, among four individuals: 'a bear' and 'the bear',
'two bears' and 'the two bears', and 'bears', any plurality with the atoms included, and 'the
bears'. -/
def denote : Object → Definiteness → Finset (Finset (Fin 4))
  | .singular, .indefinite => ofCard (· = 1)
  | .singular, .definite => {{0}}
  | .numeral, .indefinite => ofCard (· = 2)
  | .numeral, .definite => {{0, 1}}
  | .plural, .indefinite => ofCard (1 ≤ ·)
  | .plural, .definite => {univ}

/-- The case of the object as a Finnish case. -/
def _root_.Kiparsky1998.Examples.ObjectCase.toCase : ObjectCase → Finnish.Case
  | .part => .part
  | .acc => .acc

variable (unbounded : Finset (Finset (Fin 4)) → Prop)

/-- (38) and (41): the object case `c` is licensed under the verb reading `r` and the object
denotation `d` if it is the partitive exactly when the verb phrase is unbounded, that is, when
the verb or the object is. -/
def Licenses (r : Reading) (d : Finset (Finset (Fin 4))) (c : Finnish.Case) : Prop :=
  c = .part ↔ r = .unbounded ∨ unbounded d

instance [DecidablePred unbounded] (r : Reading) (d : Finset (Finset (Fin 4)))
    (c : Finnish.Case) : Decidable (Licenses unbounded r d c) :=
  inferInstanceAs (Decidable (_ ↔ _))

/-- The rows of (1)-(4), all 24 read, are acceptable exactly when a reading of the verb and a
reading of the object license the case. -/
def Fits [DecidablePred unbounded] (readings : Verb → Finset Reading)
    (denote : Object → Definiteness → Finset (Finset (Fin 4))) : Prop :=
  Datum.Checks (fun e ↦ do pure (← verb e, ← object e, ← objectCase e))
    (fun x ↦ Judgment.Band.ofProp
      (∃ r ∈ readings x.1, ∃ δ, Licenses unbounded r (denote x.2.1 δ) x.2.2.toCase))
    Examples.all 24

instance [DecidablePred unbounded] (readings : Verb → Finset Reading)
    (denote : Object → Definiteness → Finset (Finset (Fin 4))) :
    Decidable (Fits unbounded readings denote) :=
  inferInstanceAs (Decidable (Datum.Checks _ _ _ _))

end Model

/-- Kiparsky's unboundedness of a quantity among four individuals. -/
abbrev Unbounded (d : Finset (Finset (Fin 4))) : Prop := IsUnbounded (d : Set (Finset (Fin 4)))

open Examples in
theorem unbounded_denote_plural_indefinite : Unbounded (denote .plural .indefinite) := by
  rw [Unbounded, denote, coe_ofCard]
  exact isUnbounded_card_preimage_Ici_one_iff.2 (by simp)

open Examples in
/-- A partitive plural object is read as definite or indefinite under an unbounded verb and as
indefinite only under a bounded one, so that with *ampua* 'shoot' it has three readings. -/
theorem licenses_plural_part_iff (r : Reading) (δ : Definiteness) :
    Licenses Unbounded r (denote .plural δ) .part ↔ r = .unbounded ∨ δ = .indefinite := by
  revert r δ; decide +kernel

/-- The case rule derives the acceptability of the paradigm of *shoot*, *get*, *seek* and *own*
from the verbs' readings and the boundedness of the objects' denotations. -/
theorem paradigm_checks : Fits Unbounded readings denote := by
  decide +kernel

open Examples in
/-- Resultativity is not the criterion: classing *omistaa* 'own', which is irresultative, with
*etsiä* 'seek' rather than with *saada* 'get' fails the paradigm. -/
theorem not_fits_resultativity :
    ¬ Fits Unbounded (fun v ↦ if v = .omistaa then {.unbounded} else readings v) denote := by
  decide +kernel

open Examples in
-- The paradigm needs the inclusive bare plural: on the exclusive reading *saa-n karhu-j-a* 'I'll
-- get bears' is predicted unacceptable.
theorem not_fits_exclusive :
    ¬ Fits Unbounded readings (fun o δ ↦
      if o = .plural ∧ δ = .indefinite then ofCard (2 ≤ ·) else denote o δ) := by
  decide +kernel

-- The paradigm does not separate unboundedness from the failure of quantization: its six object
-- denotations are unbounded exactly when they are not quantized.
theorem fits_not_qua :
    Fits (fun d ↦ ¬ QUA (d : Set (Finset (Fin 4)))) readings denote := by
  decide +kernel

end Kiparsky1998
