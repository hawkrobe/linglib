module

public import Linglib.Data.Examples.Snyder2026
public import Mathlib.Data.Set.Card
public import Linglib.Semantics.Reference.Iota
public import Linglib.Data.Examples.Readers
public import Mathlib.Data.Set.List

/-!
# Snyder (2026): Numbers as Kinds

Polymorphic Contextualism takes the lexical meaning of *two* to be an atomic predicate, true of
whatever falls under the kind TWO: a numeral token, a subkind such as the two of the naturals, or
TWO itself. The numeral is the definite of that predicate among the atoms a context makes salient,
and a close appositive *the N two* is the definite of its intersection with the noun. Its rivals
give the numeral one referent in every context, a number for Substantivalism and a nominalized
cardinality predicate for Adjectivalism, and build the close appositive from the identity
predicate of that referent.

A close appositive built on a numeral with one referent refers to that referent whatever its
noun, so *the natural number two* and *the real number two* corefer, and so do *the von Neumann
ordinal two* and *the Zermelo ordinal two*. On the lexical predicate a close appositive whose noun
names a number system refers to the subkind of that system, appositives naming different systems
refer to different subkinds, so that both answers to Benacerraf's question can be true, and with
several subkinds salient and no system named the numeral has no referent.

A count is the number of atoms of the lexical predicate that a context makes salient. With the
tokens on a board salient it is the number of tokens that fall under the kind, and with the
subkinds they instantiate salient it is the number of those subkinds, so *how many twos are in the
equation* has the answers three and one.

## Implementation notes

* The atoms are the tokens, subkinds and kinds of any three types, with a map `inst` from a
  token to the subkind it instantiates and a map `sup` from a subkind to its kind. A context is
  the set of atoms it makes salient, and the definite is `iota`, undefined when no atom or several
  are salient.
* The partitions of tokens by the number they represent and of numbers by their system are the
  kernels of `inst` and of the system map. On the board a number is a pair of a system and a
  value, so a system and a kind determine a subkind.
* The rivals' close appositive is stated for any referent, so one theorem covers the number of
  Substantivalism and the nominalized cardinality predicate of Adjectivalism.
* A board is the list of what its marks represent; a token is a position in the list and
  instantiates the entry there. The equation of (25) and (85) has one number system in play, so
  each of its numbers is its own kind.
* The count theorems give a correct answer under one choice of atoms and do not say that the
  answers are the only ones.
* The cardinal uses, which every account derives from a number by the same shifts, and the
  specificational sentences are not formalized.

## References

* [snyder-2026]
* [mendia-2020]
* [sharvy-1980]
* [partee-1987]
* [benacerraf-1965]
-/

@[expose] public section

namespace Snyder2026

/-! ### Numerals with one referent (section 3.1) -/

section Invariant

variable {E : Type*} {N₁ N₂ : Set E} {n a a₁ a₂ : E}

/-- The close appositive *the N₁ two* of (18), built from the identity predicate of the numeral's
referent `n`, refers to `n` if to anything. -/
theorem eq_of_mem_iota_inter_singleton (h : a ∈ iota (N₁ ∩ {n})) : a = n :=
  (mem_iota.1 h).1.2

-- (19), (20): *the natural number two* and *the real number two* corefer
theorem eq_of_mem_iota_inter_singleton_of_mem_iota_inter_singleton
    (h₁ : a₁ ∈ iota (N₁ ∩ {n})) (h₂ : a₂ ∈ iota (N₂ ∩ {n})) : a₁ = a₂ :=
  (eq_of_mem_iota_inter_singleton h₁).trans (eq_of_mem_iota_inter_singleton h₂).symm

end Invariant

/-! ### Numbers as kinds (sections 4 and 5) -/

section Kinds

variable {T N V σ : Type*}

/-- The atoms of relativized atomicity: a token, the subkind it instantiates, and the kind that
subkind falls under each count as one. -/
inductive Atom (T N V : Type*)
  | token (t : T)
  | subkind (n : N)
  | kind (v : V)

variable (inst : T → N) (sup : N → V) {v : V}

/-- The kind an atom falls under: that of the subkind a token instantiates, that of a subkind, or
the kind itself. -/
def Atom.kindOf : Atom T N V → V
  | .token t => sup (inst t)
  | .subkind n => sup n
  | .kind v => v

/-- (73): the lexical extension of a number word is the atoms that fall under its kind, whether
tokens, subkinds, or the kind itself. -/
def lex (v : V) : Set (Atom T N V) := Atom.kindOf inst sup ⁻¹' {v}

-- (86), `snyder2026_76g`: a context with one salient atom
theorem iota_lex_inter_singleton {a : Atom T N V} (ha : a ∈ lex inst sup v) :
    iota (lex inst sup v ∩ {a}) = Part.some a := by
  rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ha), iota_singleton]

-- (47d), `snyder2026_4b`: a context of kinds
theorem iota_lex_inter_range_kind (v : V) :
    iota (lex inst sup v ∩ Set.range Atom.kind) = Part.some (.kind v) := by
  have : lex inst sup v ∩ Set.range Atom.kind = {.kind v} := by
    ext a
    cases a <;> simp [lex, Atom.kindOf, eq_comm]
  rw [this, iota_singleton]

theorem subkind_mem_iota_lex_inter_image {M : Set N} {n : N} :
    Atom.subkind n ∈ iota (lex inst sup v ∩ Atom.subkind '' M) ↔ n ∈ iota (M ∩ sup ⁻¹' {v}) := by
  simp only [mem_iota, Set.mem_inter_iff, Set.mem_image, Atom.subkind.injEq, exists_eq_right,
    Set.mem_preimage, Set.mem_singleton_iff, lex, Atom.kindOf, and_imp, forall_exists_index]
  exact ⟨fun ⟨⟨hv, hn⟩, hu⟩ ↦ ⟨⟨hn, hv⟩, fun m hm hmv ↦ Atom.subkind.inj (hu _ hmv m hm rfl)⟩,
    fun ⟨⟨hn, hv⟩, hu⟩ ↦ ⟨⟨hv, hn⟩, fun _ hmv m hm e ↦ by subst e; exact congrArg _ (hu m hm hmv)⟩⟩

/-- When a system and a kind together determine a subkind, the close appositive whose modifier
names the system of `n` refers to `n`, as *the natural number two* refers to the two of the
naturals (87). -/
theorem subkind_mem_iota_lex_inter_system (sys : N → σ)
    (h : Function.Injective fun n ↦ (sys n, sup n)) (n : N) :
    Atom.subkind n ∈ iota (lex inst sup (sup n) ∩ Atom.subkind '' (sys ⁻¹' {sys n})) :=
  (subkind_mem_iota_lex_inter_image inst sup).2 <| mem_iota.2
    ⟨⟨rfl, rfl⟩, fun _ hm ↦ h (Prod.ext hm.1 hm.2)⟩

/-- Close appositives whose modifiers name different systems refer to different subkinds, so
*the von Neumann ordinal two* and *the Zermelo ordinal two* need not corefer ((20), (83)). -/
theorem ne_of_mem_iota_lex_inter_system (sys : N → σ) {s₁ s₂ : σ} (h : s₁ ≠ s₂)
    {a₁ a₂ : Atom T N V}
    (h₁ : a₁ ∈ iota (lex inst sup v ∩ Atom.subkind '' (sys ⁻¹' {s₁})))
    (h₂ : a₂ ∈ iota (lex inst sup v ∩ Atom.subkind '' (sys ⁻¹' {s₂}))) : a₁ ≠ a₂ := by
  obtain ⟨n₁, hn₁, rfl⟩ := (mem_iota.1 h₁).1.2
  obtain ⟨n₂, hn₂, rfl⟩ := (mem_iota.1 h₂).1.2
  exact fun e ↦ h (hn₁.symm.trans ((congrArg sys (Atom.subkind.inj e)).trans hn₂))

/-- Without a modifier or a salient system, *the number two* has no referent when two subkinds
fall under the kind (87). -/
theorem iota_lex_inter_range_subkind_eq_none {n m : N} (hn : sup n = v) (hm : sup m = v)
    (hne : n ≠ m) : iota (lex inst sup v ∩ Set.range Atom.subkind) = Part.none :=
  iota_eq_none_of_ne (e := .subkind n) (e' := .subkind m) ⟨hn, n, rfl⟩ ⟨hm, m, rfl⟩
    fun e ↦ hne (Atom.subkind.inj e)

-- (85b), (85c): the tokens of one subkind are several tokens and one type
theorem ncard_image_inst_eq_one {X : Set T} (hX : X.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ X, inst x = inst y) : (inst '' X).ncard = 1 :=
  let ⟨a, ha⟩ := hX
  Set.ncard_eq_one.2 ⟨inst a, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨a, ha, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact h x hx a ha⟩⟩

/-! ### Counting (sections 4.2 and 5.1) -/

/-- With tokens salient, the atoms of the lexical predicate are the tokens that fall under its
kind. -/
theorem ncard_lex_inter_image_token (X : Set T) :
    (lex inst sup v ∩ Atom.token '' X).ncard = (X ∩ (sup ∘ inst) ⁻¹' {v}).ncard := by
  have : lex inst sup v ∩ Atom.token '' X = Atom.token '' (X ∩ (sup ∘ inst) ⁻¹' {v}) := by
    ext a
    cases a <;> simp [lex, Atom.kindOf, and_comm]
  rw [this, Set.ncard_image_of_injective _ fun _ _ h ↦ Atom.token.inj h]

/-- With subkinds salient, the atoms of the lexical predicate are the subkinds that fall under
its kind. -/
theorem ncard_lex_inter_image_subkind (M : Set N) :
    (lex inst sup v ∩ Atom.subkind '' M).ncard = (M ∩ sup ⁻¹' {v}).ncard := by
  have : lex inst sup v ∩ Atom.subkind '' M = Atom.subkind '' (M ∩ sup ⁻¹' {v}) := by
    ext a
    cases a <;> simp [lex, Atom.kindOf, and_comm]
  rw [this, Set.ncard_image_of_injective _ fun _ _ h ↦ Atom.subkind.inj h]

end Kinds

/-! ### The numbers of the board (section 4.3) -/

/-- The number systems of the board. -/
inductive MathSystem
  | nat | rat | real
  deriving DecidableEq

/-- The numbers a token on the board may represent. -/
inductive Value
  | one | two
  deriving DecidableEq

-- (81), (82), `snyder2026_1e`
theorem subkind_mem_iota_lex_inter_system_board (s : MathSystem) :
    (Atom.subkind (s, Value.two) : Atom ((MathSystem × Value) × ℕ) (MathSystem × Value) Value) ∈
      iota (lex Prod.fst Prod.snd Value.two ∩ Atom.subkind '' (Prod.fst ⁻¹' {s})) :=
  subkind_mem_iota_lex_inter_system Prod.fst Prod.snd Prod.fst (fun _ _ h ↦ h) (s, Value.two)

/-! ### The boards of (25), (68) and (85) -/

/-- The numerals of the equation `2 × (3 + 5) = (2 × 3) + (2 × 5)`, in order. -/
def equation : List ℕ := [2, 3, 5, 2, 3, 2, 5]

/-- The board of (68): two natural ones, a rational and a real one, a natural two, two rational
twos and a real two. -/
def board : List (MathSystem × Value) :=
  [(.nat, .one), (.nat, .one), (.rat, .one), (.real, .one),
    (.nat, .two), (.rat, .two), (.rat, .two), (.real, .two)]

theorem ncard_range_get_equation : (Set.range equation.get).ncard = 3 := by
  rw [Set.range_list_get, ← List.coe_toFinset, Set.ncard_coe_finset]
  decide

theorem ncard_range_get_board : (Set.range board.get).ncard = 6 := by
  rw [Set.range_list_get, ← List.coe_toFinset, Set.ncard_coe_finset]
  decide

theorem ncard_lex_inter_range_token_equation :
    (lex equation.get id 2 ∩ Set.range Atom.token).ncard = 3 := by
  have : (Set.univ ∩ (id ∘ equation.get) ⁻¹' {2} : Set (Fin equation.length)) =
      ↑(Finset.univ.filter fun i ↦ equation.get i = 2) := by
    ext i
    simp
  rw [← Set.image_univ, ncard_lex_inter_image_token, this, Set.ncard_coe_finset]
  decide

theorem ncard_lex_inter_image_subkind_equation :
    (lex equation.get id 2 ∩ Atom.subkind '' Set.range equation.get).ncard = 1 := by
  have : ({x | x ∈ equation} ∩ id ⁻¹' {2} : Set ℕ) = {2} := by
    ext x
    simp [equation]
  rw [ncard_lex_inter_image_subkind, Set.range_list_get, this, Set.ncard_singleton]

/-! ### The examples -/

/-- (25): the numbers in the equation are seven as tokens and three as the numbers the tokens
represent. -/
theorem count_numbers_equation :
    Examples.ex_25b.nat? "count" = some (Nat.card (Fin equation.length)) ∧
      Examples.ex_25c.nat? "count" = some (Set.range equation.get).ncard := by
  rw [Nat.card_fin, ncard_range_get_equation]
  decide

-- (68)
theorem count_numbers_board :
    Examples.ex_68b.nat? "count" = some (Nat.card (Fin board.length)) ∧
      Examples.ex_68c.nat? "count" = some (Set.range board.get).ncard := by
  rw [Nat.card_fin, ncard_range_get_board]
  decide

/-- (85): the twos in the equation are three with its tokens salient and one with the numbers
they represent salient. -/
theorem count_twos_equation :
    Examples.ex_85b.nat? "count" =
        some (lex equation.get id 2 ∩ Set.range Atom.token).ncard ∧
      Examples.ex_85c.nat? "count" =
        some (lex equation.get id 2 ∩ Atom.subkind '' Set.range equation.get).ncard := by
  rw [ncard_lex_inter_range_token_equation, ncard_lex_inter_image_subkind_equation]
  decide

end Snyder2026
