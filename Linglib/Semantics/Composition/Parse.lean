/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.ModelTheory.ManySorted.Comap
public import Linglib.Semantics.Composition.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Data.List.Forall2

/-!
# The derivations over a string

A lexicon gives each word the typed items it may be. A derivation *lies over* a string of words
when its leaves, left to right, are items of the words in order. For a language of binary rules
whose rules for two given sorts can be listed, the derivations over a string can be listed: a
word has its items, and a longer string is split at every point, with every rule that applies to a
derivation of each part. The list is sound and complete.

An expression is *accepted* for a property of derivations when some derivation over it has the
property, so acceptance survives every extension of the lexicon and the failure of acceptance
does not. A set of *items*, strings with sorts, is *closed* when it holds the items of each word
and, with two adjacent items, every item a rule makes of them. The derivable items are the least
closed set, so that a string has no derivation of a sort exactly when some closed set leaves that
item out.

## Main definitions

* `ManySorted.Language.Term.leaves`: the items at the leaves of a term, left to right.
* `ManySorted.Language.LeavesOver`: the leaves are items of the words of a string, in order.
* `ManySorted.Language.parses`: every derivation over a string.
* `ManySorted.Language.Accepted`: some derivation over a string has a given property.
* `ManySorted.Language.Derivable`, `ManySorted.Language.ClosedItems`: the items with a
  derivation, and the sets of items closed under the lexicon and the rules.
* `ManySorted.Language.meanings`: the meanings of a string at a sort, the values of its
  derivations.
* `ManySorted.Language.Term.bracketing`: the bracketing of a derivation, an element of the free
  magma on its leaves, whose image in the free semigroup is the string.

## Main results

* `ManySorted.Language.mem_parses_iff`: a derivation is listed if and only if it lies over the
  string.
* `ManySorted.Language.Accepted.mono`: acceptance survives every extension of the lexicon.
* `ManySorted.Language.not_derivable_iff`: a string has no derivation of a sort if and only if
  some closed set of items leaves the item out.

## Implementation notes

* The list holds every derivation, so its length can grow exponentially with the string. The
  sorts derivable for each substring, which is all that `Derivable` needs, are not computed
  separately here.
* For a finite set of sorts a lexicon and a language of binary rules are a context-free grammar
  in Chomsky normal form, and a closed set of items is a set closed under its rules.

## References

* [hopcroft-motwani-ullman-2000]
-/

@[expose] public section

universe u v w x y

open ManySorted

namespace ManySorted.Language

variable {T : Type u} {L : Language.{u, v} T} {W : T → Type w} {Lx : Type x}

/-- The items at the leaves of a term, left to right. -/
def Term.leaves : {σ : Signature T} → L.Term W σ → List (Sigma W)
  | _, .var x => [⟨_, x⟩]
  | _, .func _ r => r.leaves
  | _, .prod a b => a.leaves ++ b.leaves
  | _, .nil => []

@[simp] theorem Term.leaves_leaf {a : T} (x : W a) :
    (Deriv.leaf x : L.Deriv W a).leaves = [⟨a, x⟩] :=
  rfl

@[simp] theorem Term.leaves_binary {a b c : T} (f : L.Binary a b c) (d₁ : L.Deriv W a)
    (d₂ : L.Deriv W b) : (Deriv.binary f d₁ d₂).leaves = d₁.leaves ++ d₂.leaves := rfl

/-- A derivation in a language of binary rules is a lexical item or a rule over two derivations. -/
theorem Deriv.eq_leaf_or_eq_binary [L.IsBinary] {a : T} (d : L.Deriv W a) :
    (∃ x, d = .leaf x) ∨ ∃ l r, ∃ (f : L.Binary l r a) (d₁ : L.Deriv W l) (d₂ : L.Deriv W r),
      d = .binary f d₁ d₂ := by
  cases d with
  | var x => exact .inl ⟨x, rfl⟩
  | @func σ _ f r =>
    match σ, f, r with
    | .prod (.of l) (.of r'), f, .prod d₁ d₂ => exact .inr ⟨l, r', f, d₁, d₂, rfl⟩
    | .nil, f, _ => exact ((IsBinary.isEmpty_of_ne .nil a fun _ _ h ↦ nomatch h).false f).elim
    | .of b, f, _ => exact ((IsBinary.isEmpty_of_ne (.of b) a fun _ _ h ↦ nomatch h).false f).elim
    | .prod .nil τ, f, _ =>
      exact ((IsBinary.isEmpty_of_ne (.prod .nil τ) a fun _ _ h ↦ nomatch h).false f).elim
    | .prod (.prod σ₁ σ₂) τ, f, _ =>
      exact ((IsBinary.isEmpty_of_ne (.prod (.prod σ₁ σ₂) τ) a fun _ _ h ↦ nomatch h).false f).elim
    | .prod (.of b) .nil, f, _ =>
      exact ((IsBinary.isEmpty_of_ne (.prod (.of b) .nil) a fun _ _ h ↦ nomatch h).false f).elim
    | .prod (.of b) (.prod τ₁ τ₂), f, _ =>
      exact ((IsBinary.isEmpty_of_ne (.prod (.of b) (.prod τ₁ τ₂)) a
        fun _ _ h ↦ nomatch h).false f).elim

/-- A shape with at least one argument. -/
def _root_.ManySorted.Signature.Positive : Signature T → Prop
  | .nil => False
  | .of _ => True
  | .prod σ τ => σ.Positive ∨ τ.Positive

theorem Term.leaves_ne_nil_of_positive [L.IsBinary] {σ : Signature T} (t : L.Term W σ) :
    σ.Positive → t.leaves ≠ [] := by
  induction t with
  | var x => exact fun _ ↦ List.cons_ne_nil _ _
  | @func σ' a f r ih =>
    intro _
    refine ih ?_
    by_cases h : ∃ l r', σ' = .prod (.of l) (.of r')
    · obtain ⟨l, r', rfl⟩ := h
      exact .inl trivial
    · exact ((IsBinary.isEmpty_of_ne σ' a fun l r' he ↦ h ⟨l, r', he⟩).false f).elim
  | prod a b iha ihb =>
    rintro (h | h) he
    · exact iha h (List.append_eq_nil_iff.1 he).1
    · exact ihb h (List.append_eq_nil_iff.1 he).2
  | nil => exact fun h ↦ h.elim

theorem Term.leaves_ne_nil [L.IsBinary] {a : T} (d : L.Deriv W a) : d.leaves ≠ [] :=
  Term.leaves_ne_nil_of_positive d trivial

variable [L.LocallyFinite] (lex : Lx → List (Sigma W))

/-- Every derivation over a string of words: a word is one of its items, and a longer string is
split at every point, with every rule that applies to a derivation of each part. -/
def parsesAux : ℕ → List Lx → List (Σ a, L.Deriv W a)
  | _, [] => []
  | _, [w] => (lex w).map fun x ↦ ⟨x.1, .leaf x.2⟩
  | 0, _ :: _ :: _ => []
  | fuel + 1, w₁ :: w₂ :: ws => (List.range (ws.length + 1)).flatMap fun i ↦
      (parsesAux fuel ((w₁ :: w₂ :: ws).take (i + 1))).flatMap fun d₁ ↦
        (parsesAux fuel ((w₁ :: w₂ :: ws).drop (i + 1))).flatMap fun d₂ ↦
          (LocallyFinite.binaryRules (L := L) d₁.1 d₂.1).map fun f ↦
            ⟨f.1, .binary f.2 d₁.2 d₂.2⟩

/-- Every derivation over a string of words. -/
def parses (ws : List Lx) : List (Σ a, L.Deriv W a) :=
  parsesAux lex ws.length ws

/-- The leaves of a derivation are items of the words of a string, in order. -/
def LeavesOver (ws : List Lx) (l : List (Sigma W)) : Prop :=
  List.Forall₂ (fun w x ↦ x ∈ lex w) ws l

/-- Soundness: a derivation the parser lists lies over the string. -/
theorem leavesOver_of_mem_parsesAux : ∀ (fuel : ℕ) (ws : List Lx) (d : Σ a, L.Deriv W a),
    d ∈ parsesAux lex fuel ws → LeavesOver lex ws d.2.leaves
  | _, [], d, h => by simp [parsesAux] at h
  | _, [w], d, h => by
    simp only [parsesAux, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact .cons hx .nil
  | 0, _ :: _ :: _, d, h => by simp [parsesAux] at h
  | fuel + 1, w₁ :: w₂ :: ws, d, h => by
    simp only [parsesAux, List.mem_flatMap, List.mem_map] at h
    obtain ⟨i, -, d₁, h₁, d₂, h₂, f, -, rfl⟩ := h
    have h : LeavesOver lex (List.take (i + 1) (w₁ :: w₂ :: ws) ++
        List.drop (i + 1) (w₁ :: w₂ :: ws))
        (d₁.2.leaves ++ d₂.2.leaves) :=
      List.rel_append (leavesOver_of_mem_parsesAux fuel _ d₁ h₁)
        (leavesOver_of_mem_parsesAux fuel _ d₂ h₂)
    rwa [List.take_append_drop] at h

/-- Completeness: every derivation over the string is listed, given fuel for its length. -/
theorem mem_parsesAux_of_leavesOver [L.IsBinary] : ∀ (fuel : ℕ) {a : T} (d : L.Deriv W a)
    (ws : List Lx),
    ws.length ≤ fuel → LeavesOver lex ws d.leaves →
      (⟨a, d⟩ : Σ a, L.Deriv W a) ∈ parsesAux lex fuel ws := by
  intro fuel
  induction fuel with
  | zero =>
    intro a d ws hlen hov
    have hnil : ws = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    subst hnil
    exact absurd (List.forall₂_nil_left_iff.1 hov) (Term.leaves_ne_nil d)
  | succ fuel ih =>
    intro a d ws hlen hov
    rcases Deriv.eq_leaf_or_eq_binary d with ⟨x, rfl⟩ | ⟨l, r, f, d₁, d₂, rfl⟩
    · obtain ⟨w, ws', hw, hws', rfl⟩ := List.forall₂_cons_right_iff.1 hov
      obtain rfl := List.forall₂_nil_right_iff.1 hws'
      simp only [parsesAux, List.mem_map]
      exact ⟨⟨a, x⟩, hw, rfl⟩
    · have hov' : LeavesOver lex ws (d₁.leaves ++ d₂.leaves) := hov
      have h₁ := List.forall₂_take_append ws _ _ hov'
      have h₂ := List.forall₂_drop_append ws _ _ hov'
      have hl := hov'.length_eq
      rw [List.length_append] at hl
      have n₁ : 0 < d₁.leaves.length := List.length_pos_of_ne_nil (Term.leaves_ne_nil d₁)
      have n₂ : 0 < d₂.leaves.length := List.length_pos_of_ne_nil (Term.leaves_ne_nil d₂)
      obtain ⟨w₁, w₂, ws', rfl⟩ : ∃ w₁ w₂ ws', ws = w₁ :: w₂ :: ws' := by
        match ws, hl with
        | [], hl => simp at hl; omega
        | [_], hl => simp at hl; omega
        | w₁ :: w₂ :: ws', _ => exact ⟨w₁, w₂, ws', rfl⟩
      simp only [List.length_cons] at hl hlen
      simp only [parsesAux, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨d₁.leaves.length - 1, by omega, ⟨l, d₁⟩, ?_, ⟨r, d₂⟩, ?_, ⟨a, f⟩,
        LocallyFinite.mem_symbols f, rfl⟩
      · have he : d₁.leaves.length - 1 + 1 = d₁.leaves.length := by omega
        rw [he]
        exact ih d₁ _ (by rw [List.length_take]; simp only [List.length_cons]; omega) h₁
      · have he : d₁.leaves.length - 1 + 1 = d₁.leaves.length := by omega
        rw [he]
        exact ih d₂ _ (by rw [List.length_drop]; simp only [List.length_cons]; omega) h₂

/-- The parser lists exactly the derivations over the string. -/
theorem mem_parses_iff [L.IsBinary] {ws : List Lx} {a : T} {d : L.Deriv W a} :
    (⟨a, d⟩ : Σ a, L.Deriv W a) ∈ parses lex ws ↔ LeavesOver lex ws d.leaves :=
  ⟨leavesOver_of_mem_parsesAux lex _ _ _, mem_parsesAux_of_leavesOver lex _ d ws (Nat.le_refl _)⟩

/-! ### Stars are fragile, acceptance is not -/

variable {lex} {lex' : Lx → List (Sigma W)}

theorem LeavesOver.mono (h : ∀ w, lex w ⊆ lex' w) {ws : List Lx} {l : List (Sigma W)}
    (ho : LeavesOver lex ws l) : LeavesOver lex' ws l :=
  ho.imp fun _ _ hx ↦ h _ hx

/-- A larger lexicon keeps every derivation a string had. -/
theorem parses_subset [L.IsBinary] (h : ∀ w, lex w ⊆ lex' w) (ws : List Lx) :
    parses (L := L) lex ws ⊆ parses lex' ws := fun ⟨_, _⟩ hd ↦
  (mem_parses_iff lex').2 (LeavesOver.mono h ((mem_parses_iff lex).1 hd))

variable (lex)

/-- A string is accepted when some derivation over it has the property a theory asks for. -/
def Accepted (P : (Σ a, L.Deriv W a) → Prop) (ws : List Lx) : Prop :=
  ∃ d ∈ parses (L := L) lex ws, P d

variable {lex}

/-- Acceptance survives every extension of the lexicon. -/
theorem Accepted.mono [L.IsBinary] (h : ∀ w, lex w ⊆ lex' w) {P : (Σ a, L.Deriv W a) → Prop}
    {ws : List Lx} : Accepted lex P ws → Accepted lex' P ws :=
  fun ⟨d, hd, hP⟩ ↦ ⟨d, parses_subset h ws hd, hP⟩

/-- A star is a claim about every lexicon the grammar could have: it holds in a smaller lexicon
whenever it holds in a larger one, and never the other way for free. -/
theorem not_accepted_anti [L.IsBinary] (h : ∀ w, lex w ⊆ lex' w)
    {P : (Σ a, L.Deriv W a) → Prop} {ws : List Lx} :
    ¬Accepted lex' P ws → ¬Accepted lex P ws :=
  mt (Accepted.mono h)

/-! ### The chart is the least certificate -/

variable (lex)

/-- A string has a derivation of a sort. -/
def Derivable (ws : List Lx) (a : T) : Prop :=
  ∃ d : L.Deriv W a, (⟨a, d⟩ : Σ a, L.Deriv W a) ∈ parses lex ws

/-- A set of items, strings with sorts, is closed when it holds the items of each word and, with
two adjacent items, every item a rule makes of them. -/
structure ClosedItems (C : List Lx → T → Prop) : Prop where
  word : ∀ (w : Lx) (x : Sigma W), x ∈ lex w → C [w] x.1
  rule : ∀ {u v : List Lx} {a b c : T}, C u a → C v b → Nonempty (L.Binary a b c) → C (u ++ v) c

variable {lex}

theorem ClosedItems.of_mem_parsesAux {C : List Lx → T → Prop} (hC : ClosedItems (L := L) lex C) :
    ∀ (fuel : ℕ) (ws : List Lx) (d : Σ a, L.Deriv W a), d ∈ parsesAux lex fuel ws → C ws d.1
  | _, [], d, h => by simp [parsesAux] at h
  | _, [w], d, h => by
    simp only [parsesAux, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact hC.word w x hx
  | 0, _ :: _ :: _, d, h => by simp [parsesAux] at h
  | fuel + 1, w₁ :: w₂ :: ws, d, h => by
    simp only [parsesAux, List.mem_flatMap, List.mem_map] at h
    obtain ⟨i, -, d₁, h₁, d₂, h₂, f, -, rfl⟩ := h
    have := hC.rule (hC.of_mem_parsesAux fuel _ d₁ h₁) (hC.of_mem_parsesAux fuel _ d₂ h₂) ⟨f.2⟩
    rwa [List.take_append_drop] at this

/-- Every closed set of items holds every derivable item. -/
theorem ClosedItems.derivable_le {C : List Lx → T → Prop} (hC : ClosedItems (L := L) lex C)
    {ws : List Lx} {a : T} (h : Derivable (L := L) lex ws a) : C ws a :=
  let ⟨_, hd⟩ := h
  hC.of_mem_parsesAux _ ws _ hd

/-- The derivable items are closed. -/
theorem closed_derivable [L.IsBinary] : ClosedItems (L := L) lex (Derivable (L := L) lex) where
  word w x hx := ⟨.leaf x.2, by
    show _ ∈ parsesAux lex 1 [w]
    simp only [parsesAux, List.mem_map]
    exact ⟨x, hx, rfl⟩⟩
  rule := by
    rintro u v a b c ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ ⟨f⟩
    exact ⟨.binary f d₁ d₂, (mem_parses_iff lex).2
      (List.rel_append ((mem_parses_iff lex).1 h₁) ((mem_parses_iff lex).1 h₂))⟩

/-- **The chart is the least certificate.** A string has no derivation of a sort exactly when
some closed set of items leaves that item out, and every such set holds all the derivable
items. -/
theorem not_derivable_iff [L.IsBinary] {ws : List Lx} {a : T} :
    ¬Derivable (L := L) lex ws a ↔ ∃ C, ClosedItems (L := L) lex C ∧ ¬C ws a :=
  ⟨fun h ↦ ⟨_, closed_derivable, h⟩, fun ⟨_, hC, h⟩ hd ↦ h (hC.derivable_le hd)⟩

end ManySorted.Language

/-! ### The meanings of a string -/

namespace ManySorted.Language

variable {T : Type u} {L L' : Language.{u, v} T} {W : T → Type w} {Lx : Type x}
  {D : T → Type y}

@[simp]
theorem LHom.leaves_onTerm (φ : L →ᴸ L') : ∀ {σ : Signature T} (t : L.Term W σ),
    (φ.onTerm t).leaves = t.leaves
  | _, .var _ => rfl
  | _, .func _ r => LHom.leaves_onTerm φ r
  | _, .prod a b => congrArg₂ (· ++ ·) (LHom.leaves_onTerm φ a) (LHom.leaves_onTerm φ b)
  | _, .nil => rfl

variable (lex : Lx → List (Sigma W)) (M : L.Structure D) (ρ : ∀ {a : T}, W a → D a)

/-- The meanings of a string at a sort: the values of the derivations of that sort over the
string. A grammar, a lexicon and a structure relate strings to meanings in this way, and two of
them make the same predictions when they give every string the same meanings. -/
def meanings (ws : List Lx) (a : T) : Set (D a) :=
  {v | ∃ d : L.Deriv W a, LeavesOver lex ws d.leaves ∧ d.realize M ρ = v}

variable {lex M ρ}

theorem mem_meanings {ws : List Lx} {a : T} {v : D a} :
    v ∈ meanings lex M ρ ws a ↔
      ∃ d : L.Deriv W a, LeavesOver lex ws d.leaves ∧ d.realize M ρ = v :=
  Iff.rfl

/-- A string has a meaning at a sort exactly when it has a derivation of the sort. -/
theorem meanings_nonempty_iff [L.LocallyFinite] [L.IsBinary] {ws : List Lx} {a : T} :
    (meanings lex M ρ ws a).Nonempty ↔ Derivable (L := L) lex ws a :=
  ⟨fun ⟨_, d, hd, _⟩ ↦ ⟨d, (mem_parses_iff lex).2 hd⟩,
    fun ⟨d, hd⟩ ↦ ⟨_, d, (mem_parses_iff lex).1 hd, rfl⟩⟩

/-- A larger lexicon gives a string every meaning a smaller one gives it. -/
theorem meanings_mono {lex' : Lx → List (Sigma W)} (h : ∀ w, lex w ⊆ lex' w) (ws : List Lx)
    (a : T) : meanings lex M ρ ws a ⊆ meanings lex' M ρ ws a :=
  fun _ ⟨d, hd, hv⟩ ↦ ⟨d, LeavesOver.mono h hd, hv⟩

/-- A grammar with the rules of another, and the same meanings for them, gives a string every
meaning the other gives it. -/
theorem meanings_subset_of_isExpansionOn {M' : L'.Structure D} {φ : L →ᴸ L'}
    (h : φ.IsExpansionOn M M') (ws : List Lx) (a : T) :
    meanings lex M ρ ws a ⊆ meanings lex M' ρ ws a :=
  fun _ ⟨d, hd, hv⟩ ↦ ⟨φ.onTerm d, by rwa [LHom.leaves_onTerm], by
    rw [← hv]; exact LHom.realize_onTerm h ρ d⟩

end ManySorted.Language

/-! ### The bracketing of a derivation -/

namespace ManySorted.Language

variable {T : Type u} {L : Language.{u, v} T} {W : T → Type w}

/-- The bracketing of a term: its leaves, with the pairing of its rules of two arguments, as an
element of the free magma on the leaves. A term without leaves has none. -/
def Term.bracketing : {σ : Signature T} → L.Term W σ → Option (FreeMagma (Sigma W))
  | _, .var x => some (.of ⟨_, x⟩)
  | _, .func _ r => bracketing r
  | _, .prod a b =>
    match bracketing a, bracketing b with
    | some x, some y => some (x * y)
    | some x, none => some x
    | none, y => y
  | _, .nil => none

/-- The leaves of a term are its bracketing with the brackets forgotten: the image of the
bracketing in the free semigroup, read as a list. -/
theorem Term.leaves_eq_of_bracketing : ∀ {σ : Signature T} (t : L.Term W σ),
    t.leaves = (t.bracketing.map fun m ↦
      (FreeMagma.toFreeSemigroup m).head :: (FreeMagma.toFreeSemigroup m).tail).getD []
  | _, .var _ => rfl
  | _, .func _ r => leaves_eq_of_bracketing r
  | _, .prod a b => by
    have ha := leaves_eq_of_bracketing a
    have hb := leaves_eq_of_bracketing b
    show a.leaves ++ b.leaves = _
    rw [ha, hb]
    simp only [bracketing]
    cases a.bracketing <;> cases b.bracketing <;> simp [FreeSemigroup.head_mul,
      FreeSemigroup.tail_mul]
  | _, .nil => rfl

/-- The bracketing of two derivations combined by a rule is the product of their bracketings. -/
theorem Term.bracketing_binary {a b c : T} (f : L.Binary a b c) (d₁ : L.Deriv W a)
    (d₂ : L.Deriv W b) {x y : FreeMagma (Sigma W)} (h₁ : d₁.bracketing = some x)
    (h₂ : d₂.bracketing = some y) : (Deriv.binary f d₁ d₂).bracketing = some (x * y) := by
  show (match d₁.bracketing, d₂.bracketing with
    | some x, some y => some (x * y)
    | some x, none => some x
    | none, y => y) = _
  rw [h₁, h₂]

end ManySorted.Language
