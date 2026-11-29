/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.CCG.OrderPreserving

/-!
# The tree model, and derivations by application without spurious ambiguity

In the *tree model* an atomic category denotes trees of words, and a word denotes the function
that takes the trees of its arguments to the tree with the word at its root. A derivation by
application then denotes the tree of its *head*, the word whose arguments the other
constituents supply, over the trees of the arguments supplied.

Over first-order categories a derivation by application with no word twice is determined by its
words in order, its head, and the trees supplied to the head. So two such derivations of an
atomic category that are equivalent, having the same words in the same order and the same
meaning whatever the words mean, are the same derivation: application alone has no spurious
ambiguity. With harmonic composition added, a derivation of an atomic category is equivalent to
exactly one derivation by application, which is thus a normal form for it.

## Main definitions

* `CCG.WordTree`, `CCG.treeVal`: trees of words, and the meaning of a word in the tree model.
* `CCG.Derivation.appRec`: recursion on a derivation by application, on a word, a forward
  application or a backward one.
* `CCG.Derivation.head`, `CCG.Derivation.supplied`: the head of a derivation by application, and
  the trees of the arguments supplied to it.

## Main results

* `CCG.Derivation.realize_tree`: a derivation by application denotes the tree of its head over
  the arguments supplied and those still awaited.
* `CCG.Derivation.equivalent_iff_eq`: over first-order categories, equivalent derivations by
  application of an atomic category with no word twice are equal.
* `CCG.existsUnique_application_equivalent`: with harmonic composition, a derivation of an
  atomic category is equivalent to exactly one derivation by application.
* `CCG.Derivation.equivalent_iff_rebracket`: over first-order categories, two derivations with
  harmonic composition are equivalent exactly when one restructures to the other.

## Implementation notes

* Uniqueness is stated with respect to readings: two normal derivations with the same meaning in
  every model are the same. It is proved as for the Lambek calculus, by comparing the head of
  each derivation and then the arguments supplied to it, with the tree model standing in for
  the comparison of proof terms.
* The words of a derivation are required to be distinct. Equivalence gives the same meaning to
  two occurrences of a word, so it cannot tell apart two derivations that differ only in which
  occurrence plays which part.
* An argument that is a function is given no tree, so the model separates derivations only over
  first-order categories.

## TODO

* The model at higher types, where an argument that is a function must be given a tree, and with
  it that two derivations in normal form with composition of any kind are equivalent only if
  equal.

## References

* [eisner-1996]
* [steedman-2000]
* [hepple-morrill-1989]
* [hepple-1990]
-/

@[expose] public section

open ManySorted ManySorted.Language Interpreter

namespace CCG

variable {α : Type} {W : Cat α → Type}

/-- A tree of words: a word with the trees of its arguments. -/
inductive WordTree (W : Cat α → Type) : Type
  | node (c : Cat α) (w : W c) (args : List (WordTree W)) : WordTree W

mutual
/-- The words of a tree. -/
def WordTree.words : WordTree W → List (Σ c, W c)
  | .node c w args => ⟨c, w⟩ :: WordTree.wordsList args
/-- The words of a list of trees. -/
def WordTree.wordsList : List (WordTree W) → List (Σ c, W c)
  | [] => []
  | t :: ts => WordTree.words t ++ WordTree.wordsList ts
end

theorem WordTree.wordsList_append (l l' : List (WordTree W)) :
    WordTree.wordsList (l ++ l') = WordTree.wordsList l ++ WordTree.wordsList l' := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp [WordTree.wordsList, ih]

/-- The result of a category: what it gives when it takes its outermost argument. -/
def Cat.res : Cat α → Cat α
  | .atom a => .atom a
  | .slash _ x _ _ => x

/-- The typing of the atoms in the tree model: each atom is a base sort. -/
abbrev treeTy : α → Ty α := fun a ↦ .base a

/-- The value of a category in the tree model that awaits its arguments and then gives the tree
`k` makes of them, outermost first. -/
def build : (c : Cat α) → (List (WordTree W) → WordTree W) →
    (c.toTy treeTy).Dom (fun _ : α ↦ WordTree W)
  | .atom _, k => k []
  | .slash _ x _ (.atom _), k => fun t ↦ build x fun ts ↦ k (t :: ts)
  | .slash _ x _ (.slash _ _ _ _), k => fun _ ↦ build x k

/-- The meaning of a word in the tree model: the node of the word over its arguments. -/
def treeVal (c : Cat α) (w : W c) : (c.toTy treeTy).Dom (fun _ : α ↦ WordTree W) :=
  build c fun ts ↦ .node c w ts

/-- The value of an argument as a tree, when its category is an atom. -/
def asTrees : (y : Cat α) → (y.toTy treeTy).Dom (fun _ : α ↦ WordTree W) → List (WordTree W)
  | .atom _, v => [v]
  | .slash _ _ _ _, _ => []

theorem build_apply (side : Edge) (x : Cat α) (m : Modality) (y : Cat α)
    (k : List (WordTree W) → WordTree W) (v : (y.toTy treeTy).Dom (fun _ : α ↦ WordTree W)) :
    build (.slash side x m y) k v = build x fun ts ↦ k (asTrees y v ++ ts) := by
  cases y <;> rfl

namespace Derivation

/-- Forward application, in the rule system of application. -/
abbrev fa {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application (.slash .right x m y))
    (d₂ : Derivation W RuleSystem.application y) : Derivation W RuleSystem.application x :=
  .node (Rule.forward [] rfl : Rule RuleSystem.application (.slash .right x m y) y x) d₁ d₂

/-- Backward application, in the rule system of application. -/
abbrev ba {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application y)
    (d₂ : Derivation W RuleSystem.application (.slash .left x m y)) :
    Derivation W RuleSystem.application x :=
  .node (Rule.backward [] rfl : Rule RuleSystem.application y (.slash .left x m y) x) d₁ d₂

/-- Recursion on a derivation by application: a word, a forward application, or a backward
one. -/
@[elab_as_elim]
noncomputable def appRec {motive : ∀ c : Cat α, Derivation W RuleSystem.application c → Sort*}
    (lex : ∀ c w, motive c (.lex c w))
    (fa : ∀ {x : Cat α} {m : Modality} {y : Cat α}
      (d₁ : Derivation W RuleSystem.application (.slash .right x m y))
      (d₂ : Derivation W RuleSystem.application y),
      motive _ d₁ → motive _ d₂ → motive x (Derivation.fa d₁ d₂))
    (ba : ∀ {x : Cat α} {m : Modality} {y : Cat α}
      (d₁ : Derivation W RuleSystem.application y)
      (d₂ : Derivation W RuleSystem.application (.slash .left x m y)),
      motive _ d₁ → motive _ d₂ → motive x (Derivation.ba d₁ d₂))
    {c : Cat α} (d : Derivation W RuleSystem.application c) : motive c d := by
  induction d with
  | lex c w => exact lex c w
  | node ru d₁ d₂ ih₁ ih₂ =>
    cases ru with
    | forward β h =>
      obtain rfl : β = [] := h
      exact fa d₁ d₂ ih₁ ih₂
    | backward β h =>
      obtain rfl : β = [] := h
      exact ba d₁ d₂ ih₁ ih₂

/-- The word at the head of a derivation by application: the one whose arguments the others
supply. -/
noncomputable def head {c : Cat α} (d : Derivation W RuleSystem.application c) : Σ c, W c :=
  appRec (motive := fun _ _ ↦ Σ c, W c) (fun c w ↦ ⟨c, w⟩) (fun _ _ h _ ↦ h) (fun _ _ _ h ↦ h) d

/-- The trees of the arguments supplied to the head of a derivation by application, in the
order in which it takes them. -/
noncomputable def supplied {c : Cat α} (d : Derivation W RuleSystem.application c) :
    List (WordTree W) :=
  appRec (motive := fun _ _ ↦ List (WordTree W)) (fun _ _ ↦ [])
    (fun {_ _ y} _ d₂ s _ ↦ s ++ asTrees y (d₂.realize treeTy treeVal))
    (fun {_ _ y} d₁ _ _ s ↦ s ++ asTrees y (d₁.realize treeTy treeVal)) d

@[simp] theorem head_lex (c : Cat α) (w : W c) :
    (Derivation.lex c w : Derivation W RuleSystem.application c).head = ⟨c, w⟩ := rfl

@[simp] theorem head_fa {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application (.slash .right x m y))
    (d₂ : Derivation W RuleSystem.application y) : (fa d₁ d₂).head = d₁.head := rfl

@[simp] theorem head_ba {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application y)
    (d₂ : Derivation W RuleSystem.application (.slash .left x m y)) :
    (ba d₁ d₂).head = d₂.head := rfl

@[simp] theorem supplied_fa {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application (.slash .right x m y))
    (d₂ : Derivation W RuleSystem.application y) :
    (fa d₁ d₂).supplied = d₁.supplied ++ asTrees y (d₂.realize treeTy treeVal) := rfl

@[simp] theorem supplied_ba {x : Cat α} {m : Modality} {y : Cat α}
    (d₁ : Derivation W RuleSystem.application y)
    (d₂ : Derivation W RuleSystem.application (.slash .left x m y)) :
    (ba d₁ d₂).supplied = d₂.supplied ++ asTrees y (d₁.realize treeTy treeVal) := rfl

/-- In the tree model a derivation by application denotes the node of its head over the
arguments supplied and those it still awaits. -/
theorem realize_tree {c : Cat α} (d : Derivation W RuleSystem.application c) :
    d.realize treeTy treeVal =
      build c fun ts ↦ .node d.head.1 d.head.2 (d.supplied ++ ts) := by
  induction d using appRec with
  | lex c w => rfl
  | fa d₁ d₂ ih₁ _ =>
    show (d₁.realize treeTy treeVal) (d₂.realize treeTy treeVal) = _
    rw [ih₁, build_apply]
    simp only [head_fa, supplied_fa, List.append_assoc]
  | ba d₁ d₂ _ ih₂ =>
    show (d₂.realize treeTy treeVal) (d₁.realize treeTy treeVal) = _
    rw [ih₂, build_apply]
    simp only [head_ba, supplied_ba, List.append_assoc]

/-- The number of applications along the spine of a derivation by application. -/
noncomputable def spine {c : Cat α} (d : Derivation W RuleSystem.application c) : ℕ :=
  appRec (motive := fun _ _ ↦ ℕ) (fun _ _ ↦ 0) (fun _ _ n _ ↦ n + 1) (fun _ _ _ n ↦ n + 1) d

/-- The category of a derivation by application is the category of its head after as many
arguments as its spine has applications. -/
theorem cat_eq_iterate_res {c : Cat α} (d : Derivation W RuleSystem.application c) :
    c = Cat.res^[d.spine] d.head.1 := by
  induction d using appRec with
  | lex c w => rfl
  | fa d₁ d₂ ih₁ _ =>
    show _ = Cat.res^[d₁.spine + 1] d₁.head.1
    rw [Function.iterate_succ_apply', ← ih₁]; rfl
  | ba d₁ d₂ _ ih₂ =>
    show _ = Cat.res^[d₂.spine + 1] d₂.head.1
    rw [Function.iterate_succ_apply', ← ih₂]; rfl

theorem exists_cases {c : Cat α} (d : Derivation W RuleSystem.application c) :
    (∃ w, d = .lex c w) ∨
      (∃ (m : Modality) (y : Cat α)
        (d₁ : Derivation W RuleSystem.application (.slash .right c m y))
        (d₂ : Derivation W RuleSystem.application y), d = fa d₁ d₂) ∨
      ∃ (m : Modality) (y : Cat α) (d₁ : Derivation W RuleSystem.application y)
        (d₂ : Derivation W RuleSystem.application (.slash .left c m y)), d = ba d₁ d₂ := by
  induction d using appRec with
  | lex c w => exact .inl ⟨w, rfl⟩
  | fa d₁ d₂ _ _ => exact .inr (.inl ⟨_, _, d₁, d₂, rfl⟩)
  | ba d₁ d₂ _ _ => exact .inr (.inr ⟨_, _, d₁, d₂, rfl⟩)

variable (hW : ∀ c, W c → c.FirstOrder)
include hW

theorem firstOrder {c : Cat α} (d : Derivation W RuleSystem.application c) : c.FirstOrder := by
  induction d using appRec with
  | lex c w => exact hW c w
  | @fa x m y d₁ d₂ ih₁ _ => cases y with
    | atom _ => exact ih₁
    | slash _ _ _ _ => exact ih₁.elim
  | @ba x m y d₁ d₂ _ ih₂ => cases y with
    | atom _ => exact ih₂
    | slash _ _ _ _ => exact ih₂.elim

theorem length_supplied {c : Cat α} (d : Derivation W RuleSystem.application c) :
    d.supplied.length = d.spine := by
  induction d using appRec with
  | lex c w => rfl
  | @fa x m y d₁ d₂ ih₁ _ =>
    have h := firstOrder hW d₁
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom _ =>
      show (d₁.supplied ++ [_]).length = d₁.spine + 1
      rw [List.length_append, ih₁]
      rfl
  | @ba x m y d₁ d₂ _ ih₂ =>
    have h := firstOrder hW d₂
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom _ =>
      show (d₂.supplied ++ [_]).length = d₂.spine + 1
      rw [List.length_append, ih₂]
      rfl

/-- The words of the head and of the supplied arguments are the leaves, in some order. -/
theorem perm_leaves {c : Cat α} (d : Derivation W RuleSystem.application c) :
    (d.head :: WordTree.wordsList d.supplied).Perm d.leaves := by
  induction d using appRec with
  | lex c w => exact .refl _
  | @fa x m y d₁ d₂ ih₁ ih₂ =>
    have h := firstOrder hW d₁
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom y =>
      have hv : WordTree.words (d₂.realize treeTy treeVal) =
          d₂.head :: WordTree.wordsList d₂.supplied := by
        rw [realize_tree d₂]; simp [build, WordTree.words]
      rw [head_fa, supplied_fa]
      simp only [asTrees, WordTree.wordsList_append, WordTree.wordsList, List.append_nil, hv]
      show (d₁.head :: (WordTree.wordsList d₁.supplied ++ _)).Perm (d₁.leaves ++ d₂.leaves)
      exact (List.Perm.append ih₁ ih₂)
  | @ba x m y d₁ d₂ ih₁ ih₂ =>
    have h := firstOrder hW d₂
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom y =>
      have hv : WordTree.words (d₁.realize treeTy treeVal) =
          d₁.head :: WordTree.wordsList d₁.supplied := by
        rw [realize_tree d₁]; simp [build, WordTree.words]
      rw [head_ba, supplied_ba]
      simp only [asTrees, WordTree.wordsList_append, WordTree.wordsList, List.append_nil, hv]
      show (d₂.head :: (WordTree.wordsList d₂.supplied ++ _)).Perm (d₁.leaves ++ d₂.leaves)
      exact (List.Perm.append ih₂ ih₁).trans List.perm_append_comm

omit hW in
theorem realize_atom {a : α} (d : Derivation W RuleSystem.application (.atom a)) :
    d.realize treeTy treeVal = .node d.head.1 d.head.2 d.supplied := by
  rw [realize_tree d]
  show WordTree.node _ _ (d.supplied ++ []) = _
  rw [List.append_nil]

omit hW in
theorem head_supplied_of_realize_eq {a : α}
    {d d' : Derivation W RuleSystem.application (.atom a)}
    (h : d.realize treeTy treeVal = d'.realize treeTy treeVal) :
    d.head = d'.head ∧ d.supplied = d'.supplied := by
  rw [realize_atom, realize_atom] at h
  injection h with h₁ h₂ h₃
  exact ⟨Sigma.ext h₁ h₂, h₃⟩

theorem length_leaves_of_realize_eq {a : α}
    {d d' : Derivation W RuleSystem.application (.atom a)}
    (h : d.realize treeTy treeVal = d'.realize treeTy treeVal) :
    d.leaves.length = d'.leaves.length := by
  obtain ⟨h₁, h₂⟩ := head_supplied_of_realize_eq h
  rw [← (perm_leaves hW d).length_eq, ← (perm_leaves hW d').length_eq, h₁, h₂]

/-- A derivation by application over first-order categories, with no word twice, is determined
by its words in order, its head and the trees of the arguments supplied to the head. -/
theorem eq_of_head_supplied {c : Cat α} (d : Derivation W RuleSystem.application c) :
    ∀ d' : Derivation W RuleSystem.application c, d.leaves = d'.leaves → d.leaves.Nodup →
      d.head = d'.head → d.supplied = d'.supplied → d = d' := by
  induction d using appRec with
  | lex c w =>
    intro d' _ _ hh hs
    rcases exists_cases d' with ⟨w', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩
    · cases hh; rfl
    · have h := firstOrder hW d₁'
      cases y' with
      | slash _ _ _ _ => exact h.elim
      | atom _ => exact absurd (congrArg List.length hs) (by simp [supplied, appRec, asTrees])
    · have h := firstOrder hW d₂'
      cases y' with
      | slash _ _ _ _ => exact h.elim
      | atom _ => exact absurd (congrArg List.length hs) (by simp [supplied, appRec, asTrees])
  | @fa x m y d₁ d₂ ih₁ ih₂ =>
    intro d' hl hn hh hs
    have h := firstOrder hW d₁
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom a =>
      rcases exists_cases d' with ⟨w', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩
      · exact absurd (congrArg List.length hs) (by simp [supplied, appRec, asTrees])
      · have h' := firstOrder hW d₁'
        cases y' with
        | slash _ _ _ _ => exact h'.elim
        | atom a' =>
          obtain ⟨hs₁, hv⟩ := List.append_inj' (show d₁.supplied ++ [_] = d₁'.supplied ++ [_]
            from hs) rfl
          have hh₁ : d₁.head = d₁'.head := hh
          have hc := cat_eq_iterate_res d₁
          rw [← length_supplied hW, hs₁, hh₁, length_supplied hW, ← cat_eq_iterate_res d₁'] at hc
          injection hc with _ _ hm hy
          injection hy with ha
          subst hm ha
          have hv' : d₂.realize treeTy treeVal = d₂'.realize treeTy treeVal :=
            List.head_eq_of_cons_eq hv
          obtain ⟨hl₁, hl₂⟩ := List.append_inj' (show d₁.leaves ++ d₂.leaves =
            d₁'.leaves ++ d₂'.leaves from hl) (length_leaves_of_realize_eq hW hv')
          have hn' : (d₁.leaves ++ d₂.leaves).Nodup := hn
          obtain ⟨hh₂, hs₂⟩ := head_supplied_of_realize_eq hv'
          rw [ih₁ d₁' hl₁ (List.nodup_append.1 hn').1 hh₁ hs₁,
            ih₂ d₂' hl₂ (List.nodup_append.1 hn').2.1 hh₂ hs₂]
      · have h' := firstOrder hW d₂'
        cases y' with
        | slash _ _ _ _ => exact h'.elim
        | atom a' =>
          obtain ⟨hs₁, -⟩ := List.append_inj' (show d₁.supplied ++ [_] = d₂'.supplied ++ [_]
            from hs) rfl
          have hh₁ : d₁.head = d₂'.head := hh
          have hc := cat_eq_iterate_res d₁
          rw [← length_supplied hW, hs₁, hh₁, length_supplied hW, ← cat_eq_iterate_res d₂'] at hc
          cases hc
  | @ba x m y d₁ d₂ ih₁ ih₂ =>
    intro d' hl hn hh hs
    have h := firstOrder hW d₂
    cases y with
    | slash _ _ _ _ => exact h.elim
    | atom a =>
      rcases exists_cases d' with ⟨w', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩ | ⟨m', y', d₁', d₂', rfl⟩
      · exact absurd (congrArg List.length hs) (by simp [supplied, appRec, asTrees])
      · have h' := firstOrder hW d₁'
        cases y' with
        | slash _ _ _ _ => exact h'.elim
        | atom a' =>
          obtain ⟨hs₁, -⟩ := List.append_inj' (show d₂.supplied ++ [_] = d₁'.supplied ++ [_]
            from hs) rfl
          have hh₁ : d₂.head = d₁'.head := hh
          have hc := cat_eq_iterate_res d₂
          rw [← length_supplied hW, hs₁, hh₁, length_supplied hW, ← cat_eq_iterate_res d₁'] at hc
          cases hc
      · have h' := firstOrder hW d₂'
        cases y' with
        | slash _ _ _ _ => exact h'.elim
        | atom a' =>
          obtain ⟨hs₂, hv⟩ := List.append_inj' (show d₂.supplied ++ [_] = d₂'.supplied ++ [_]
            from hs) rfl
          have hh₂ : d₂.head = d₂'.head := hh
          have hc := cat_eq_iterate_res d₂
          rw [← length_supplied hW, hs₂, hh₂, length_supplied hW, ← cat_eq_iterate_res d₂'] at hc
          injection hc with _ _ hm hy
          injection hy with ha
          subst hm ha
          have hv' : d₁.realize treeTy treeVal = d₁'.realize treeTy treeVal :=
            List.head_eq_of_cons_eq hv
          obtain ⟨hl₁, hl₂⟩ := List.append_inj (show d₁.leaves ++ d₂.leaves =
            d₁'.leaves ++ d₂'.leaves from hl) (length_leaves_of_realize_eq hW hv')
          have hn' : (d₁.leaves ++ d₂.leaves).Nodup := hn
          obtain ⟨hh₁, hs₁⟩ := head_supplied_of_realize_eq hv'
          rw [ih₁ d₁' hl₁ (List.nodup_append.1 hn').1 hh₁ hs₁,
            ih₂ d₂' hl₂ (List.nodup_append.1 hn').2.1 hh₂ hs₂]

/-- Over first-order categories, two derivations of an atomic category by application with the
same words in the same order, none twice, and the same meaning in the tree model are the same
derivation. -/
theorem eq_of_realize_tree_eq {a : α} {d d' : Derivation W RuleSystem.application (.atom a)}
    (hl : d.leaves = d'.leaves) (hn : d.leaves.Nodup)
    (h : d.realize treeTy treeVal = d'.realize treeTy treeVal) : d = d' :=
  eq_of_head_supplied hW d d' hl hn (head_supplied_of_realize_eq h).1
    (head_supplied_of_realize_eq h).2

/-- Over first-order categories, two derivations of an atomic category by application with no
word twice are equivalent exactly when they are the same derivation: application alone has no
spurious ambiguity. -/
theorem equivalent_iff_eq {a : α} {d d' : Derivation W RuleSystem.application (.atom a)}
    (hn : d.leaves.Nodup) : d.Equivalent d' ↔ d = d' :=
  ⟨fun h ↦ eq_of_realize_tree_eq hW h.1 hn (h.2 treeTy _ treeVal), fun h ↦ h ▸ .refl d⟩

end Derivation

/-- Over first-order categories, a derivation of an atomic category with harmonic composition
and no word twice is equivalent to exactly one derivation by application. -/
theorem existsUnique_application_equivalent (hW : ∀ c, W c → c.FirstOrder) {a : α}
    (d : Derivation W RuleSystem.harmonic (.atom a)) (hn : d.leaves.Nodup) :
    ∃! e : Derivation W RuleSystem.application (.atom a),
      (e.mapRules RuleSystem.application_le_harmonic).Equivalent d := by
  obtain ⟨e, he⟩ := exists_application_equivalent hW d
  refine ⟨e, he, fun e' he' ↦ ?_⟩
  have hee : e'.Equivalent e :=
    ⟨by simpa using (he'.trans he.symm).1,
      fun τ D ρ ↦ by simpa using (he'.trans he.symm).2 τ D ρ⟩
  refine (Derivation.equivalent_iff_eq hW ?_).1 hee
  have := he'.1
  rw [Derivation.leaves_mapRules] at this
  rwa [this]

/-- Over first-order categories, two derivations of an atomic category with harmonic composition
and no word twice have the same words and the same meaning in every model exactly when one
restructures to the other: every identity of meaning is a rebracketing. -/
theorem Derivation.equivalent_iff_rebracket (hW : ∀ c, W c → c.FirstOrder) {a : α}
    {d d' : Derivation W RuleSystem.harmonic (.atom a)} (hn : d.leaves.Nodup) :
    d.Equivalent d' ↔ d.Rebracket d' := by
  refine ⟨fun h ↦ ?_, Derivation.Rebracket.equivalent⟩
  obtain ⟨e, he⟩ := exists_application_rebracket hW d
  obtain ⟨e', he'⟩ := exists_application_rebracket hW d'
  obtain rfl : e = e' := (existsUnique_application_equivalent hW d hn).unique he.equivalent
    (he'.equivalent.trans h.symm)
  exact he.symm.trans he'

end CCG
