/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Composition.Constituency
public import Linglib.Semantics.Composition.Parse

/-!
# A tree restricts the derivations over its words

The rules of composition say how two sisters combine, and not which constituents are sisters. A
constituency tree says that. Each derivation an interpreter admits over a tree lies over the
words and traces of the tree, in order, so the meanings of a tree are among the meanings of that
sequence, and a tree only removes some.

In a tree without traces the sequence is the words the tree spells, and the meanings of the tree
are among the meanings of its string. A trace is a leaf of the derivation and no word of the
string, so the derivations of a tree with a trace do not lie over what it spells: such a tree
relates a string to a meaning through a level that the string does not determine.

## Main definitions

* `PhraseStructure.Tree.slots`: the words and traces of a tree, left to right.

## Main results

* `PhraseStructure.Tree.leavesOver_of_mem_derivs`: a derivation of a tree lies over its words
  and traces.
* `PhraseStructure.Tree.mem_meanings_of_mem_values`: a meaning of a tree without traces is a
  meaning of the string it spells.

## References

* [heim-kratzer-1998]
* [pagin-westerstahl-2010a]
-/

@[expose] public section

namespace PhraseStructure.Tree

open ManySorted ManySorted.Language Interpreter

variable {C L : Type}

/-- What a leaf label asks the lexicon for: a word, or the trace of an index. -/
def Label.slot? : Label C L → Option (L ⊕ ℕ)
  | .terminal _ w => some (.inl w)
  | .trace n _ => some (.inr n)
  | _ => none

/-- The words and traces of a tree, left to right. -/
def slots (t : Tree C L) : List (L ⊕ ℕ) := t.leafList.filterMap Label.slot?

@[simp] theorem slots_terminal (c : C) (w : L) : (terminal c w).slots = [.inl w] := rfl

@[simp] theorem slots_trace (n : ℕ) (c : C) : (trace n c : Tree C L).slots = [.inr n] := rfl

@[simp] theorem slots_phrase (c : C) (k : PhraseKind) (cs : List (Tree C L)) :
    (phrase c k cs).slots = cs.flatMap slots :=
  (RoseTree.filterMap_leafList_node_of_eq_none rfl cs).trans (List.flatMap_def ..).symm

@[simp] theorem slots_bind (n : ℕ) (c : C) (t : Tree C L) : (bind n c t).slots = t.slots := by
  simp [slots, bind, RoseTree.leafList_node_of_ne_nil]

/-- A tree has no trace. -/
def TraceFree (t : Tree C L) : Prop := ∀ l ∈ t.leafList, ∀ n c, l ≠ Label.trace n c

private theorem filterMap_slot?_eq (ls : List (Label C L))
    (h : ∀ l ∈ ls, ∀ n c, l ≠ Label.trace n c) :
    ls.filterMap Label.slot? = ((ls.filterMap Label.terminal?).map Prod.snd).map .inl := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    replace ih := ih fun l' hl' ↦ h l' (List.mem_cons_of_mem _ hl')
    cases l with
    | terminal c w => exact congrArg (List.cons (Sum.inl w)) ih
    | phrase c k => exact ih
    | trace n c => exact absurd rfl (h _ List.mem_cons_self n c)
    | bind n c => exact ih

/-- The words and traces of a tree without traces are the words it spells. -/
theorem slots_eq_map_yield {t : Tree C L} (h : t.TraceFree) : t.slots = t.yield.map .inl :=
  filterMap_slot?_eq _ h

variable {T : Type} {G : Language T} {W D : T → Type} (I : Interpreter G ℕ)
  (lex : L ⊕ ℕ → List (Sigma W))

/-- A derivation an interpreter admits over a tree lies over the words and traces of the tree,
in order. -/
theorem leavesOver_of_mem_derivs (t : Tree C L) :
    ∀ d ∈ t.derivs I lex, LeavesOver lex t.slots d.2.leaves := by
  induction t using RoseTree.rec' with
  | node a cs ih =>
    intro d hd
    match a, cs, ih, hd with
    | .terminal c w, [], _, hd =>
      rw [derivs_terminal] at hd
      obtain ⟨⟨_, x⟩, hx, rfl⟩ := List.mem_map.1 hd
      exact .cons hx .nil
    | .trace n c, [], _, hd =>
      rw [derivs_trace] at hd
      obtain ⟨⟨_, x⟩, hx, rfl⟩ := List.mem_map.1 hd
      exact .cons hx .nil
    | .bind n c, [t], ih, hd =>
      rw [derivs_bind] at hd
      obtain ⟨⟨_, d'⟩, hd', hr⟩ := List.mem_flatMap.1 hd
      obtain ⟨⟨_, r⟩, -, rfl⟩ := List.mem_map.1 hr
      rw [slots_bind]
      exact ih t List.mem_cons_self ⟨_, d'⟩ hd'
    | .phrase c k, [t], ih, hd =>
      rw [derivs_phrase_unary] at hd
      rw [slots_phrase]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact ih t List.mem_cons_self _ hd
    | .phrase c k, [t₁, t₂], ih, hd =>
      rw [derivs_phrase_binary] at hd
      obtain ⟨⟨_, d₁⟩, hd₁, h⟩ := List.mem_flatMap.1 hd
      obtain ⟨⟨_, d₂⟩, hd₂, h⟩ := List.mem_flatMap.1 h
      obtain ⟨⟨_, m⟩, -, rfl⟩ := List.mem_map.1 h
      rw [slots_phrase]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.rel_append (ih t₁ List.mem_cons_self ⟨_, d₁⟩ hd₁)
        (ih t₂ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨_, d₂⟩ hd₂)
    | .terminal _ _, _ :: _, _, hd => simp [derivs, nodeValues] at hd
    | .trace _ _, _ :: _, _, hd => simp [derivs, nodeValues] at hd
    | .bind _ _, [], _, hd => simp [derivs, nodeValues] at hd
    | .bind _ _, _ :: _ :: _, _, hd => simp [derivs, nodeValues] at hd
    | .phrase _ _, [], _, hd => simp [derivs, nodeValues] at hd
    | .phrase _ _, _ :: _ :: _ :: _, _, hd => simp [derivs, nodeValues] at hd

variable {I lex} (M : G.Structure D) (ρ : ∀ {a : T}, W a → D a)

/-- A meaning of a tree is a meaning of the sequence of its words and traces. -/
theorem mem_meanings_slots_of_mem_values {t : Tree C L} {v : Sigma D}
    (h : v ∈ t.values I M ρ lex) : v.2 ∈ meanings lex M ρ t.slots v.1 := by
  obtain ⟨⟨a, d⟩, hd, rfl⟩ := List.mem_map.1 h
  exact ⟨d, leavesOver_of_mem_derivs I lex t _ hd, rfl⟩

/-- A meaning of a tree without traces is a meaning of the string it spells: the tree only
removes meanings that the rules give the string. -/
theorem mem_meanings_of_mem_values {t : Tree C L} (ht : t.TraceFree) {v : Sigma D}
    (h : v ∈ t.values I M ρ lex) :
    v.2 ∈ meanings (fun w ↦ lex (.inl w)) M ρ t.yield v.1 := by
  obtain ⟨d, hd, hv⟩ := mem_meanings_slots_of_mem_values M ρ h
  refine ⟨d, ?_, hv⟩
  rw [slots_eq_map_yield ht] at hd
  exact (List.forall₂_map_left_iff (R := fun w x ↦ x ∈ lex w)).1 hd

end PhraseStructure.Tree
