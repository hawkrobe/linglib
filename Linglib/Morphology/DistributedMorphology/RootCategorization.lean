module

public import Linglib.Morphology.DistributedMorphology.Basic
public import Linglib.Morphology.DistributedMorphology.PhrasalLocality

/-!
# Root categorization

A Root is categorized by a functional head, and the configurations proposed for it differ in how
the Root and its internal argument are merged. The Root may be the complement of the categorizer
and take the argument as its own complement, or it may be merged with the categorizer as a
modifier, with the argument as the complement of the categorizer. Head movement brings the Root
into the complex head of the categorizer in the first configuration, and Direct Merge puts it
there in the second configuration.

We define the profile of a configuration as the complex head that contains the Root together
with the labels of the terminals that may condition the Root. Under either attachment the lowest
phrase that contains the Root is the phrase of the categorizer, so every node of that phrase may
condition the Root, and the two attachments give the Root the same profile. The profile of a
phrase does not change when the phrase is embedded, so the two profiles agree in every context,
and every observable that is a function of the profile takes the same value on the two
attachments. If the argument is instead the specifier of the categorizer, then the lowest phrase
that contains the Root is the intermediate projection of the categorizer, which excludes the
argument, whether the Root is the complement of the categorizer or its modifier. The nodes that
may condition the Root therefore depend on where the argument is merged and not on how the Root
is merged.

Pronominalization reads whether a phrase lies between the Root and another node: a proform of
some category strands a node from the Root iff the node may not condition the Root. Under either
attachment no proform strands a node of the configuration from the Root, and in every context a
proform strands a node from the Root under one attachment iff it does under the other attachment.
Selection distinguishes the attachments if a selection restriction relates an argument to the
head it is merged with: in every context the argument is merged with the Root under the
complement attachment and with the categorizer under the modifier attachment.

## Main definitions

* `DistributedMorphology.RootCategorization.Configuration`: a phrase with the positions of its
  Root and argument, and `Configuration.plug`, the configuration within a context.
* `DistributedMorphology.RootCategorization.Attachment`: the Root merged as a complement or as a
  modifier.
* `DistributedMorphology.RootCategorization.Configuration.profile`: the complex head containing
  the Root with the labels local to it.
* `DistributedMorphology.RootCategorization.selector`: the category of the head a node is merged
  with.

## Main results

* `mayCondition'_root`: under either attachment every node may condition the Root.
* `mayCondition'_specifier_iff`, `mayCondition'_modifierSpecifier_iff`: with the argument in the
  specifier, the nodes that may condition the Root are those of the categorizer's intermediate
  projection, under either attachment.
* `profile_plug_complement_eq_modifier`: the two attachments give the Root one profile, in every
  context.
* `not_strands_embed`, `strands_plug_complement_iff_modifier`: in every context no proform
  strands a node of the configuration from the Root, and a proform strands a node from the Root
  under one attachment iff it does under the other.
* `selector_plug_arg_eq_root_iff`: in every context the argument is merged with the Root exactly
  under the complement attachment.

## Implementation notes

* The configurations are taken after head movement, as morphology receives them, with a trace
  in the base position of the Root. The argument is a terminal of category D, the label of a DP
  carrying the features that condition the Root.
* The structures that Alexiadou and Lohndal give for the two attachments contain no internal
  argument. Here the argument is the complement of the Root under the complement attachment and
  the complement of the categorizer under the modifier attachment.
* The specifier configuration puts the Root in the categorizer's complement and the argument in
  its specifier, as Embick's resultative participles do. With the Root a modifier and the
  argument in the specifier, the complement of the categorizer is a secondary predicate, as in
  Alexiadou and Lohndal's structure for *hammer flat*; it is a terminal of category a.
* The linking hypotheses are that a proform stands for a phrase of its category
  (`DistributedMorphology.Replaceable`) and that a selection restriction relates a node to the head
  it is merged with (`selector`).

## References

* [alexiadou-lohndal-2017]
* [harley-2014]
* [embick-2004]
* [bobaljik-harley-2017]
* [van-craenenbroeck-2014]
-/

@[expose] public section

namespace DistributedMorphology.RootCategorization

open PhraseStructure PhraseStructure.Tree

variable {W : Type*}

/-- The material of a categorized Root is its categorizer and the words of the Root, the
categorizer and the argument. -/
structure Lexicon (W : Type*) where
  /-- The categorizer. -/
  x : Minimalist.Cat
  /-- The word of the Root. -/
  root : W
  /-- The word of the categorizer. -/
  head : W
  /-- The word of the argument. -/
  arg : W
  /-- The categorizer is n, v or a. -/
  isCategorizer : x.IsCategorizer := by decide

theorem Lexicon.x_ne_D (L : Lexicon W) : L.x ≠ .D := fun h ↦ by
  simpa [h, Minimalist.Cat.IsCategorizer] using L.isCategorizer

/-- The complex head of the categorizer with the Root adjoined to it. -/
def complexHead (L : Lexicon W) : Tree Cat W :=
  .adjoin (.head L.x) [.terminal .root L.root, .terminal (.head L.x) L.head]

/-! ### Configurations -/

/-- A phrase with the positions of a Root and of its internal argument. -/
structure Configuration (W : Type*) where
  /-- The phrase. -/
  tree : Tree Cat W
  /-- The position of the Root. -/
  root : GornAddress
  /-- The position of the internal argument. -/
  arg : GornAddress

namespace Configuration

/-- The Root is the categorizer's complement and takes the argument as its own. -/
def complement (L : Lexicon W) : Configuration W where
  tree := .node (.head L.x)
    [complexHead L, .node .root [.trace 0 .root, .terminal (.head .D) L.arg]]
  root := ⟨[0, 0]⟩
  arg := ⟨[1, 1]⟩

/-- The Root modifies the categorizer, whose complement the argument is. -/
def modifier (L : Lexicon W) : Configuration W where
  tree := .node (.head L.x) [complexHead L, .terminal (.head .D) L.arg]
  root := ⟨[0, 0]⟩
  arg := ⟨[1]⟩

/-- The Root is the categorizer's complement and the argument its specifier. -/
def specifier (L : Lexicon W) : Configuration W where
  tree := .node (.head L.x)
    [.terminal (.head .D) L.arg, .node (.head L.x) [complexHead L, .trace 0 .root]]
  root := ⟨[1, 0, 0]⟩
  arg := ⟨[0]⟩

/-- The Root modifies the categorizer, whose complement is a secondary predicate of word `p` and
whose specifier is the argument. -/
def modifierSpecifier (L : Lexicon W) (p : W) : Configuration W where
  tree := .node (.head L.x)
    [.terminal (.head .D) L.arg, .node (.head L.x) [complexHead L, .terminal (.head .a) p]]
  root := ⟨[1, 0, 0]⟩
  arg := ⟨[0]⟩

/-- A configuration within a context, which carries its positions along. -/
def plug (k : Configuration W) (c : RoseTree.Context (Tree.Label Cat W)) : Configuration W where
  tree := c.plug k.tree
  root := c.embed k.root
  arg := c.embed k.arg

@[simp] theorem plug_nil (k : Configuration W) : k.plug [] = k := rfl

theorem plug_plug (k : Configuration W) (c d : RoseTree.Context (Tree.Label Cat W)) :
    (k.plug d).plug c = k.plug (c ++ d) := by
  simp [plug, mul_assoc]

/-- The configuration among the daughters of a phrase of category `x`, between those `before`
it and those `after` it. -/
def node (k : Configuration W) (x : Cat) (before after : List (Tree Cat W)) : Configuration W :=
  k.plug [⟨.phrase x .projection, before, after⟩]

/-- The configuration among the daughters of an adjunction structure of category `x`, between
those `before` it and those `after` it. -/
def adjoin (k : Configuration W) (x : Cat) (before after : List (Tree Cat W)) :
    Configuration W :=
  k.plug [⟨.phrase x .adjunction, before, after⟩]

/-- The positions of a configuration are those of a Root and of a DP. -/
@[mk_iff]
structure IsMarked (k : Configuration W) : Prop where
  /-- The Root's position holds a Root. -/
  root : k.tree[k.root]?.map Tree.cat = some .root
  /-- The argument's position holds a DP. -/
  arg : k.tree[k.arg]?.map Tree.cat = some (.head .D)

@[simp] theorem isMarked_plug {k : Configuration W} {c : RoseTree.Context (Tree.Label Cat W)} :
    (k.plug c).IsMarked ↔ k.IsMarked := by
  simp only [isMarked_iff, plug, c.getElem?_plug_embed]

alias ⟨_, IsMarked.plug⟩ := isMarked_plug

theorem isMarked_complement (L : Lexicon W) : (complement L).IsMarked := ⟨rfl, rfl⟩

theorem isMarked_modifier (L : Lexicon W) : (modifier L).IsMarked := ⟨rfl, rfl⟩

theorem isMarked_specifier (L : Lexicon W) : (specifier L).IsMarked := ⟨rfl, rfl⟩

theorem isMarked_modifierSpecifier (L : Lexicon W) (p : W) : (modifierSpecifier L p).IsMarked :=
  ⟨rfl, rfl⟩

/-- The profile of a configuration is the complex head containing its Root together with the
labels that may condition the Root. -/
def profile (k : Configuration W) : Option (Tree Cat W) × Set (Cat × W) :=
  (x0At k.tree k.root, localSet k.tree k.root)

/-- Embedding a configuration with a phrasal root leaves its profile unchanged. -/
theorem profile_plug (k : Configuration W) (c : RoseTree.Context (Tree.Label Cat W))
    (hk : ¬ Tree.IsHead k.tree) : (k.plug c).profile = k.profile :=
  Prod.ext (x0At_plug c hk k.root) (localSet_plug c hk k.root)

end Configuration

open Configuration (complement modifier specifier modifierSpecifier)

/-- How the Root is merged with its categorizer. -/
inductive Attachment
  /-- The Root is the categorizer's complement and takes the argument as its own. -/
  | complement
  /-- The Root modifies the categorizer, whose complement the argument is. -/
  | modifier
  deriving DecidableEq, Repr

/-- The configuration of a categorized Root after head movement. -/
def Attachment.configuration (L : Lexicon W) : Attachment → Configuration W
  | .complement => Configuration.complement L
  | .modifier => Configuration.modifier L

theorem localLabels_configuration (a : Attachment) (L : Lexicon W) :
    localLabels (a.configuration L).tree (a.configuration L).root =
      [(.root, L.root), (.head L.x, L.head), (.head .D, L.arg)] := by
  cases a <;> rfl

theorem x0At_configuration (a : Attachment) (L : Lexicon W) :
    x0At (a.configuration L).tree (a.configuration L).root = some (complexHead L) := by
  cases a <;> rfl

theorem profile_configuration (a : Attachment) (L : Lexicon W) :
    (a.configuration L).profile =
      (some (complexHead L),
        {l | l ∈ [(.root, L.root), (.head L.x, L.head), (.head .D, L.arg)]}) := by
  rw [Configuration.profile, x0At_configuration]
  congr 1
  ext l
  rw [mem_localSet_iff, localLabels_configuration]
  rfl

theorem profile_complement_eq_modifier (L : Lexicon W) :
    (complement L).profile = (modifier L).profile :=
  (profile_configuration .complement L).trans (profile_configuration .modifier L).symm

/-- In every context the two attachments give the Root one profile. -/
theorem profile_plug_complement_eq_modifier (c : RoseTree.Context (Tree.Label Cat W))
    (L : Lexicon W) :
    ((complement L).plug c).profile = ((modifier L).plug c).profile := by
  rw [(complement L).profile_plug c (not_isHead_node _ _),
    (modifier L).profile_plug c (not_isHead_node _ _), profile_complement_eq_modifier]

theorem profile_specifier_ne (a : Attachment) (L : Lexicon W) :
    (specifier L).profile ≠ (a.configuration L).profile := by
  intro h
  have hmem : (Cat.head .D, L.arg) ∈ (a.configuration L).profile.2 := by
    rw [profile_configuration]; simp
  rw [← h] at hmem
  have hl : localLabels (specifier L).tree (specifier L).root =
      [(.root, L.root), (.head L.x, L.head)] := rfl
  simp [Configuration.profile, mem_localSet_iff, hl] at hmem
  exact L.x_ne_D hmem.1.symm

/-! ### Diagnostics

A diagnostic reads a judgment off an observable through a linking hypothesis. Pronominalization
reads whether a phrase lies between the Root and another node, and selection reads the head that
the argument is merged with. -/

/-- Under either attachment the lowest phrase containing the Root is the whole configuration, so
every node may condition the Root. -/
theorem mayCondition'_root (a : Attachment) (L : Lexicon W) (β : GornAddress) :
    MayCondition' (a.configuration L).tree (a.configuration L).root β := by
  cases a <;>
    exact (mayCondition'_iff_le bot_le (of_decide_eq_true rfl) (of_decide_eq_true rfl)).mpr bot_le

/-- With the argument in the specifier, the nodes that may condition the Root are those of the
categorizer's intermediate projection. -/
theorem mayCondition'_specifier_iff (L : Lexicon W) (β : GornAddress) :
    MayCondition' (specifier L).tree (specifier L).root β ↔ ⟨[1]⟩ ≤ β :=
  mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- With the argument in the specifier and the Root a modifier, the nodes that may condition the
Root are again those of the categorizer's intermediate projection. -/
theorem mayCondition'_modifierSpecifier_iff (L : Lexicon W) (p : W) (β : GornAddress) :
    MayCondition' (modifierSpecifier L p).tree (modifierSpecifier L p).root β ↔ ⟨[1]⟩ ≤ β :=
  mayCondition'_iff_le (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- In every context, under either attachment, no proform strands a node of the configuration
from the Root. -/
theorem not_strands_embed (c : RoseTree.Context (Tree.Label Cat W)) (a : Attachment)
    (L : Lexicon W) (X : Cat) (β : GornAddress) :
    ¬ Strands X ((a.configuration L).plug c).tree ((a.configuration L).plug c).root
      (c.embed β) := fun h ↦
  mayCondition'_iff_forall_not_strands.mp (mayCondition'_root a L β) X ((strands_plug c _ _).mp h)

/-- In every context a proform strands a node from the Root under one attachment iff it does under
the other. -/
theorem strands_plug_complement_iff_modifier (c : RoseTree.Context (Tree.Label Cat W))
    (L : Lexicon W) (X : Cat) (β : GornAddress) :
    Strands X ((complement L).plug c).tree ((complement L).plug c).root β ↔
      Strands X ((modifier L).plug c).tree ((modifier L).plug c).root β := by
  refine strands_plug_congr c (t₁ := (complement L).tree) (t₂ := (modifier L).tree)
    (not_isHead_node _ _) (not_isHead_node _ _) rfl (α := ⟨[0, 0]⟩) (fun ⟨p⟩ hp hp0 ↦ ?_) X β
  have : p ∈ [[], [0], [0, 0]] := (List.mem_inits _ _).mpr hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  obtain rfl | rfl | rfl := this
  exacts [absurd rfl hp0, rfl, rfl]

theorem strands_specifier (L : Lexicon W) :
    Strands (.head L.x) (specifier L).tree (specifier L).root (specifier L).arg :=
  ⟨⟨[1]⟩, (by decide : (⟨[1]⟩ : GornAddress) ∈ crossed ⟨[1, 0, 0]⟩ ⟨[0]⟩), _, rfl,
    not_isHead_node _ _, rfl⟩

/-- The category of the head a node is merged with, that of its mother; the root of a tree is
merged with none. -/
def selector (t : Tree Cat W) (β : GornAddress) : Option Cat :=
  if β = ⊥ then none else t[β.parent]?.map Tree.cat

/-- Within a context a node of a phrase other than its root is merged with the head it was. -/
theorem selector_plug (c : RoseTree.Context (Tree.Label Cat W)) (t : Tree Cat W) {β : GornAddress}
    (hβ : β ≠ ⊥) : selector (c.plug t) (c.embed β) = selector t β := by
  have h : c.embed β ≠ ⊥ := fun e ↦ hβ (GornAddress.ext (List.append_eq_nil_iff.mp
    (congrArg GornAddress.toList e)).2)
  rw [selector, selector, ite_eq_right h, ite_eq_right hβ, RoseTree.Context.embed,
    GornAddress.mulLeft_apply, GornAddress.parent_mul _ hβ]
  exact congrArg _ (c.getElem?_plug_embed t β.parent)

/-- In every context the argument is merged with the Root exactly under the complement
attachment. -/
theorem selector_plug_arg_eq_root_iff (c : RoseTree.Context (Tree.Label Cat W)) (a : Attachment)
    (L : Lexicon W) :
    selector ((a.configuration L).plug c).tree ((a.configuration L).plug c).arg = some .root ↔
      a = .complement := by
  have h : (a.configuration L).arg ≠ ⊥ := by cases a <;> rintro ⟨⟩
  rw [Configuration.plug, selector_plug c _ h]
  cases a
  · exact iff_of_true rfl rfl
  · exact iff_of_false (fun h ↦ by cases h) (by simp)

end DistributedMorphology.RootCategorization
