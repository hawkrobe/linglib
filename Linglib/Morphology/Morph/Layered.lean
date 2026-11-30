/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Morph.Basic

/-!
# Layered word structure

A word built by affixation has a layered structure: a root, to which affixes are attached one at
a time, each before or after the form built so far, as in `[[[[derive] ation] al] ly]`. We define
the type `LayeredWord M` of such structures over material in `M`, and the list `t.toList` of
the material of `t` in surface order.

A layered word is its root with the list of its affixes and their sides in order of attachment. Its
surface order keeps less: the affixes before the root in order, and those after it in order.
Attachment before commutes with attachment after in the surface order and not in the structure, so
two orders of attachment have one surface order exactly when they agree on each side, and the
surface order determines the structure when every affix is on the same side.

## Main definitions

* `Morphology.LayeredWord`: the layered structure of a word.
* `Morphology.LayeredWord.toList`: the material of a tree in surface order.
* `Morphology.LayeredWord.attach`, `Morphology.LayeredWord.attachAll`: attachment of an affix on a
  side, and of a list of affixes to a root.
* `Morphology.LayeredWord.attachEquiv`: a tree is a root with its affixes in order of attachment.
* `Morphology.LayeredWord.attachMorphs`: attachment of morphs on the sides their kinds give.

## Main results

* `Morphology.LayeredWord.toList_attach_attach_comm`: attachment before and attachment after
  commute in the surface order.
* `Morphology.LayeredWord.toList_attachMorphs_eq_iff`: two lists of morphs attached to a root have
  one surface order exactly when they have the same morphs on each side, in the same order.
* `Morphology.LayeredWord.toList_attachMorphs_injOn`: the surface order determines the order of
  attachment of morphs that are all on one side.

## Implementation notes

The structure has prefixation and suffixation only, the fragment on which it is a root with a
list of affixes. An infix sits within its base, and a tonal or vocalic exponent is not ordered
with respect to it, so their surface order is not a concatenation. A compound joins two
structures and has no single root, and conversion changes a category label, which the structure
does not carry.

## References

* [baker-1985]
* [booij-2012]
-/

@[expose] public section

namespace Morphology

/-- The layered structure of a word over material in `M`. -/
inductive LayeredWord (M : Type*) where
  /-- A root. -/
  | root : M → LayeredWord M
  /-- Attach an affix before the base. -/
  | prefixed : M → LayeredWord M → LayeredWord M
  /-- Attach an affix after the base. -/
  | suffixed : LayeredWord M → M → LayeredWord M
  deriving Repr

namespace LayeredWord

variable {M : Type*}

/-! ### Surface order -/

/-- The material of the tree in surface order. -/
def toList : LayeredWord M → List M
  | .root m => [m]
  | .prefixed afx base => afx :: base.toList
  | .suffixed base afx => base.toList ++ [afx]

@[simp] theorem toList_root (m : M) : (root m).toList = [m] := rfl

@[simp] theorem toList_prefixed (afx : M) (t : LayeredWord M) :
    (prefixed afx t).toList = afx :: t.toList := rfl

@[simp] theorem toList_suffixed (t : LayeredWord M) (afx : M) :
    (suffixed t afx).toList = t.toList ++ [afx] := rfl

/-! ### Attachment by side -/

/-- Attach an affix on a side of its host. -/
def attach (side : Morph.Side) (afx : M) (t : LayeredWord M) : LayeredWord M :=
  match side with
  | .before => .prefixed afx t
  | .after => .suffixed t afx

@[simp] theorem attach_before (afx : M) (t : LayeredWord M) :
    t.attach .before afx = .prefixed afx t := rfl

@[simp] theorem attach_after (afx : M) (t : LayeredWord M) :
    t.attach .after afx = .suffixed t afx := rfl

theorem attach_inj {s s' : Morph.Side} {afx afx' : M} {t t' : LayeredWord M} :
    t.attach s afx = t'.attach s' afx' ↔ s = s' ∧ afx = afx' ∧ t = t' := by
  cases s <;> cases s' <;> simp [and_comm]

theorem attach_ne_root (side : Morph.Side) (afx : M) (t : LayeredWord M) (m : M) :
    t.attach side afx ≠ root m := by
  cases side <;> simp

/-- Attachment before and attachment after commute in the surface order. -/
theorem toList_attach_attach_comm (a b : M) (t : LayeredWord M) :
    ((t.attach .before a).attach .after b).toList =
      ((t.attach .after b).attach .before a).toList := rfl

/-! ### Attachment of a list of affixes -/

/-- Attach affixes to a root in order, innermost first. -/
def attachAll (root : M) (affixes : List (Morph.Side × M)) : LayeredWord M :=
  affixes.foldl (fun t (side, afx) ↦ t.attach side afx) (.root root)

@[simp] theorem attachAll_nil (root : M) : attachAll root [] = .root root := rfl

theorem attachAll_concat (root : M) (affixes : List (Morph.Side × M)) (side : Morph.Side)
    (afx : M) :
    attachAll root (affixes ++ [(side, afx)]) = (attachAll root affixes).attach side afx :=
  List.foldl_concat ..

/-- The root of a tree with its affixes and their sides in order of attachment. -/
def layers : LayeredWord M → M × List (Morph.Side × M)
  | .root m => (m, [])
  | .prefixed afx t => (t.layers.1, t.layers.2 ++ [(.before, afx)])
  | .suffixed t afx => (t.layers.1, t.layers.2 ++ [(.after, afx)])

theorem attachAll_layers : ∀ t : LayeredWord M, attachAll t.layers.1 t.layers.2 = t
  | .root _ => rfl
  | .prefixed _ t | .suffixed t _ => by rw [layers, attachAll_concat, attachAll_layers t]; rfl

theorem layers_attachAll (root : M) (affixes : List (Morph.Side × M)) :
    (attachAll root affixes).layers = (root, affixes) := by
  induction affixes using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    obtain ⟨side, afx⟩ := p
    rw [attachAll_concat]
    cases side <;> simp [layers, ih]

/-- A tree is a root with its affixes and their sides in order of attachment. -/
@[simps] def attachEquiv : M × List (Morph.Side × M) ≃ LayeredWord M where
  toFun p := attachAll p.1 p.2
  invFun := layers
  left_inv _ := layers_attachAll ..
  right_inv := attachAll_layers

theorem attachAll_injective (root : M) : Function.Injective (attachAll root) := fun _ _ h ↦
  (Prod.ext_iff.1 (attachEquiv.injective (a₁ := (root, _)) (a₂ := (root, _)) h)).2

private theorem toList_foldl_attach (t : LayeredWord M) : ∀ affixes : List (Morph.Side × M),
    (affixes.foldl (fun t (side, afx) ↦ t.attach side afx) t).toList =
      ((affixes.filter (·.1 = .before)).map (·.2)).reverse ++ t.toList ++
        (affixes.filter (·.1 = .after)).map (·.2)
  | [] => by simp
  | ⟨s, a⟩ :: rest => by
    rw [List.foldl_cons, toList_foldl_attach (t.attach s a) rest]
    cases s <;> simp

/-- The affixes of each side surface outward from the root in the order they were attached. -/
theorem toList_attachAll (root : M) (affixes : List (Morph.Side × M)) :
    (attachAll root affixes).toList =
      ((affixes.filter (·.1 = .before)).map (·.2)).reverse ++
        root :: (affixes.filter (·.1 = .after)).map (·.2) := by
  rw [attachAll, toList_foldl_attach]; simp

/-! ### Attachment of morphs -/

/-- Attach morphs to a root in order, each on the side its kind gives; a morph bound on no
side, an infix or a free form, is not attached. -/
def attachMorphs (root : Morph) (ms : List Morph) : LayeredWord Morph :=
  attachAll root (ms.filterMap fun m ↦ (m.kind.side?).map (·, m))

theorem attachMorphs_injOn (root : Morph) :
    Set.InjOn (attachMorphs root) {ms | ∀ m ∈ ms, m.kind.side?.isSome} := by
  intro l₁ h₁ l₂ h₂ h
  have key : ∀ l : List Morph, (∀ m ∈ l, m.kind.side?.isSome) →
      (l.filterMap fun m ↦ (m.kind.side?).map (·, m)) =
        l.map fun m ↦ ((m.kind.side?).getD .before, m) := by
    intro l hl
    rw [← List.filterMap_eq_map]
    exact List.filterMap_congr fun m hm ↦ by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hl m hm)
      simp [hs]
  have := attachAll_injective root
    (by simpa only [attachMorphs, key l₁ h₁, key l₂ h₂] using h)
  exact List.map_injective_iff.mpr (fun m m' hmm ↦ (Prod.ext_iff.mp hmm).2) this

/-- The morphs bound before the root surface outermost first, and those bound after it innermost
first. -/
theorem toList_attachMorphs (root : Morph) (ms : List Morph) :
    (attachMorphs root ms).toList =
      (ms.filter (·.kind.side? = some .before)).reverse ++
        root :: ms.filter (·.kind.side? = some .after) := by
  rw [attachMorphs, toList_attachAll]
  congr 2 <;> induction ms with
  | nil => rfl
  | cons m ms ih => cases h : m.kind.side? with
    | none => simpa [h] using ih
    | some s => cases s <;> simpa [h] using ih

theorem toList_attachMorphs_of_forall_after (root : Morph) {ms : List Morph}
    (h : ∀ m ∈ ms, m.kind.side? = some .after) : (attachMorphs root ms).toList = root :: ms := by
  rw [toList_attachMorphs, List.filter_eq_nil_iff.2 fun m hm ↦ by simp [h m hm],
    List.filter_eq_self.2 fun m hm ↦ by simp [h m hm]]
  rfl

/-- Two lists of morphs attached to a root have one surface order exactly when they have the
same morphs bound before the root, in the same order, and the same morphs bound after it. -/
theorem toList_attachMorphs_eq_iff (root : Morph) {ms₁ ms₂ : List Morph} :
    (attachMorphs root ms₁).toList = (attachMorphs root ms₂).toList ↔
      ms₁.filter (·.kind.side? = some .before) = ms₂.filter (·.kind.side? = some .before) ∧
        ms₁.filter (·.kind.side? = some .after) = ms₂.filter (·.kind.side? = some .after) := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, ha⟩ ↦ by rw [toList_attachMorphs, toList_attachMorphs, hb, ha]⟩
  rw [toList_attachMorphs, toList_attachMorphs] at h
  have key : ∀ {P P' S S' : List Morph}, (∀ m ∈ P', m.kind.side? = some .before) →
      (∀ m ∈ S, m.kind.side? = some .after) → ∀ x a, P' = P ++ x :: a →
      root :: S = x :: a ++ root :: S' → False := by
    rintro P P' S S' hP' hS x a rfl h
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
    exact absurd ((hP' root (by simp)).symm.trans (hS root (by simp))) (by simp)
  have hP (ms : List Morph) : ∀ m ∈ (ms.filter (·.kind.side? = some .before)).reverse,
      m.kind.side? = some .before := by simp
  have hS (ms : List Morph) : ∀ m ∈ ms.filter (·.kind.side? = some .after),
      m.kind.side? = some .after := by simp
  obtain ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ := List.append_eq_append_iff.1 h
  · cases a with
    | nil => simpa using And.intro h₁.symm h₂
    | cons x a => exact (key (hP ms₂) (hS ms₁) x a h₁ h₂).elim
  · cases a with
    | nil => simpa using And.intro h₁ h₂.symm
    | cons x a => exact (key (hP ms₁) (hS ms₂) x a h₁ h₂).elim

/-- The surface order of a word determines the order of attachment of morphs that are all bound
on one side of the root. -/
theorem toList_attachMorphs_injOn (root : Morph) (s : Morph.Side) :
    Set.InjOn (fun ms ↦ (attachMorphs root ms).toList)
      {ms | ∀ m ∈ ms, m.kind.side? = some s} := by
  intro ms₁ h₁ ms₂ h₂ h
  have key : ∀ ms : List Morph, (∀ m ∈ ms, m.kind.side? = some s) →
      ms.filter (·.kind.side? = some s) = ms := fun ms hms ↦
    List.filter_eq_self.2 fun m hm ↦ by simpa using hms m hm
  obtain ⟨hb, ha⟩ := (toList_attachMorphs_eq_iff root).1 h
  cases s
  · rwa [key ms₁ h₁, key ms₂ h₂] at hb
  · rwa [key ms₁ h₁, key ms₂ h₂] at ha

end LayeredWord

end Morphology
