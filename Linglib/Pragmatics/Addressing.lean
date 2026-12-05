module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Questions.Partition.Answer

/-!
# Pragmatic usability of trivalent propositions

Križ evaluates a trivalent proposition `p : W → Trivalent` relative to an issue, a partition
`q : Setoid W` of the worlds. The proposition is true enough at a world `w` when some world in the
cell of `w` makes it true, that is, when `w ∈ q.saturation (posExt p)`; this saturation, the union
of the cells that meet the positive extension, is what an utterance of `p` communicates. The
proposition addresses the issue when no cell contains both a world where it is true and a world
where it is false, and it is usable at `w` when it is true enough there and addresses the issue.

A usable proposition is not false, so it is used where it is not true only in its extension gap,
and a proposition without a gap is used only where it is true. Addressing an issue generalizes
being determined by it: `p` addresses `q` exactly when `q` determines some set of worlds lying
between the positive extension of `p` and the complement of its negative extension.

## Main definitions

* `Homogeneity.AddressesIssue`: no cell of the issue meets both extensions of the proposition.
* `Homogeneity.Usable`: the proposition is true enough at the world and addresses the issue.

## Main results

* `Homogeneity.addressesIssue_iff_disjoint_saturation`: a proposition addresses an issue when what
  it communicates is disjoint from what its negation communicates.
* `Homogeneity.addressesIssue_iff_exists_determines`: a proposition addresses an issue when the
  issue determines a set between its two extensions.
* `Homogeneity.addressesIssue_iff_determines`: a bivalent proposition addresses exactly the issues
  that determine it.
* `Homogeneity.Usable.ne_false`: a usable proposition is not false.
* `Homogeneity.not_addressesIssue_of_mem_saturation`: where a proposition is true enough without
  being true, a proposition stating the exception does not address the issue.

## References

* [kriz-2016]
-/

@[expose] public section

namespace Homogeneity

open Trivalent

variable {W : Type*} {q q' : Setoid W} {p e : W → Trivalent} {w : W}

/-! ### Addressing an issue -/

/-- `p` addresses the issue `q` when no cell of `q` contains both a world where `p` is true and a
world where it is false. Worlds in the extension gap do not count. -/
def AddressesIssue (q : Setoid W) (p : W → Trivalent) : Prop :=
  Disjoint (q.saturation (posExt p)) (negExt p)

theorem addressesIssue_iff :
    AddressesIssue q p ↔ ∀ w v, q w v → p w = .true → p v ≠ .false := by
  simp only [AddressesIssue, Set.disjoint_left, Setoid.mem_saturation, mem_posExt, mem_negExt]
  exact ⟨fun h w v hwv hw ↦ h ⟨w, hw, hwv⟩, fun h v ⟨w, hw, hwv⟩ ↦ h w v hwv hw⟩

instance [Fintype W] [DecidableRel q] : Decidable (AddressesIssue q p) :=
  decidable_of_iff _ addressesIssue_iff.symm

/-- A proposition addresses an issue when what it communicates is disjoint from what its negation
communicates. -/
theorem addressesIssue_iff_disjoint_saturation :
    AddressesIssue q p ↔ Disjoint (q.saturation (posExt p)) (q.saturation (negExt p)) :=
  Setoid.disjoint_saturation_right.symm

/-- A proposition addresses an issue when the issue determines some set of worlds that contains
its positive extension and is disjoint from its negative extension. -/
theorem addressesIssue_iff_exists_determines :
    AddressesIssue q p ↔ ∃ X, posExt p ⊆ X ∧ Disjoint X (negExt p) ∧ q.Determines X :=
  ⟨fun h ↦ ⟨_, q.subset_saturation _, h, q.determines_saturation _⟩,
    fun ⟨_, hpos, hneg, hX⟩ ↦ hneg.mono_left (hX.saturation_subset hpos)⟩

/-- A bivalent proposition addresses exactly the issues that determine it. -/
theorem addressesIssue_iff_determines (hp : IsBivalent p) :
    AddressesIssue q p ↔ q.Determines (posExt p) := by
  have hc : (negExt p)ᶜ = posExt p := Set.ext fun w ↦ by
    rcases hp w with h | h <;> simp [h]
  refine ⟨fun h ↦ ?_, fun h ↦ addressesIssue_iff_exists_determines.2
    ⟨_, subset_rfl, disjoint_posExt_negExt p, h⟩⟩
  have hsub : q.saturation (posExt p) ⊆ posExt p := hc ▸ h.subset_compl_right
  rw [← (q.subset_saturation _).antisymm' hsub]
  exact q.determines_saturation _

/-- A proposition that addresses an issue addresses every finer one. -/
theorem AddressesIssue.mono (h : AddressesIssue q p) (hq : q' ≤ q) : AddressesIssue q' p :=
  Disjoint.mono_left (Setoid.saturation_mono_left hq _) h

theorem addressesIssue_bot : AddressesIssue ⊥ p := by
  simpa [AddressesIssue] using disjoint_posExt_negExt p

/-! ### Usability -/

/-- `p` may be used at `w` under the issue `q` when it is true enough there and addresses the
issue. -/
@[mk_iff]
structure Usable (q : Setoid W) (p : W → Trivalent) (w : W) : Prop where
  /-- Some world in the cell of `w` makes `p` true. -/
  mem_saturation : w ∈ q.saturation (posExt p)
  /-- No cell of `q` contains both a world where `p` is true and a world where it is false. -/
  addressesIssue : AddressesIssue q p

instance [Fintype W] [DecidableRel q] : Decidable (Usable q p w) :=
  decidable_of_iff' _ (usable_iff ..)

/-- A usable proposition is not false. -/
theorem Usable.ne_false (h : Usable q p w) : p w ≠ .false :=
  Set.disjoint_left.1 h.addressesIssue h.mem_saturation

/-- A proposition used where it is not true is in its extension gap there. -/
theorem Usable.eq_undefined_of_ne_true (h : Usable q p w) (hne : p w ≠ .true) :
    p w = .undefined :=
  ((trichotomy (p w)).resolve_left h.ne_false).resolve_right hne

theorem usable_iff_of_isBivalent (hp : IsBivalent p) :
    Usable q p w ↔ p w = .true ∧ AddressesIssue q p :=
  ⟨fun h ↦ ⟨(hp w).resolve_right h.ne_false, h.addressesIssue⟩,
    fun ⟨hw, h⟩ ↦ ⟨q.subset_saturation _ hw, h⟩⟩

/-- Once the gap of `p` is removed, the result is usable only where `p` is true. -/
theorem Usable.eq_true_of_ofProp (h : Usable q (fun v ↦ ofProp (p v = .true)) w) :
    p w = .true :=
  ofProp_eq_true_iff.1 ((usable_iff_of_isBivalent (isBivalent_ofProp_eq_true p)).1 h).1

/-- Where `p` is true enough at `w`, a proposition `e` that is true at `w` and false wherever `p`
is true does not address the issue. -/
theorem not_addressesIssue_of_mem_saturation (hw : w ∈ q.saturation (posExt p))
    (he : e w = .true) (hpe : posExt p ⊆ negExt e) : ¬ AddressesIssue q e :=
  fun h ↦ let ⟨v, hv, hvw⟩ := hw
    addressesIssue_iff.1 h w v (q.symm' hvw) he (hpe hv)

end Homogeneity
