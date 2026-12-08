module

public import Linglib.Logic.Bilattice.Guard
public import Linglib.Logic.Trivalent.Proposition
public import Mathlib.Data.Fintype.Order

/-!
# Belnap's four values

Belnap's four values are the diagonal product `Bool ⊙ Bool`: a value records whether a
proposition has been told true and whether it has been told false. Arieli and Avron develop their
logic as a bilattice, and `FOUR` is the literature's name for it. A value is designated when it is
at least true in the knowledge order, that is, when it has been told true; these are the designated
values of a bilattice with respect to its knowledge order in [arieli-avron-1996].

Kleene's three values are the pairs that have not been told both, which is Kalman's construction
over the two classical values. As values of `FOUR` they are the consistent ones, and Kleene's
negation, conjunction and disjunction and his knowledge order are those of `FOUR`. Composed with
conflation, which exchanges the gap `U` and the glut `I`, the same three values are the
anticonsistent part of `FOUR`. The two readings of the third value give the two standards of
designation: a value is designated at K3 when it is at least true with the third value read as the
gap, and at LP when it is at least true with the third value read as the glut. The two conditional
assertions are accordingly one operation of `FOUR`, Fitting's guard: de Finetti's conditional
guards its consequent by its antecedent read with the gap, and Cooper's by its antecedent read with
the glut.

A trivalent proposition has the same description world by world: its positive and negative
extensions are a pair of disjoint sets of worlds, a value of `Set W ⊙ Set W`, and transplication is
the guard of such pairs.

## Main definitions

* `Bilattice.FOUR`: `Bool ⊙ Bool`, with the values `U` (neither), `T`, `F` and `I` (both).
* `Trivalent.toFour`: Kleene's values inside `FOUR`, with `Trivalent.toFourBoundedLatticeHom` for
  the truth order and `Trivalent.toFourKnowEmbedding` for the knowledge order.
* `Trivalent.kalmanIso`: Kleene's values as Kalman's construction over `Bool`.
* `Trivalent.extensions`: the positive and negative extensions of a trivalent proposition, as a
  bounded lattice homomorphism into `Set W ⊙ Set W`.

## Main results

* `Bilattice.FOUR.isConsistent_iff`, `Bilattice.FOUR.isExact_iff`: the consistent values are those
  other than `I`, and the exact values are `F` and `T`.
* `Trivalent.range_toFour`: Kleene's values are the consistent part of `FOUR`.
* `Trivalent.range_conf_toFour`: under conflation they are the anticonsistent part.
* `Trivalent.top_kLE_toFour`, `Trivalent.top_kLE_conf_toFour`: designation at K3 and at LP is
  `FOUR`'s, with the third value read as the gap and as the glut.
* `Trivalent.toFour_transplication`: Blamey's transplication is Fitting's guard on Kleene's
  values.
* `Trivalent.toFour_condAssert_lp`: Cooper's conditional is the guard by the antecedent read with
  the glut.
* `Trivalent.range_extensions`: the pairs of extensions are the pairs of disjoint sets of worlds.
* `Trivalent.extensions_transplication`: world by world, transplication is the guard of the
  extensions.

## Implementation notes

`Trivalent.toFour` is defined by cases, so that statements about all three values are decided by
evaluation, and `Trivalent.ofKalman_kalmanIso` identifies it with the inclusion of Kalman's pairs
in the product. `Trivalent.kalmanIso` is noncomputable because mathlib's least element of `Bool`
comes from its complete Boolean algebra structure.

## References

* [belnap-1977]
* [arieli-avron-1996]
* [fitting-1994]
* [fitting-2021]
* [kalman-1958]
* [blamey-1986]
-/

@[expose] public section

namespace Bilattice

open Product

/-- Belnap's four-valued bilattice `FOUR = Bool ⊙ Bool` records whether a proposition has been told
true and whether it has been told false ([belnap-1977]). -/
abbrev FOUR := Bool ⊙ Bool

namespace FOUR

/-! ### The four values -/

/-- The value **U**, told neither true nor false, is the least value in the knowledge order. -/
def U : FOUR := mk false false
/-- The value **T** is told true and not told false. -/
def T : FOUR := mk true false
/-- The value **F** is told false and not told true. -/
def F : FOUR := mk false true
/-- The value **I**, told both true and false, is the greatest value in the knowledge order. -/
def I : FOUR := mk true true

/-- The consistent values of `FOUR` are those other than the glut `I`. -/
@[simp] theorem isConsistent_iff (x : FOUR) : IsConsistent x ↔ x ≠ I := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

/-- The exact values of `FOUR` are the classical values `F` and `T` ([fitting-1994]). -/
@[simp] theorem isExact_iff (x : FOUR) : IsExact x ↔ x = F ∨ x = T := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> decide

end FOUR

end Bilattice

namespace Trivalent

open Bilattice Product

/-! ### Kleene's values among the four -/

/-- The **embedding** of Kleene's three values into Belnap's four sends false, undefined and true
to F, U and T. -/
def toFour : Trivalent → FOUR
  | .false => FOUR.F
  | .undefined => FOUR.U
  | .true => FOUR.T

theorem toFour_injective : Function.Injective toFour := by decide

/-- The embedding into `FOUR` preserves and reflects the truth order. -/
@[simp] theorem toFour_le_toFour {a b : Trivalent} : toFour a ≤ toFour b ↔ a ≤ b := by
  cases a <;> cases b <;> decide

/-- Kleene's three values are Kalman's construction over the two classical values: the pairs of
told true and told false that are not both. -/
noncomputable def kalmanIso : Trivalent ≃o Kalman Bool where
  toFun
    | .false => .mk Bool.false Bool.true disjoint_bot_left
    | .undefined => .mk Bool.false Bool.false disjoint_bot_left
    | .true => .mk Bool.true Bool.false disjoint_bot_right
  invFun x := if x.pro then .true else if x.con then .false else .undefined
  left_inv a := by cases a <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> first | rfl | exact absurd (disjoint_self.1 h) (by decide)
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

@[simp] theorem ofKalman_kalmanIso (a : Trivalent) : ofKalman (kalmanIso a) = toFour a := by
  cases a <;> rfl

@[simp] theorem kalmanIso_compl (a : Trivalent) : kalmanIso aᶜ = (kalmanIso a)ᶜ := by
  cases a <;> rfl

/-- Kleene's values are exactly the consistent values of `FOUR` ([fitting-1994] §3). -/
theorem range_toFour : Set.range toFour = {x : FOUR | IsConsistent x} := by
  have h : toFour = ofKalman ∘ kalmanIso := funext fun a ↦ (ofKalman_kalmanIso a).symm
  rw [h, kalmanIso.surjective.range_comp, range_ofKalman]
  exact Set.ext fun x ↦ (isConsistent_iff_disjoint x).symm

/-- The exact values among Kleene's are the defined ones ([fitting-1994] §3). -/
theorem isExact_toFour (a : Trivalent) : IsExact (toFour a) ↔ a ≠ .undefined := by
  cases a <;> decide

/-- Kleene's knowledge order is `FOUR`'s on his values. -/
@[simp] theorem toFour_kLE_toFour {a b : Trivalent} : toFour a ≤ₖ toFour b ↔ a ≤ₖ b := by
  cases a <;> cases b <;> decide

/-- The embedding of Kleene's values into Belnap's as an embedding of the knowledge orders. -/
def toFourKnowEmbedding : Know Trivalent ↪o Know FOUR :=
  OrderEmbedding.ofMapLEIff (fun a ↦ toKnow (toFour (ofKnow a))) fun _ _ ↦ toFour_kLE_toFour

@[simp] theorem toFourKnowEmbedding_apply (a : Know Trivalent) :
    toFourKnowEmbedding a = toKnow (toFour (ofKnow a)) := rfl

/-- Kleene's negation is `FOUR`'s negation on his values. -/
@[simp] theorem toFour_compl (a : Trivalent) : toFour aᶜ = (toFour a)ᶜ := by
  cases a <;> rfl

/-- Strong Kleene conjunction is `FOUR`'s truth meet on Kleene's values ([fitting-1994] §3). -/
@[simp] theorem toFour_inf (a b : Trivalent) : toFour (a ⊓ b) = toFour a ⊓ toFour b := by
  cases a <;> cases b <;> decide

/-- Strong Kleene disjunction is `FOUR`'s truth join on Kleene's values ([fitting-1994] §3). -/
@[simp] theorem toFour_sup (a b : Trivalent) : toFour (a ⊔ b) = toFour a ⊔ toFour b := by
  cases a <;> cases b <;> decide

@[simp] theorem toFour_top : toFour ⊤ = ⊤ := rfl
@[simp] theorem toFour_bot : toFour ⊥ = ⊥ := rfl

/-- The embedding of Kleene's values into Belnap's as a homomorphism of the bounded truth
lattices. -/
def toFourBoundedLatticeHom : BoundedLatticeHom Trivalent FOUR where
  toFun := toFour
  map_sup' := toFour_sup
  map_inf' := toFour_inf
  map_top' := toFour_top
  map_bot' := toFour_bot

@[simp] theorem coe_toFourBoundedLatticeHom : ⇑toFourBoundedLatticeHom = toFour := rfl

/-- Blamey's transplication is Fitting's guard on Kleene's values: `π / φ` is `π : φ`
([blamey-1986], [fitting-1994]). -/
theorem toFour_transplication (a b : Trivalent) :
    toFour (transplication a b) = guard (toFour a) (toFour b) := by
  cases a <;> cases b <;> decide

/-! ### The glut reading -/

/-- Under conflation Kleene's values are the anticonsistent part of `FOUR`, where `undefined`
reads as the glut `I` ([fitting-2021] §8.5). -/
theorem range_conf_toFour :
    Set.range (fun a ↦ conf (toFour a)) = {x : FOUR | IsAnticonsistent x} := by
  ext x
  have h : x ∈ Set.range (fun a ↦ conf (toFour a)) ↔ conf x ∈ Set.range toFour :=
    ⟨fun ⟨a, h⟩ ↦ ⟨a, by rw [← h, conf_conf]⟩, fun ⟨a, h⟩ ↦ ⟨a, by simp [h]⟩⟩
  rw [h, range_toFour]
  exact (isConsistent_conf : IsConsistent (conf x) ↔ IsAnticonsistent x)

/-! ### Designation -/

/-- A value is designated at K3 exactly when, with the third value read as the gap, it is at least
true in `FOUR` ([fitting-2021] §8.3). -/
theorem top_kLE_toFour {a : Trivalent} :
    (⊤ : FOUR) ≤ₖ toFour a ↔ Designation.k3.threshold ≤ a := by
  cases a <;> decide

/-- A value is designated at LP exactly when, with the third value read as the glut, it is at least
true in `FOUR` ([fitting-2021] §8.3). -/
theorem top_kLE_conf_toFour {a : Trivalent} :
    (⊤ : FOUR) ≤ₖ conf (toFour a) ↔ Designation.lp.threshold ≤ a := by
  cases a <;> decide

/-! ### Conditional assertion -/

/-- De Finetti's conditional is the guard of its consequent by its antecedent. -/
theorem toFour_condAssert_k3 (a b : Trivalent) :
    toFour (condAssert .k3 a b) = guard (toFour a) (toFour b) := by
  rw [condAssert_k3, toFour_transplication]

/-- Cooper's conditional is the guard of its consequent by its antecedent read with the glut, so
it differs from de Finetti's only in the reading of an undefined antecedent. -/
theorem toFour_condAssert_lp (a b : Trivalent) :
    toFour (condAssert .lp a b) = guard (conf (toFour a)) (toFour b) := by
  by_cases h : Designation.lp.threshold ≤ a
  · rw [condAssert_of_le h, guard_of_top_kLE (top_kLE_conf_toFour.2 h)]
  · rw [condAssert_of_not_le h]
    cases a <;> first | exact absurd (by decide) h | (cases b <;> decide)

/-!
### Propositions

The positive and negative extensions of a trivalent proposition are a pair of sets of worlds, a
value of the product of the sets of worlds with itself. World by world this is the embedding of
Kleene's values in `FOUR`.
-/

section Extensions

variable {W : Type*} {p q : W → Trivalent}

/-- The **extensions** of a trivalent proposition are the pair of its positive extension, the worlds
where it is true, and its negative extension, the worlds where it is false. Taking extensions
preserves the truth order: the extensions of a strong Kleene conjunction are the meet of the two
pairs, and those of a disjunction their join. -/
def extensions : BoundedLatticeHom (W → Trivalent) (Set W ⊙ Set W) where
  toFun p := mk (posExt p) (negExt p)
  map_sup' p q := by ext w <;> simp [posExt, negExt]
  map_inf' p q := by ext w <;> simp [posExt, negExt]
  map_top' := by ext w <;> simp [posExt, negExt]
  map_bot' := by ext w <;> simp [posExt, negExt]

theorem extensions_apply (p : W → Trivalent) : extensions p = mk (posExt p) (negExt p) := rfl

@[simp] theorem pro_extensions (p : W → Trivalent) : (extensions p).pro = posExt p := rfl
@[simp] theorem con_extensions (p : W → Trivalent) : (extensions p).con = negExt p := rfl

/-- If a proposition is evaluated through a map from other worlds, its extensions are the preimages
of the original extensions under that map. -/
theorem extensions_comp {W' : Type*} (f : W' → W) (p : W → Trivalent) :
    extensions (p ∘ f) = mk (f ⁻¹' posExt p) (f ⁻¹' negExt p) := rfl

/-- One proposition is below another in the truth order exactly when its extensions are below the
other's: it is true at fewer worlds and false at more. -/
theorem extensions_le_extensions : extensions p ≤ extensions q ↔ p ≤ q := by
  have key : ∀ a b : Trivalent, a ≤ b ↔ (a = .true → b = .true) ∧ (b = .false → a = .false) := by
    decide
  simp only [extensions_apply, mk_le_mk, Set.subset_def, mem_posExt, mem_negExt, Pi.le_def, key]
  exact ⟨fun h w ↦ ⟨h.1 w, h.2 w⟩, fun h ↦ ⟨fun w ↦ (h w).1, fun w ↦ (h w).2⟩⟩

/-- A proposition is determined by its extensions. -/
theorem extensions_injective : Function.Injective (extensions (W := W)) := fun _ _ h ↦
  le_antisymm (extensions_le_extensions.1 h.le) (extensions_le_extensions.1 h.ge)

/-- The positive and negative extensions of a proposition never overlap, and every pair of sets of
worlds that do not overlap is the pair of extensions of some proposition. These are the pairs
Fitting calls consistent. -/
theorem range_extensions : Set.range (extensions (W := W)) = {x | Disjoint x.pro x.con} := by
  classical
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rw [Set.mem_ofPred_eq, Set.disjoint_left]
    intro w h₁ h₂
    simp only [pro_extensions, con_extensions, mem_posExt, mem_negExt] at h₁ h₂
    exact absurd (h₁.symm.trans h₂) (by decide)
  · intro hx
    refine ⟨fun w ↦ if w ∈ x.pro then .true else if w ∈ x.con then .false else .undefined, ?_⟩
    ext w <;> simp only [pro_extensions, con_extensions, mem_posExt, mem_negExt]
    · split_ifs <;> simp_all
    · split_ifs with h₁ h₂
      · exact iff_of_false (by decide) (Set.disjoint_left.1 hx h₁)
      · simp_all
      · simp_all

/-- Trivalent propositions correspond one to one to the pairs of sets of worlds that do not overlap,
and the correspondence respects the truth order. -/
noncomputable def orderIsoDisjoint :
    (W → Trivalent) ≃o {x : Set W ⊙ Set W | Disjoint x.pro x.con} :=
  (OrderEmbedding.ofMapLEIff extensions fun _ _ ↦ extensions_le_extensions).orderIso.trans
    (Set.orderIsoOfEq _ _ range_extensions)

/-- Negating a proposition swaps its extensions. -/
@[simp] theorem extensions_compl (p : W → Trivalent) : extensions pᶜ = (extensions p)ᶜ := by
  ext w <;> simp [posExt, negExt]

/-- The extensions of *φ* presupposing *π*, taken world by world, are the extensions of *φ* cut down
to the worlds where *π* is true. On pairs of sets this operation is Fitting's guard. -/
theorem extensions_transplication (π φ : W → Trivalent) :
    extensions (fun w ↦ transplication (π w) (φ w)) = guard (extensions π) (extensions φ) := by
  ext w <;> simp [posExt, negExt, transplication_eq_true_iff, transplication_eq_false_iff]

end Extensions

end Trivalent
