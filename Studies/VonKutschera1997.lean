module

public import Studies.Thomason1984
public import Linglib.Logic.Modal.Definability

/-!
# Von Kutschera (1997): T × W Completeness

Von Kutschera axiomatizes T × W logic in a language with an operator for truth in all worlds, which
he credits to Di Maio and Zanardo. The
Hilbert calculus `TW` adds to linear tense logic S5 modalities for historical necessity and for
truth in all worlds, their interaction with the tenses, and Gabbay's irreflexivity rule, whose
soundness rests on a formula's depending only on the atoms that occur in it. The calculus is sound
for models with an arbitrary valuation. His frames are Thomason's, but his models drop Thomason's
condition on assignments, so an atom's historical necessity is valid for Thomason and unprovable
in `TW`.

## Implementation notes

* The language has two necessities, historical necessity and truth in all worlds, so its formulas
  are `Formula Op Atom`. The second is necessity along the relation between all indices at one
  time.

## TODO

* Completeness, the paper's main theorem: every formula true at every point of every model is
  provable in `TW`. Von Kutschera's proof builds, from the maximal consistent sets of `TW`, a
  separated model refuting an unprovable sentence, using Gabbay's irreflexivity lemma. The
  language needs infinitely many atoms for the irreflexivity rule to have a fresh one.
* The equivalence of T × W and separated models (Theorem 1.1, p. 243), and the alternative
  axiomatization with an *actually* operator sketched at the end of the paper.

## References

* [von-kutschera-1997]
* [thomason-1984]
* [dimaio-zanardo-1994]
-/

@[expose] public section

namespace VonKutschera1997

open Temporal Temporal.Formula ModalLogic
open scoped SetRel

universe u v

variable {Atom : Type*}

/-- The necessities of the language: historical necessity `N` and truth in all worlds `□`. -/
inductive Op
  /-- Historical necessity `N`. -/
  | hist
  /-- Truth in all worlds `□`, von Kutschera's `N₄`. -/
  | all
  deriving DecidableEq

/-- Historical necessity `N`. -/
abbrev _root_.Temporal.Formula.N (a : Formula Op Atom) : Formula Op Atom := .nec .hist a

/-- Historical possibility `M`. -/
abbrev _root_.Temporal.Formula.M (a : Formula Op Atom) : Formula Op Atom := .poss .hist a

/-- Truth in all worlds `□`. -/
abbrev _root_.Temporal.Formula.box (a : Formula Op Atom) : Formula Op Atom := .nec .all a

/-- Truth in some world `◇`. -/
abbrev _root_.Temporal.Formula.dia (a : Formula Op Atom) : Formula Op Atom := .poss .all a

section Rel

variable {T World : Type*} [Preorder T] {P : Index World T → Prop} {w : World} {t : T}

/-- The relations of the two necessities on a T × W frame: historical alternativeness, and the
relation between all indices at one time. -/
def rel (F : TWFrame World T) : Op → SetRel (Index World T) (Index World T)
  | .hist => F.historical
  | .all => Index.modal fun _ ↦ .univ

@[simp] theorem rel_hist (F : TWFrame World T) : rel F .hist = F.historical := rfl

@[simp] theorem rel_all (F : TWFrame World T) : rel F .all = Index.modal fun _ ↦ .univ := rfl

omit [Preorder T] in
theorem box_all :
    □[Index.modal fun _ : T ↦ (.univ : SetRel World World)] P ⟨w, t⟩ ↔ ∀ w', P ⟨w', t⟩ :=
  Index.box_modal.trans ⟨fun h w' ↦ h w' trivial, fun h w' _ ↦ h w'⟩

omit [Preorder T] in
theorem diamond_all :
    ◇[Index.modal fun _ : T ↦ (.univ : SetRel World World)] P ⟨w, t⟩ ↔ ∃ w', P ⟨w', t⟩ :=
  Index.diamond_modal.trans ⟨fun ⟨w', _, h⟩ ↦ ⟨w', h⟩, fun ⟨w', h⟩ ↦ ⟨w', trivial, h⟩⟩

end Rel

/-- A formula is **valid** when it is true at every point of every T × W model. -/
def Valid (a : Formula Op Atom) : Prop :=
  ∀ {T : Type u} {World : Type v} [LinearOrder T]
    (F : TWFrame World T) (V : Atom → Index World T → Prop) (t : T) (w : World),
    a.Sat Index.future (rel F) V ⟨w, t⟩

open Formula in
/-- The Hilbert calculus `TW` of [von-kutschera-1997] has propositional axioms, the tense axioms
`A1`–`A3`, the modal axioms `A4`–`A5`, the interaction axioms `A6`–`A8`, modus ponens,
necessitation for `H`, `N` and `□`, and Gabbay's irreflexivity rule. -/
inductive Provable : Formula Op Atom → Prop where
  /-- Propositional `K` combinator. -/
  | impK (a b : Formula Op Atom) : Provable (a.imp (b.imp a))
  /-- Propositional `S` combinator. -/
  | impS (a b c : Formula Op Atom) :
      Provable ((a.imp (b.imp c)).imp ((a.imp b).imp (a.imp c)))
  /-- Classical contraposition. -/
  | contra (a b : Formula Op Atom) : Provable (((a.neg).imp (b.neg)).imp (b.imp a))
  /-- Conjunction introduction. -/
  | andI (a b : Formula Op Atom) : Provable (a.imp (b.imp (a.and b)))
  /-- Conjunction elimination (left). -/
  | andL (a b : Formula Op Atom) : Provable ((a.and b).imp a)
  /-- Conjunction elimination (right). -/
  | andR (a b : Formula Op Atom) : Provable ((a.and b).imp b)
  /-- A1a — `K` axiom for `G`. -/
  | a1a (a b : Formula Op Atom) : Provable (((a.imp b).G.and a.G).imp b.G)
  /-- A1b — `K` axiom for `H`. -/
  | a1b (a b : Formula Op Atom) : Provable (((a.imp b).H.and a.H).imp b.H)
  /-- A1c — the mixing principle `A ⊃ HFA` of [prior-1967]. -/
  | a1c (a : Formula Op Atom) : Provable (a.imp a.Fut.H)
  /-- A1d — the mixing principle `A ⊃ GPA` of [prior-1967]. -/
  | a1d (a : Formula Op Atom) : Provable (a.imp a.Pst.G)
  /-- A2 — `4` axiom for `G` (transitivity). -/
  | a2 (a : Formula Op Atom) : Provable (a.G.imp a.G.G)
  /-- A3a — future linearity (`.3`). -/
  | a3a (a : Formula Op Atom) : Provable (a.Fut.imp (a.Fut.or (a.or a.Pst)).G)
  /-- A3b — past linearity (`.3`). -/
  | a3b (a : Formula Op Atom) : Provable (a.Pst.imp (a.Fut.or (a.or a.Pst)).H)
  /-- A4a — `T` axiom for `N`. -/
  | a4a (a : Formula Op Atom) : Provable (a.N.imp a)
  /-- A4b — `K` axiom for `N`. -/
  | a4b (a b : Formula Op Atom) : Provable (((a.imp b).N.and a.N).imp b.N)
  /-- A4c — `5` axiom for `N`. -/
  | a4c (a : Formula Op Atom) : Provable (a.M.imp a.M.N)
  /-- A5a — `K` axiom for `□`. -/
  | a5a (a b : Formula Op Atom) : Provable (((a.imp b).box.and a.box).imp b.box)
  /-- A5b — `5` axiom for `□`. -/
  | a5b (a : Formula Op Atom) : Provable (a.dia.imp a.dia.box)
  /-- A6 — past/necessity interaction `PNA ⊃ NPA`. -/
  | a6 (a : Formula Op Atom) : Provable (a.N.Pst.imp a.Pst.N)
  /-- A7 — `□` dominates `N` (`□A ⊃ NA`). -/
  | a7 (a : Formula Op Atom) : Provable (a.box.imp a.N)
  /-- A8a — past/`□` interaction `P□A ⊃ □PA`. -/
  | a8a (a : Formula Op Atom) : Provable (a.box.Pst.imp a.Pst.box)
  /-- A8b — future/`□` interaction `F□A ⊃ □FA`. -/
  | a8b (a : Formula Op Atom) : Provable (a.box.Fut.imp a.Fut.box)
  /-- Modus ponens. -/
  | mp {a b : Formula Op Atom} : Provable (a.imp b) → Provable a → Provable b
  /-- Necessitation for `H`. -/
  | necH {a : Formula Op Atom} : Provable a → Provable a.H
  /-- Necessitation for `N`. -/
  | necN {a : Formula Op Atom} : Provable a → Provable a.N
  /-- Necessitation for `□`. -/
  | necBox {a : Formula Op Atom} : Provable a → Provable a.box
  /-- Gabbay's irreflexivity rule infers `A` from `□(¬q ∧ Gq) ⊃ A` when `q` is not in `A`. -/
  | ir {a : Formula Op Atom} (q : Atom) :
      Provable ((Formula.and (.neg (.atom q)) (.G (.atom q))).box.imp a) →
      q ∉ a.atoms → Provable a

/-! ### Soundness -/

/-- Every `TW`-provable formula is T × W-valid, the soundness of `TW` ([von-kutschera-1997]). -/
theorem soundness {a : Formula Op Atom} (h : Provable a) : Valid.{u, v} a := by
  intro T World _ F V t w
  induction h generalizing V t w with
  | impK _ _ => simp only [sat_imp]; exact fun p _ ↦ p
  | impS _ _ _ => simp only [sat_imp]; exact fun f g p ↦ f p (g p)
  | contra _ _ => simp only [sat_imp, sat_neg]; exact fun f q ↦ not_not.1 fun np ↦ f np q
  | andI _ _ => simp only [sat_imp, sat_and]; exact fun p q ↦ ⟨p, q⟩
  | andL _ _ => simp only [sat_imp, sat_and]; exact fun h ↦ h.1
  | andR _ _ => simp only [sat_imp, sat_and]; exact fun h ↦ h.2
  | a1a _ _ =>
      simp only [sat_imp, sat_and, sat_G, Index.box_future]
      exact fun h t' ht' ↦ h.1 t' ht' (h.2 t' ht')
  | a1b _ _ =>
      simp only [sat_imp, sat_and, sat_H, Index.inv_future, Index.box_past]
      exact fun h t' ht' ↦ h.1 t' ht' (h.2 t' ht')
  | a4b _ _ =>
      simp only [sat_imp, sat_and, sat_nec, rel_hist, TWFrame.box_historical]
      exact fun h w' hw' ↦ h.1 w' hw' (h.2 w' hw')
  | a5a _ _ =>
      simp only [sat_imp, sat_and, sat_nec, rel_all, box_all]; exact fun h w' ↦ h.1 w' (h.2 w')
  | a1c _ =>
      simp only [sat_imp, sat_H, sat_Fut, Index.inv_future, Index.box_past, Index.diamond_future]
      exact fun ha t' ht' ↦ ⟨t, ht', ha⟩
  | a1d _ =>
      simp only [sat_imp, sat_G, sat_Pst, Index.inv_future, Index.box_future, Index.diamond_past]
      exact fun ha t' ht' ↦ ⟨t, ht', ha⟩
  | a2 _ =>
      simp only [sat_imp, sat_G]; exact fun h ↦ box_four h
  | a3a _ =>
      simp only [sat_imp, sat_G, sat_or, sat_Fut, sat_Pst, Index.inv_future, Index.box_future,
        Index.diamond_future, Index.diamond_past]
      rintro ⟨t₀, _, ha⟩ t' _
      rcases lt_trichotomy t₀ t' with hlt | heq | hgt
      exacts [.inr (.inr ⟨t₀, hlt, ha⟩), .inr (.inl (heq ▸ ha)), .inl ⟨t₀, hgt, ha⟩]
  | a3b _ =>
      simp only [sat_imp, sat_H, sat_or, sat_Fut, sat_Pst, Index.inv_future, Index.box_past,
        Index.diamond_future, Index.diamond_past]
      rintro ⟨t₀, _, ha⟩ t' _
      rcases lt_trichotomy t₀ t' with hlt | heq | hgt
      exacts [.inr (.inr ⟨t₀, hlt, ha⟩), .inr (.inl (heq ▸ ha)), .inl ⟨t₀, hgt, ha⟩]
  | a4a _ => simp only [sat_imp, sat_nec, rel_hist]; exact fun h ↦ box_T h
  | a4c _ =>
      simp only [sat_imp, sat_nec, sat_poss, rel_hist, TWFrame.box_historical,
        TWFrame.diamond_historical]
      rintro ⟨w₀, hw₀, ha⟩ w' hw'
      exact ⟨w₀, (F.sim t).trans' ((F.sim t).symm' hw') hw₀, ha⟩
  | a5b _ =>
      simp only [sat_imp, sat_nec, sat_poss, rel_all, box_all, diamond_all]
      exact fun ⟨w₀, ha⟩ _ ↦ ⟨w₀, ha⟩
  | a7 _ =>
      simp only [sat_imp, sat_nec, rel_all, rel_hist, box_all, TWFrame.box_historical]
      exact fun h w' _ ↦ h w'
  | a6 _ =>
      simp only [sat_imp, sat_nec, sat_Pst, rel_hist, Index.inv_future, Index.diamond_past,
        TWFrame.box_historical]
      rintro ⟨t', ht', hN⟩ w' hw'
      exact ⟨t', ht', hN w' (F.antitone_sim ht'.le hw')⟩
  | a8a _ =>
      simp only [sat_imp, sat_nec, sat_Pst, rel_all, Index.inv_future, Index.diamond_past, box_all]
      rintro ⟨t', ht', hbox⟩ w'; exact ⟨t', ht', hbox w'⟩
  | a8b _ =>
      simp only [sat_imp, sat_nec, sat_Fut, rel_all, Index.diamond_future, box_all]
      rintro ⟨t', ht', hbox⟩ w'; exact ⟨t', ht', hbox w'⟩
  | mp _ _ ihab iha => exact sat_imp.1 (ihab V t w) (iha V t w)
  | necH _ ih =>
      simp only [sat_H, Index.inv_future, Index.box_past]; exact fun t' _ ↦ ih V t' w
  | necN _ ih =>
      simp only [sat_nec, rel_hist, TWFrame.box_historical]; exact fun w' _ ↦ ih V t w'
  | necBox _ ih => simp only [sat_nec, rel_all, box_all]; exact fun w' ↦ ih V t w'
  | @ir a q _ hq ih =>
      classical
      let V' : Atom → Index World T → Prop := fun p i ↦ if p = q then t < i.time else V p i
      have hbox : (Formula.and (.neg (.atom q)) (.G (.atom q))).box.Sat Index.future (rel F) V'
          ⟨w, t⟩ := by
        simp only [sat_nec, rel_all, box_all, sat_and, sat_neg, sat_G, Index.box_future,
          sat_atom, V', ite_true]
        exact fun _ ↦ ⟨lt_irrefl t, fun _ ht' ↦ ht'⟩
      have hagree : ∀ p ∈ a.atoms, V p = V' p := fun p hp ↦ by
        have hpq : p ≠ q := fun e ↦ hq (e ▸ hp)
        simp only [V', ite_eq_right hpq]
      have e : a.Sat Index.future (rel F) V = a.Sat Index.future (rel F) V' :=
        dependsOn_sat a hagree
      exact e ▸ sat_imp.1 (ih V' t w) hbox

/-- An atom's implying its own historical necessity is valid over Thomason's assignments, by his
(6), and is not provable in `TW`, whose models allow any valuation. -/
theorem not_provable_imp_N (p : Atom) :
    (∀ {T World : Type} [LinearOrder T] (F : TWFrame World T)
      (V : Atom → Index World T → Prop), Thomason1984.IsAssignment F V → ∀ t w,
        ((Formula.atom p).imp (Formula.atom p).N).Sat Index.future (rel F) V ⟨w, t⟩) ∧
    ¬ Provable ((Formula.atom p).imp (Formula.atom p).N) := by
  refine ⟨fun F V hV t w ↦ ?_, fun h ↦ ?_⟩
  · simp only [sat_imp, sat_nec, rel_hist, TWFrame.box_historical, sat_atom]
    exact fun h w' hw' ↦ (hV p le_rfl hw').1 h
  · have hv : Valid.{0, 0} ((Formula.atom p).imp (Formula.atom p).N) := soundness h
    have hs := hv (T := Unit) (World := Bool) ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩
      (fun _ i ↦ i.world = true) () true
    exact Bool.false_ne_true (TWFrame.box_historical.1 (sat_imp.1 hs rfl) false trivial)

end VonKutschera1997
