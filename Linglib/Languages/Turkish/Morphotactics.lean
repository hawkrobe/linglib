module

public import Linglib.Languages.Turkish.Case
public import Linglib.Morphology.Morphotactics.Template.Basic
public import Linglib.Phonology.Hiatus
public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Languages.Turkish.Phonology

/-!
# Turkish morphotactics

This file defines the inflectional suffixes of the Turkish finite verb and nominal and the order
in which they appear, following the reference grammar of [goksel-kerslake-2005].

A `Suffix` is a citation form: the segments that always appear, preceded by a bracketed initial
segment if it has one, as the `y` of -(y)A and the `I` of -(I)m. `Suffix.attach` attaches a
suffix to a stem, the bracketed segment appearing exactly when it differs from the last segment
of the stem in being a vowel, so that vowels and consonants alternate across the juncture
(`Suffix.attach_concat_alternates`). After a vowel-final stem this is a repair of hiatus
(`Suffix.attach_concat_eq_repair`). `underlying` attaches a string of suffixes in turn, and
`realize` is the surface form of the result.

The finite verb and the nominal each have their positions (`Verb.Slot`, `Nominal.Slot`), the
exponents of each position and a template. The verb's positions are voice, possibility,
negation, auxiliary, tense with aspect and modality, copula, person and -DIr, of which voice
alone stacks; the nominal's are number, possession and case. The person markers and the
possessives are `Agreement.Paradigm`s. `Verb.Licensed` admits the order of the template, and
also a person marker before the copular marker or after -DIr where the grammar allows it.

## Implementation notes

The question clitic mI is placed by `Turkish.QuestionParticles.mi.insert`; the clitic dA, which
can interrupt -(y)Abil, is not represented. The final `n` that the third-person possessives take
before a case suffix belongs to neither citation form and is supplied by `Nominal.forms`. The
stem-conditioned allomorphs of the causative and the passive and the irregular negative of the
aorist are not represented.

## References

* [A. Göksel and C. Kerslake, *Turkish: A Comprehensive Grammar* (2005)][goksel-kerslake-2005]
-/

@[expose] public section

open Phonology

namespace Turkish

open Turkish.Phonology

/-! ### Suffixes and their attachment -/

/-- A suffix in citation form consists of the segments that always appear, preceded by a
bracketed initial segment if it has one, as the `y` of -(y)A and the `I` of -(I)m (§6.1.3). -/
structure Suffix where
  /-- The bracketed initial segment. -/
  bracketed : Option Segment := none
  /-- The segments that always appear. -/
  segments : List Segment
  deriving DecidableEq

namespace Suffix

/-- `s.initial w` is what the bracketed segment of `s` contributes after the stem `w`. The
segment appears exactly when it keeps vowels and consonants apart, a vowel after a consonant
and a consonant after a vowel (§6.1.3). -/
def initial (s : Suffix) (w : List Segment) : List Segment :=
  (s.bracketed.filter fun b ↦ decide (∀ l ∈ w.getLast?, ¬ (b.IsVowel ↔ l.IsVowel))).toList

/-- `s.attach w` is the stem `w` with the suffix `s` attached. -/
def attach (w : List Segment) (s : Suffix) : List Segment := w ++ s.initial w ++ s.segments

@[simp] theorem initial_of_bracketed_eq_none {s : Suffix} (h : s.bracketed = none)
    (w : List Segment) : s.initial w = [] := by
  simp [initial, h]

theorem initial_concat {s : Suffix} {b : Segment} (h : s.bracketed = some b)
    (w : List Segment) (l : Segment) :
    s.initial (w ++ [l]) = if (b.IsVowel ↔ l.IsVowel) then [] else [b] := by
  by_cases hb : (b.IsVowel ↔ l.IsVowel) <;> simp [initial, h, hb]

/-- A suffix whose bracketed segment differs from its first fixed segment in being a vowel, as
every bracketed suffix of the grammar does, attaches with vowels and consonants alternating
across the juncture, so the segment after the stem-final `l` differs from `l` in being a
vowel. -/
theorem attach_concat_alternates {s : Suffix} {b h : Segment} {t : List Segment}
    (hb : s.bracketed = some b) (hs : s.segments = h :: t) (hbh : ¬ (b.IsVowel ↔ h.IsVowel))
    (w : List Segment) (l : Segment) :
    ∃ x r, s.attach (w ++ [l]) = w ++ l :: x :: r ∧ ¬ (l.IsVowel ↔ x.IsVowel) := by
  by_cases hbl : (b.IsVowel ↔ l.IsVowel)
  · exact ⟨h, t, by simp [attach, initial_concat hb, hbl, hs], fun hlh ↦ hbh (hbl.trans hlh)⟩
  · exact ⟨b, h :: t, by simp [attach, initial_concat hb, hbl, hs], fun hlb ↦ hbl hlb.symm⟩

/-- After a vowel-final stem a bracketed vowel is lost, so attachment is the elision of the
second of the two vowels that meet. -/
theorem attach_concat_eq_eraseIdx {s : Suffix} {b l : Segment} (hb : s.bracketed = some b)
    (hl : l.IsVowel) (hbv : b.IsVowel) (w : List Segment) :
    s.attach (w ++ [l]) = (w ++ l :: b :: s.segments).eraseIdx (w.length + 1) := by
  simp [attach, initial_concat hb, hl, hbv, List.eraseIdx_append_of_length_le]

/-- After a vowel-final stem a bracketed consonant appears before the vowel of the suffix, so
attachment is the insertion of that consonant between the two vowels. -/
theorem attach_concat_eq_insertIdx {s : Suffix} {c l : Segment} (hb : s.bracketed = some c)
    (hl : l.IsVowel) (hc : ¬ c.IsVowel) (w : List Segment) :
    s.attach (w ++ [l]) = (w ++ l :: s.segments).insertIdx (w.length + 1) c := by
  simp [attach, initial_concat hb, hl, hc, List.insertIdx_append_of_length_le,
    List.insertIdx_succ_cons]

/-- After a vowel-final stem the attachment of a bracketed suffix is a repair of hiatus. If the
bracketed segment is a vowel it is in hiatus with the stem's and is elided, and if it is a
consonant it is inserted into the hiatus of the stem's vowel and the suffix's. -/
theorem attach_concat_eq_repair {s : Suffix} {b h : Segment} {t : List Segment}
    (hb : s.bracketed = some b) (hs : s.segments = h :: t) (hbh : ¬ (b.IsVowel ↔ h.IsVowel))
    (w : List Segment) {l : Segment} (hl : l.IsVowel) :
    (Hiatus.At (w ++ l :: b :: s.segments) w.length ∧
        s.attach (w ++ [l]) = (w ++ l :: b :: s.segments).eraseIdx (w.length + 1)) ∨
      (Hiatus.At (w ++ l :: s.segments) w.length ∧
        s.attach (w ++ [l]) = (w ++ l :: s.segments).insertIdx (w.length + 1) b) := by
  by_cases hbv : b.IsVowel
  · exact .inl ⟨Hiatus.at_append_cons_cons.2 ⟨hl, hbv⟩, attach_concat_eq_eraseIdx hb hl hbv w⟩
  · refine .inr ⟨?_, attach_concat_eq_insertIdx hb hl hbv w⟩
    rw [hs]
    exact Hiatus.at_append_cons_cons.2 ⟨hl, by tauto⟩

end Suffix

/-- `underlying w sfxs` is the underlying form of the stem `w` with the suffixes `sfxs`
attached in turn. -/
def underlying (w : List Segment) (sfxs : List Suffix) : List Segment :=
  sfxs.foldl Suffix.attach w

@[simp] theorem underlying_nil (w : List Segment) : underlying w [] = w := rfl

@[simp] theorem underlying_cons (w : List Segment) (s : Suffix) (sfxs : List Suffix) :
    underlying w (s :: sfxs) = underlying (s.attach w) sfxs := rfl

theorem underlying_append (w : List Segment) (sfxs sfxs' : List Suffix) :
    underlying w (sfxs ++ sfxs') = underlying (underlying w sfxs) sfxs' :=
  List.foldl_append

/-- `realize w sfxs` is the surface form of the stem `w` with the suffixes `sfxs`. -/
def realize (w : List Segment) (sfxs : List Suffix) : List Segment := surface (underlying w sfxs)

@[simp] theorem length_realize (w : List Segment) (sfxs : List Suffix) :
    (realize w sfxs).length = (underlying w sfxs).length := by
  simp [realize]

/-- A suffix whose fixed segments are not empty changes every stem it attaches to. -/
theorem realize_singleton_ne_self {s : Suffix} (hs : s.segments ≠ []) (w : List Segment) :
    realize w [s] ≠ w := fun h ↦ by
  simpa [Suffix.attach, hs] using congrArg List.length h

/-! ### The finite verb -/

namespace Verb

/-- The suffix slots of a finite verb (§8.2, §8.2.3). -/
inductive Slot where
  /-- Causative, passive, reflexive and reciprocal (§8.2.1). -/
  | voice
  /-- The possibility suffix -(y)A of negative forms, position 1 (§8.2.3.1). -/
  | possibility
  /-- -mA (§8.2.2). -/
  | negation
  /-- The bound auxiliaries -(y)Abil, -(y)Iver, -(y)Agel, -(y)Ayaz, -(y)Akal and
  -(y)Adur, position 2 (§8.2.3.2). -/
  | auxiliary
  /-- The position 3 markers -DI, -mIş, -sA, the aorist, -(y)AcAK, -(I)yor, -mAlI, -mAktA and
  the optative -(y)A (§8.2.3.3). -/
  | tam
  /-- The copular markers -(y)DI, -(y)mIş and -(y)sA, position 4 (§8.3.2). -/
  | copula
  /-- Person markers (§8.4). -/
  | person
  /-- The generalizing-modality marker -DIr, position 5 (§8.3.3). -/
  | generalizing
  deriving DecidableEq, Repr, Fintype

/-- The slots in the order of the template. -/
instance : LinearOrder Slot := .lift' Slot.ctorIdx (by decide)

/-- A person-marker group of §8.4. Group 1 follows -DI, -sA and the copular markers -(y)DI and
-(y)sA, group 2 follows the other position-3 markers, the copular -(y)mIş and nominal
predicates, and group 3 the optative, its third-person forms following the verb directly. The
imperative group 4 is not represented. -/
inductive PersonGroup where
  | one
  | two
  | three
  deriving DecidableEq, Repr

/-- The person markers of group 1 (§8.4). The second-person plural is also the formal
singular, and the third-person singular is zero. -/
def PersonGroup.one.paradigm : Agreement.Paradigm Suffix :=
  [(.personNumber .first .singular, ⟨none, [m]⟩), (.personNumber .second .singular, ⟨none, [n]⟩),
   (.personNumber .third .singular, ⟨none, []⟩), (.personNumber .first .plural, ⟨none, [k]⟩),
   (.personNumber .second .plural, ⟨none, [n, I, z]⟩),
   (.personNumber .third .plural, ⟨none, [l, A, r]⟩)]

/-- The person markers of group 2 (§8.4), whose first-person markers -(y)Im and -(y)Iz take
the buffer `y`. -/
def PersonGroup.two.paradigm : Agreement.Paradigm Suffix :=
  [(.personNumber .first .singular, ⟨some y, [I, m]⟩),
   (.personNumber .second .singular, ⟨none, [s, I, n]⟩),
   (.personNumber .third .singular, ⟨none, []⟩), (.personNumber .first .plural, ⟨some y, [I, z]⟩),
   (.personNumber .second .plural, ⟨none, [s, I, n, I, z]⟩),
   (.personNumber .third .plural, ⟨none, [l, A, r]⟩)]

/-- The person markers of group 3 (§8.4). The second-person plural is also the formal singular,
and the third-person plural is -sIn with -lAr. -/
def PersonGroup.three.paradigm : Agreement.Paradigm Suffix :=
  [(.personNumber .first .singular, ⟨none, [y, I, m]⟩),
   (.personNumber .second .singular, ⟨none, [s, I, n]⟩),
   (.personNumber .third .singular, ⟨none, [s, I, n]⟩),
   (.personNumber .first .plural, ⟨none, [l, I, m]⟩),
   (.personNumber .second .plural, ⟨none, [s, I, n, I, z]⟩),
   (.personNumber .third .plural, ⟨none, [s, I, n, l, A, r]⟩)]

/-- The paradigm of a person-marker group. -/
def PersonGroup.paradigm : PersonGroup → Agreement.Paradigm Suffix
  | .one => PersonGroup.one.paradigm
  | .two => PersonGroup.two.paradigm
  | .three => PersonGroup.three.paradigm

/-- The exponents of each slot (§8.2.1 to §8.4). -/
inductive Exponent : Slot → Type where
  /-- -(I)ş (§8.2.1.4). -/
  | reciprocal : Exponent .voice
  /-- -(I)n (§8.2.1.3). -/
  | reflexive : Exponent .voice
  /-- -DIr, with the stem-conditioned allomorphs -t, -It, -Ir, -Ar and -Art (§8.2.1.1). -/
  | causative : Exponent .voice
  /-- -Il, with -In after `l` and -n after a vowel (§8.2.1.2). -/
  | passive : Exponent .voice
  /-- -(y)A, possibility; negative forms only (§8.2.3.1). -/
  | possibility : Exponent .possibility
  /-- -mA (§8.2.2). -/
  | negative : Exponent .negation
  /-- -(y)Abil, possibility (§8.2.3.2). -/
  | abil : Exponent .auxiliary
  /-- -(y)Iver, non-premeditative. -/
  | iver : Exponent .auxiliary
  | agel : Exponent .auxiliary
  | ayaz : Exponent .auxiliary
  | akal : Exponent .auxiliary
  | adur : Exponent .auxiliary
  /-- -DI, perfective (§8.2.3.3). -/
  | di : Exponent .tam
  /-- -mIş, perfective/evidential. -/
  | miş : Exponent .tam
  /-- -sA, conditional. -/
  | sa : Exponent .tam
  /-- -(A/I)r, negative -z. -/
  | aorist : Exponent .tam
  /-- -(y)AcAK, future. -/
  | acak : Exponent .tam
  /-- -(I)yor, imperfective. -/
  | iyor : Exponent .tam
  /-- -mAlI, obligative. -/
  | mali : Exponent .tam
  /-- -mAktA, imperfective. -/
  | makta : Exponent .tam
  /-- -(y)A, optative. -/
  | optative : Exponent .tam
  /-- -(y)DI, past copula (§8.3.2). -/
  | pastCopula : Exponent .copula
  /-- -(y)mIş, evidential copula. -/
  | evidentialCopula : Exponent .copula
  /-- -(y)sA, conditional copula. -/
  | conditionalCopula : Exponent .copula
  /-- A person marker, the cell of a group's paradigm (§8.4). -/
  | person (group : PersonGroup) (cell : Agreement.Features) : Exponent .person
  /-- -DIr, generalizing modality (§8.3.3). -/
  | dir : Exponent .generalizing
  deriving DecidableEq

variable {σ : Slot}

/-- The citation form of an exponent. The stem-conditioned allomorphs of the causative and the
passive (§8.2.1) and the `A` of the aorist -(A/I)r are not represented, and a person cell
outside its group's paradigm has the empty form. -/
def Exponent.form : Exponent σ → Suffix
  | .reciprocal => ⟨some I, [ş]⟩
  | .reflexive => ⟨some I, [n]⟩
  | .causative => ⟨none, [D, I, r]⟩
  | .passive => ⟨none, [I, l]⟩
  | .possibility => ⟨some y, [A]⟩
  | .negative => ⟨none, [m, A]⟩
  | .abil => ⟨some y, [A, b, i, l]⟩
  | .iver => ⟨some y, [I, v, e, r]⟩
  | .agel => ⟨some y, [A, g, e, l]⟩
  | .ayaz => ⟨some y, [A, y, a, z]⟩
  | .akal => ⟨some y, [A, k, a, l]⟩
  | .adur => ⟨some y, [A, d, u, r]⟩
  | .di => ⟨none, [D, I]⟩
  | .miş => ⟨none, [m, I, ş]⟩
  | .sa => ⟨none, [s, A]⟩
  | .aorist => ⟨some I, [r]⟩
  | .acak => ⟨some y, [A, c, A, K]⟩
  | .iyor => ⟨some I, [y, o, r]⟩
  | .mali => ⟨none, [m, A, l, I]⟩
  | .makta => ⟨none, [m, A, k, t, A]⟩
  | .optative => ⟨some y, [A]⟩
  | .pastCopula => ⟨some y, [D, I]⟩
  | .evidentialCopula => ⟨some y, [m, I, ş]⟩
  | .conditionalCopula => ⟨some y, [s, A]⟩
  | .person g c => (g.paradigm.realize c).getD ⟨none, []⟩
  | .dir => ⟨none, [D, I, r]⟩

/-- The citation forms of a string of exponents. -/
def forms (xs : List (Σ σ, Exponent σ)) : List Suffix := xs.map (·.2.form)

@[simp] theorem forms_nil : forms [] = [] := rfl

@[simp] theorem forms_cons (x : Σ σ, Exponent σ) (xs : List (Σ σ, Exponent σ)) :
    forms (x :: xs) = x.2.form :: forms xs := rfl

@[simp] theorem forms_append (xs ys : List (Σ σ, Exponent σ)) :
    forms (xs ++ ys) = forms xs ++ forms ys :=
  List.map_append

/-- The group of a person marker. -/
def Exponent.group? : Exponent σ → Option PersonGroup
  | .person g _ => some g
  | _ => none

/-- The exponents that are clitics, those of the copula and -DIr positions and the person
markers of group 2 (§11.1). -/
def Exponent.IsClitic : Exponent σ → Prop
  | .person g _ => g = .two
  | _ => σ = .copula ∨ σ = .generalizing

instance : DecidablePred (Exponent.IsClitic (σ := σ)) := fun e ↦ by
  cases e <;> unfold Exponent.IsClitic <;> infer_instance

/-- The third-person plural -lAr of groups 1 and 2, the one person marker whose place varies
(§8.3.3, §8.4). -/
def Exponent.IsThirdPlural : Exponent σ → Prop
  | .person g c => g ≠ .three ∧ c = .personNumber .third .plural
  | _ => False

instance : DecidablePred (Exponent.IsThirdPlural (σ := σ)) := fun e ↦ by
  cases e <;> unfold Exponent.IsThirdPlural <;> infer_instance

/-- The template of the finite verb lists its slots in the order of §8.2, each of which a verb
may skip, the voice slot taking any number of suffixes. -/
def template : Morphotactics.Template Slot where
  suffixSlots :=
    [.voice, .possibility, .negation, .auxiliary, .tam, .copula, .person, .generalizing]
  stacking := {.voice}

theorem pairwise_lt_suffixSlots : template.suffixSlots.Pairwise (· < ·) := by decide

/-- A string of exponents is licensed in the order of the template, or with its person marker
before the copular marker when that is a group-1 marker after -DI or the third-person plural,
or after -DIr when it is the third-person plural (§8.3.2, §8.3.3, §8.4). -/
def Licensed (xs : List (Σ σ, Exponent σ)) : Prop :=
  template.Licensed xs ∨
    ({ template with suffixSlots := [.voice, .possibility, .negation, .auxiliary, .tam, .person,
        .copula, .generalizing] }.Licensed xs ∧
      ∃ x ∈ xs, x.2.IsThirdPlural ∨ x.2.group? = some .one ∧ ⟨_, .di⟩ ∈ xs) ∨
    ({ template with suffixSlots := [.voice, .possibility, .negation, .auxiliary, .tam, .copula,
        .generalizing, .person] }.Licensed xs ∧ ∃ x ∈ xs, x.2.IsThirdPlural)

instance : DecidablePred Licensed := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

end Verb

/-! ### The nominal -/

namespace Nominal

/-- The inflectional suffix slots of a nominal (§8.1). -/
inductive Slot where
  | number
  | possession
  | case
  deriving DecidableEq, Repr

/-- The possessive suffixes (§8.1.2). The second-person plural is also the formal singular, and
the final `n` that the third-person forms take before a case suffix is supplied by `forms`. -/
def possessives : Agreement.Paradigm Suffix :=
  [(.personNumber .first .singular, ⟨some I, [m]⟩),
   (.personNumber .second .singular, ⟨some I, [n]⟩),
   (.personNumber .third .singular, ⟨some s, [I]⟩),
   (.personNumber .first .plural, ⟨some I, [m, I, z]⟩),
   (.personNumber .second .plural, ⟨some I, [n, I, z]⟩),
   (.personNumber .third .plural, ⟨none, [l, A, r, I]⟩)]

/-- The exponents of each slot (§8.1.1 to §8.1.3). -/
inductive Exponent : Slot → Type where
  /-- -lAr (§8.1.1). -/
  | plural : Exponent .number
  /-- A possessive suffix, a cell of `possessives` (§8.1.2). -/
  | possessive (cell : Agreement.Features) : Exponent .possession
  /-- -(y)I. -/
  | accusative : Exponent .case
  /-- -(y)A. -/
  | dative : Exponent .case
  /-- -DA. -/
  | locative : Exponent .case
  /-- -DAn. -/
  | ablative : Exponent .case
  /-- -(n)In. -/
  | genitive : Exponent .case
  deriving DecidableEq

variable {σ : Slot}

/-- The citation form of an exponent. -/
def Exponent.form : Exponent σ → Suffix
  | .plural => ⟨none, [l, A, r]⟩
  | .possessive c => (possessives.realize c).getD ⟨none, []⟩
  | .accusative => ⟨some y, [I]⟩
  | .dative => ⟨some y, [A]⟩
  | .locative => ⟨none, [D, A]⟩
  | .ablative => ⟨none, [D, A, n]⟩
  | .genitive => ⟨some n, [I, n]⟩

/-- The third-person possessives are the exponents that take a final `n` before a case suffix
(§6.2 (iib), §8.1.2). -/
def Exponent.IsThirdPossessive : (Σ σ, Exponent σ) → Prop
  | ⟨_, .possessive c⟩ => c = .personNumber .third .singular ∨ c = .personNumber .third .plural
  | _ => False

instance : DecidablePred Exponent.IsThirdPossessive := fun e ↦ by
  rcases e with ⟨_, _ | _ | _ | _ | _ | _ | _⟩ <;> unfold Exponent.IsThirdPossessive <;>
    infer_instance

/-- `forms es` lists the citation forms of a string of exponents, a third-person possessive
taking its final `n` when a case suffix follows, as in *tepe-si-n-de* (§8.1.2). -/
def forms : List (Σ σ, Exponent σ) → List Suffix
  | [] => []
  | e :: es =>
    (if Exponent.IsThirdPossessive e ∧ ∃ e' ∈ es.head?, e'.1 = .case then
      { e.2.form with segments := e.2.form.segments ++ [n] } else e.2.form) :: forms es

/-- The template of the nominal lists the slots number, possession and case, in that order,
each of which a nominal may skip (§8.1). -/
def template : Morphotactics.Template Slot :=
  { suffixSlots := [.number, .possession, .case] }

/-- The case a case exponent realizes. -/
def Exponent.toCase : Exponent .case → Case
  | .accusative => .acc
  | .dative => .dat
  | .locative => .loc
  | .ablative => .abl
  | .genitive => .gen

/-- The five case exponents realize five distinct cases. -/
theorem Exponent.toCase_injective : Function.Injective Exponent.toCase := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The case exponents realize every case but the nominative, which is unmarked. -/
theorem exists_toCase_eq_iff (c : Case) : (∃ e : Exponent .case, e.toCase = c) ↔ c ≠ .nom := by
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ by cases e <;> decide, fun h ↦ ?_⟩
  cases c
  · exact absurd rfl h
  exacts [⟨.accusative, rfl⟩, ⟨.dative, rfl⟩, ⟨.locative, rfl⟩, ⟨.ablative, rfl⟩,
    ⟨.genitive, rfl⟩]

end Nominal

end Turkish
