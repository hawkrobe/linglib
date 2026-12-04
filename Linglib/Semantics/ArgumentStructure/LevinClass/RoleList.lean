module

public import Linglib.Data.VerbClasses.Levin1993.Class
public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.ArgumentSelection
public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.RoleList

/-!
# The role lists of the Levin classes

A verb class shares an argument structure, so the proto-role entailments of a verb's arguments
are a property of its class before they are a property of the verb. We define
`LevinClass.roleList`, the role list of a class of [levin-1993], for the classes whose role list
the library states, and `none` for the others. A verb listed in several classes has the role list
of each, one for each of its senses.

The realization order of each of these role lists agrees with the argument selection principle of
[dowty-1991]: no object outranks its subject. The two classes of psychological verbs are the
case in which the principle does not decide, their arguments having equal counts, and a change of
state in the experiencer decides it for the stimulus.

## Main definitions

* `LevinClass.roleList`: the role list of a class.

## Main results

* `LevinClass.not_outranks_of_mem_roleList`: in the role list of a class, the object does not
  outrank the subject.
* `LevinClass.alternates_of_mem_roleList_amuse`, `LevinClass.alternates_of_mem_roleList_admire`:
  the subject and object of a psychological verb alternate.
* `LevinClass.outranks_insert_changeOfState_amuse`: the stimulus outranks an experiencer that
  changes state.

## References

* [dowty-1991]
* [levin-1993]
-/

@[expose] public section

namespace ArgumentStructure

open EntailmentProfile

namespace LevinClass

variable {c : LevinClass} {r : RoleList} {o : EntailmentProfile}

/-- The role list of a class: of the amuse verbs a stimulus subject and an experiencer object, of
the admire verbs the reverse, and those of the want verbs, the two subclasses of the wipe verbs
and the verbs of disappearance; `none` for a class whose role list is not stated. -/
def roleList : LevinClass → Option RoleList
  | .amuse => some psychCausal
  | .admire => some psychState
  | .want => some desire
  | .wipeManner => some ArgumentStructure.wipeManner
  | .wipeInstrument => some ArgumentStructure.wipeInstrument
  | .disappearance => some ArgumentStructure.disappearance
  | _ => none

@[simp] theorem roleList_amuse : roleList .amuse = some psychCausal := rfl

@[simp] theorem roleList_admire : roleList .admire = some psychState := rfl

/-- The role lists of the classes that have one. -/
theorem mem_of_mem_roleList (hr : r ∈ c.roleList) :
    r ∈ [psychCausal, psychState, desire, ArgumentStructure.wipeManner,
      ArgumentStructure.wipeInstrument, ArgumentStructure.disappearance] := by
  unfold roleList at hr
  split at hr <;> simp_all

/-- In the role list of a class, the object does not outrank the subject. -/
theorem not_outranks_of_mem_roleList (hr : r ∈ c.roleList) (ho : o ∈ r.objectProfile) :
    ¬ Outranks o r.subjectProfile := by
  have hr := mem_of_mem_roleList hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : experiencerProfile = o := by simpa [psychCausal] using ho
    exact (alternates_iff.1 (by decide : Alternates stimulusProfile experiencerProfile)).2
  · obtain rfl : stimulusProfile = o := by simpa [psychState] using ho
    exact (alternates_iff.1 (by decide : Alternates experiencerProfile stimulusProfile)).2
  · obtain rfl : {.dependentExistence} = o := by simpa [desire] using ho
    exact not_lt.2 (selectionRank_mono (by decide) (by decide))
  · obtain rfl : contactObject = o := by simpa [ArgumentStructure.wipeManner] using ho
    exact not_lt.2 (selectionRank_mono (by decide) (by decide))
  · obtain rfl : contactObject = o := by simpa [ArgumentStructure.wipeInstrument] using ho
    exact not_lt.2 (selectionRank_mono (by decide) (by decide))
  · simp [ArgumentStructure.disappearance] at ho

/-- The stimulus and the experiencer of an amuse verb alternate. -/
theorem alternates_of_mem_roleList_amuse (hr : r ∈ roleList .amuse)
    (ho : o ∈ r.objectProfile) : Alternates r.subjectProfile o := by
  obtain rfl : psychCausal = r := by rwa [roleList_amuse, Option.mem_def, Option.some.injEq] at hr
  obtain rfl : experiencerProfile = o := by simpa [psychCausal] using ho
  decide

/-- The experiencer and the stimulus of an admire verb alternate. -/
theorem alternates_of_mem_roleList_admire (hr : r ∈ roleList .admire)
    (ho : o ∈ r.objectProfile) : Alternates r.subjectProfile o := by
  obtain rfl : psychState = r := by rwa [roleList_admire, Option.mem_def, Option.some.injEq] at hr
  obtain rfl : stimulusProfile = o := by simpa [psychState] using ho
  decide

/-- The stimulus of an amuse verb outranks an experiencer that changes state, as it does on the
inchoative reading ([dowty-1991] p. 580). -/
theorem outranks_insert_changeOfState_amuse (hr : r ∈ roleList .amuse)
    (ho : o ∈ r.objectProfile) : Outranks r.subjectProfile (insert .changeOfState o) := by
  refine (alternates_of_mem_roleList_amuse hr ho).outranks_insert (by decide) ?_
  obtain rfl : psychCausal = r := by rwa [roleList_amuse, Option.mem_def, Option.some.injEq] at hr
  obtain rfl : experiencerProfile = o := by simpa [psychCausal] using ho
  decide

end LevinClass

end ArgumentStructure
