/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Schema

/-!
# Inference judgments

An **inference judgment** is a datum whose task is whether a hypothesis follows from premises:
the sentences, and the response the source reports. It is a kind of data of its own, beside the
acceptability of an expression and its truth in a context. A row has the shape of a problem of the
FraCaS test suite, one or more premises with a hypothesis and an answer, and its labels are those
of natural language inference data, so a single-premise row is an item of such a dataset.

## Main definitions

* `InferenceJudgment`: premises, a hypothesis, and the label the source gives.
* `InferenceJudgment.Label`: entailment, neutral, contradiction, or the bare denial of entailment.

## Implementation notes

* A row holds one direction. An equivalence that a source prints is two rows with the same label
  in the paper, one for each direction that the source judges.
* A source that calls an argument invalid denies entailment without saying whether the hypothesis
  is left open or excluded. Such a row is `nonEntailment`, which says no more than the source.
* The row holds no relation between meanings. Which relation a theory takes to predict the
  response, such as entailment or entailment that grants the presupposition of the hypothesis, is
  stated by the study that reads the row.

## References

* [cooper-etal-1996]
* [tonhauser-matthewson-2016]
-/

@[expose] public section

/-- The response to an inference task. FraCaS's answers *yes*, *unknown* and *no* are
`entailment`, `neutral` and `contradiction`. -/
inductive InferenceJudgment.Label where
  /-- The hypothesis follows from the premises. -/
  | entailment
  /-- The hypothesis neither follows from the premises nor is excluded by them. -/
  | neutral
  /-- The premises exclude the hypothesis. -/
  | contradiction
  /-- The hypothesis does not follow, and the source does not say whether it is excluded. -/
  | nonEntailment
  deriving DecidableEq, Repr

/-- An **inference judgment** is a datum whose task is whether a hypothesis follows from
premises. -/
structure InferenceJudgment where
  /-- A stable identifier keyed to the paper, `{authoryear}_{label}`. -/
  id : String
  /-- The paper that reports the judgment. -/
  source : SourceRef
  /-- The Glottocode of the language of the sentences. -/
  language : Glottocode
  /-- The premises, without judgment marks. -/
  premises : List String
  /-- The hypothesis. -/
  hypothesis : String
  /-- The response the source reports. -/
  label : InferenceJudgment.Label
  deriving DecidableEq, Repr
