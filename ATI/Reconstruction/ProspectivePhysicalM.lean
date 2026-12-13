import ATI.PaperI.ReaderIntegrated
import ATI.PaperI.ManifestationChain

/-! Concrete physical realization of the P* gain measure. Each represented
means/scenario/outcome is assigned one Paper-I measured interaction history;
the prospective S value is defined as that history's M. The assignment is the
semantic bridge that a full 6/9 model must construct. -/
namespace ATI.Reconstruction.ProspectivePhysicalM

open ATI.PaperI.ReaderIntegrated
open ATI.PaperI.ManifestationChain
open ATI.Magnitude
open ATI.Models

structure PhysicalFrame (Purpose Action Scenario Outcome System Event : Type) where
  purpose : Purpose
  scenarios : List Scenario
  subjectiveWeight : Action → Scenario → Nat
  admissible : Action → Prop
  selected : Action
  actualOutcome : Outcome
  predicted : Action → Scenario → Outcome
  history : Action → Scenario → Outcome → MeasuredInteractionHistory System Event Nat

def S (F : PhysicalFrame Purpose Action Scenario Outcome System Event)
    (action : Action) (scenario : Scenario) (outcome : Outcome) : Nat :=
  (F.history action scenario outcome).M

def expectedS (F : PhysicalFrame Purpose Action Scenario Outcome System Event)
    (action : Action) : Nat :=
  (F.scenarios.map (fun scenario =>
    F.subjectiveWeight action scenario *
      S F action scenario (F.predicted action scenario))).sum

theorem S_is_paperI_M
    (F : PhysicalFrame Purpose Action Scenario Outcome System Event)
    (action : Action) (scenario : Scenario) (outcome : Outcome) :
    S F action scenario outcome =
      (F.history action scenario outcome).M := rfl

theorem expectedS_is_expected_paperI_M
    (F : PhysicalFrame Purpose Action Scenario Outcome System Event)
    (action : Action) :
    expectedS F action =
      (F.scenarios.map (fun scenario =>
        F.subjectiveWeight action scenario *
          (F.history action scenario (F.predicted action scenario)).M)).sum := rfl

/-! Index-window version. The endpoints are shared by every candidate; events
are obtained from `eventAt` at those indices and are not the primitive object
of comparison. The interval is required to lie within each represented
history; equal event counts alone would not establish a common window. -/
structure IndexedFrame (Purpose Action Scenario Outcome System Event State : Type) where
  purpose : Purpose
  start : Nat
  finish : Nat
  start_le_finish : start ≤ finish
  history : Action → Scenario → Outcome →
    OrderedPhysicalHistory System Event State Nat
  finish_within_history : ∀ action scenario outcome,
    finish ≤ (history action scenario outcome).length
  scenarios : List Scenario
  subjectiveWeight : Action → Scenario → Nat
  predicted : Action → Scenario → Outcome
  admissible : Action → Prop
  selected : Action

def indexedS (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (action : Action) (scenario : Scenario) (outcome : Outcome) : Nat :=
  total natCarrier
    (fun i => (F.history action scenario outcome).history.weight
      ((F.history action scenario outcome).eventAt (F.start + i)))
    (List.range (F.finish - F.start))

theorem indexed_event_is_recorded
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (action : Action) (scenario : Scenario) (outcome : Outcome)
    (i : Nat) (within_window : i < F.finish - F.start) :
    (F.history action scenario outcome).eventAt (F.start + i) ∈
      (F.history action scenario outcome).history.events := by
  apply event_at_recorded
  have hfinish := F.finish_within_history action scenario outcome
  omega

def indexedExpectedS (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (action : Action) : Nat :=
  (F.scenarios.map (fun scenario =>
    F.subjectiveWeight action scenario *
      indexedS F action scenario (F.predicted action scenario))).sum

theorem indexed_S_is_common_index_window_M
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (action : Action) (scenario : Scenario) (outcome : Outcome) :
    indexedS F action scenario outcome =
      total natCarrier
        (fun i => (F.history action scenario outcome).history.weight
          ((F.history action scenario outcome).eventAt (F.start + i)))
        (List.range (F.finish - F.start)) := rfl

theorem indexed_expectedS_is_expected_window_M
    (F : IndexedFrame Purpose Action Scenario Outcome System Event State)
    (action : Action) :
    indexedExpectedS F action =
      (F.scenarios.map (fun scenario =>
        F.subjectiveWeight action scenario *
          indexedS F action scenario (F.predicted action scenario))).sum := rfl

end ATI.Reconstruction.ProspectivePhysicalM
