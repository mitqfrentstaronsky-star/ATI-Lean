import ATI.Reconstruction.FactualPurposeQuantity
import ATI.PaperI.ManifestationChain

/-!
Paper II D10 uses Paper I's actual interaction magnitude over the purpose's
achievement window. The episode and physical event history must use the same
event indices; an actual state step and D7 dominance are separate obligations.
No purpose-success, norm, or physical event weight is manufactured here.
-/
namespace ATI.Reconstruction.PhysicalQuantityBridge

open ATI.Magnitude ATI.PaperI.ManifestationChain
open ATI.Reconstruction.PurposeStructure ATI.Reconstruction.PurposeLifecycle

variable {System Event PhysicalState Value AgentState Token : Type}
variable {M : Model AgentState Token PhysicalState} {P : Purpose M}

/-- The target states and interaction events describe one actual episode.
    Only the purpose's generation-to-first-achievement window is aligned. -/
structure AlignedWindow
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (H : Episode P) where
  resolution : Resolution H
  finish_within_history : resolution.finish ≤ O.length
  actual_steps : ∀ i, H.generated ≤ i → i < resolution.finish →
    O.history.changes (O.eventAt i) (H.actual i) (H.actual (i + 1)) ∧
      H.actual i ≠ H.actual (i + 1)
  agentState : Nat → AgentState
  dominance : ∀ i, H.generated ≤ i → i < resolution.finish →
    Governs P (agentState i)

def windowEvents
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (start finish : Nat) : List Event :=
  (List.range (finish - start)).map (fun k => O.eventAt (start + k))

theorem window_event_is_actual
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (H : Episode P) (A : AlignedWindow O H)
    (e : Event) (he : e ∈ windowEvents O H.generated A.resolution.finish) :
    e ∈ O.history.events := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have index : H.generated + k < O.length := by
    have hsmall : k < A.resolution.finish - H.generated :=
      List.mem_range.mp hk
    have hstart := A.resolution.after_generation
    have hend := A.finish_within_history
    omega
  exact event_at_recorded O index

/-- The D10 event magnitude is read from the very event at that position in
    Paper I's ordered actual history. Positivity is inherited, not restated. -/
def toRealization
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (H : Episode P) (A : AlignedWindow O H) :
    FactualPurposeQuantity.Realization H O.history.carrier where
  resolution := A.resolution
  state := A.agentState
  dominance := A.dominance
  meaning := fun k => O.history.weight (O.eventAt (H.generated + k))
  positive := by
    intro k hk
    have index : H.generated + k < O.length := by
      have hstart := A.resolution.after_generation
      have hend := A.finish_within_history
      omega
    exact O.history.positive _ (event_at_recorded O index)

theorem realized_meaning_is_actual_window_M
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (H : Episode P) (A : AlignedWindow O H) :
    FactualPurposeQuantity.realizedMeaning H O.history.carrier
      (toRealization O H A) =
    total O.history.carrier O.history.weight
      (windowEvents O H.generated A.resolution.finish) := by
  unfold FactualPurposeQuantity.realizedMeaning windowEvents toRealization
  rw [cumulative_eq_history_total]
  exact (total_map O.history.carrier O.history.weight
    (fun k => O.eventAt (H.generated + k))
    (List.range (A.resolution.finish - H.generated))).symm

theorem achieved_Q_is_actual_window_M
    (O : OrderedPhysicalHistory System Event PhysicalState Value)
    (H : Episode P) (A : AlignedWindow O H) :
    FactualPurposeQuantity.Q H O.history.carrier
      (toRealization O H A).meaning A.resolution.finish A.resolution.finish =
    total O.history.carrier O.history.weight
      (windowEvents O H.generated A.resolution.finish) := by
  have achieved : AchievedBy H A.resolution.finish :=
    (achieved_iff_endpoint_reached H A.resolution _).mpr (Nat.le_refl _)
  have fixed := FactualPurposeQuantity.achieved_quantity_fixed
    H O.history.carrier (toRealization O H A) A.resolution.finish achieved
  exact fixed.trans (realized_meaning_is_actual_window_M O H A)

namespace Example

open ATI.PaperI.ManifestationChain.PairExample

def ordered : OrderedPhysicalHistory Node Link Nat Nat where
  history := history
  length := 1
  eventAt := fun _ => .ab
  enumerates := by decide
  causal := {
    precedes := fun _ _ => True
    refl := by intro _; trivial
    trans := by intro _ _ _ _ _; trivial
    antisymm := by intro a b _ _; cases a; cases b; rfl }
  compatible := by intro i j hij hj; omega

def aligned : AlignedWindow ordered PurposeLifecycle.Example.history where
  resolution := {
    finish := 1
    after_generation := by decide
    target_at_finish := by
      change (1 : Nat) = 1
      rfl
    first := by
      intro time _ early
      have zero : time = 0 := by omega
      subst time
      change (0 : Nat) ≠ 1
      decide }
  finish_within_history := by decide
  actual_steps := by
    intro i _ early
    change i < 1 at early
    have zero : i = 0 := by omega
    subst i
    constructor
    · exact ⟨rfl, rfl⟩
    · decide
  agentState := fun _ => ()
  dominance := by
    intro i _ _ token _
    trivial

theorem pair_internal_event_gives_positive_purpose_Q :
    FactualPurposeQuantity.Q PurposeLifecycle.Example.history
      ordered.history.carrier
      (toRealization ordered PurposeLifecycle.Example.history aligned).meaning
      aligned.resolution.finish aligned.resolution.finish = 1 := by
  rw [achieved_Q_is_actual_window_M ordered
    PurposeLifecycle.Example.history aligned]
  decide

end Example

end ATI.Reconstruction.PhysicalQuantityBridge
