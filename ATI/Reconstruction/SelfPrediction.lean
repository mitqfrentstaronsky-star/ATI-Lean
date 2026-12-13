namespace ATI.Reconstruction.SelfPrediction

universe u v

abbrev Decider (Input : Type u) (Choice : Type v) := Input → Choice
abbrev ActualChoice (Input : Type u) (Choice : Type v) := Input → Choice

def ActualChoiceFromDecider {Input : Type u} {Choice : Type v}
    (F : Decider Input Choice → ActualChoice Input Choice)
    (d : Decider Input Choice) : ActualChoice Input Choice := F d

/-- Diagonal self-application: the actual response has no fixed point with
the decision report. The response condition is explicit, not inferred from
mere dependence on a report. One input suffices for the contradiction. -/
theorem L_NCP {Input : Type u} {Choice : Type v}
    (e₀ : Input) (diagonal : Choice → Choice)
    (diagonal_no_fixed_point : ∀ x, diagonal x ≠ x)
    (F : Decider Input Choice → ActualChoice Input Choice)
    (h_diagonal : ∀ d e, F d e = diagonal (d e)) :
    ¬ ∃ d : Decider Input Choice, ∀ e, d e = ActualChoiceFromDecider F d e := by
  intro ⟨d, h⟩
  have fixed : d e₀ = diagonal (d e₀) :=
    (h e₀).trans (h_diagonal d e₀)
  exact diagonal_no_fixed_point (d e₀) fixed.symm

theorem bool_diagonal_no_fixed_point (x : Bool) : Bool.not x ≠ x := by
  cases x <;> decide

/-- Concrete realization of the user's diagonal response condition. -/
def diagonalResponse {Input : Type u} (d : Decider Input Bool) :
    ActualChoice Input Bool := fun e => !(d e)

theorem bool_L_NCP {Input : Type u} (e₀ : Input) :
    ¬ ∃ d : Decider Input Bool, ∀ e, d e = diagonalResponse d e :=
  L_NCP e₀ Bool.not bool_diagonal_no_fixed_point diagonalResponse (fun _ _ => rfl)

/-- A prediction participates in the phenomenon it predicts. -/
def Accurate (response : Bool → Bool) (forecast : Bool) : Prop :=
  response forecast = forecast

theorem contrary_response_defeats_every_forecast (forecast : Bool) :
    ¬ Accurate Bool.not forecast := by
  exact bool_diagonal_no_fixed_point forecast

/-- No predictor can be correct for every prediction-responsive system. -/
theorem no_universal_closed_prediction :
    ¬ ∃ predictor : (Bool → Bool) → Bool,
      ∀ response, Accurate response (predictor response) := by
  intro ⟨predictor, correct⟩
  exact contrary_response_defeats_every_forecast _ (correct Bool.not)

/-- Self-application alone does not rule out accurate prediction. -/
theorem self_fulfilling_prediction_is_consistent (forecast : Bool) :
    Accurate id forecast := rfl

/-- An incorrect forecast does not make the actual history inconsistent. -/
theorem contrary_actual_result_exists (forecast : Bool) :
    ∃ actual : Bool, actual = !forecast ∧ actual ≠ forecast := by
  exact ⟨!forecast, rfl, contrary_response_defeats_every_forecast forecast⟩

end ATI.Reconstruction.SelfPrediction
