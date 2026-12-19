import V3.T19WindowChoice
import V3.T19Blend
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowProof
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)

/-- The minus sign orients the common-start balance. No sign restriction is imposed. -/
def ascent (a : Act) := -forecastRemaining R r a

theorem ascent_eq (a : Act) :
    ascent R r a = eventReport r a - mean (Joint.startLaw r) (rootRemaining R) := by
  rw [eventReport_eq_gain]
  unfold ascent forecastRemaining balanceAt Joint.startLaw
  rw [estimate_mean]
  grind only

/-- Each simulated trace carries its own before and after cuts. -/
theorem trial_drop (W : Meter) (a : Act) :
    estimate W (fun C => U C r.start - U C (r.start + r.length)) (records r a) =
    eventReport r a := by
  have e : (fun C : Chain E => U C r.start - U C (r.start + r.length)) =
      (fun C => due C r.start r.length) := funext fun C => (suffix C _ _).symm
  rw [e,estimate_mean]
  exact (estimate_due r.meter (records r a) r.start r.length).symm

open EstimateFix.Conditional in
/-- Factual coordinate at the common origin, then the change on each trial's
    own records. Neither a common future nor a fitted factual support is used. -/
theorem origin_and_drop (v : S → Rat) (same : Identity.SameO R v)
    (L : Act → S × Rat → Rat) (neutral : Neutral (Joint.startLaw r).rows Prod.snd L)
    (W : Meter) :
    ∃ k : Rat, (∀ y, v y = k - rootRemaining R y) ∧ ∀ a,
      given W (Joint.startLaw r).rows Prod.snd L (fun _ z => v z.1) a +
        estimate W (fun C => U C r.start - U C (r.start + r.length)) (records r a) =
      k + ascent R r a := by
  obtain ⟨k,h⟩ := (Identity.same_iff R v).mp same
  refine ⟨k,h,?_⟩
  intro a
  rw [given_eq (Joint.startLaw r).norm neutral,trial_drop,ascent_eq]
  change mean (Joint.startLaw r) v + _ = _
  have e : mean (Joint.startLaw r) v =
      mean (Joint.startLaw r) (fun _ => k) - mean (Joint.startLaw r) (rootRemaining R) := by
    rw [show v = (fun y => k - rootRemaining R y) from funext h]
    exact avg_sub (Joint.startLaw r).rows Prod.snd (fun _ => k)
      (fun z => rootRemaining R z.1)
  rw [e,fixed]
  grind only

theorem original_progress : Identity.SameO R (rootProgress R) :=
  (Identity.same_iff R _).mpr ⟨rootRemaining R (R.stage 0),fun _ => rfl⟩

theorem window_diff (h : Measured (M := M) x r w)
    {K : Nat} (cover : w.b (M.present x) ≤ K)
    {a b : Act} (ha : M.present x a) (hb : M.present x b) :
    w.q K a - w.q K b = ascent R r a - ascent R r b := by
  rw [w.windowDiff (M.present x) cover (w.b_le_B (M.present x)) ha hb,
      as_report x r w (aligned x r w h) ha,as_report x r w (aligned x r w h) hb,
      ascent_eq,ascent_eq]
  grind only

theorem affine_window (h : Measured (M := M) x r w)
    {K : Nat} (cover : w.b (M.present x) ≤ K) :
    Blend.AffineOn (M.present x) (w.q K) (ascent R r) := by
  by_cases z : ∃ b, M.present x b
  · obtain ⟨b,hb⟩ := z
    refine ⟨1,ascent R r b - w.q K b,by decide,?_⟩
    intro a ha
    have e := window_diff R x r w h cover ha hb
    rw [Rat.one_mul]
    grind only
  · exact ⟨1,0,by decide,fun a ha => (z ⟨a,ha⟩).elim⟩

theorem blend_window (h : Measured (M := M) x r w)
    {K : Nat} (cover : w.b (M.present x) ≤ K) (W : Meter) :
    Blend.Test W (M.present x) (w.q K) (ascent R r) :=
  Blend.affine_test W (affine_window R x r w h cover)

end
end ATI.Reconstruction.HistoricalReversal.Process.WindowProof
