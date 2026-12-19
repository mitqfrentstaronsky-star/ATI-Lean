import V3.T19Indicator
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowProof
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)

/-- On a factual cut after generation the discarded events are all present.
    Thus trimming preserves the entire remaining amount, even before completion. -/
theorem keep_unpaid (q : E → Rat) (p keep : E → Bool) (es : List E)
    (h : ∀ e ∈ es, keep e = false → p e = true) :
    remaining q p (es.filter keep) = remaining q p es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have t := ih (fun i hi => h i (List.mem_cons_of_mem e hi))
    cases a : keep e with
    | false =>
      have f := h e List.mem_cons_self a
      simp [a,remaining,f,t,Rat.zero_add]
    | true => simp [a,remaining,t]

open ActualSpan in
theorem unpaid_eq (D : RootReadout S G Nat P E) (p : Member D) (time : clock D) (y : S)
    (after : born D p ≤ D.context.position y) :
    unpaid D p y = rootRemaining D y := by
  apply keep_unpaid
  intro e _ miss
  have earlier : ¬ born D p ≤ D.context.eventPosition e := of_decide_eq_false miss
  apply (FiniteClosureContent.present_iff (HistoricalClosure.closureFrame D.context) y e).mpr
  exact (time _ _).mpr (show D.context.eventPosition e ≤ D.context.position y by omega)

open ActualSpan in
theorem factual_span (D : RootReadout S G Nat P E) (p : Member D) (time : clock D)
    (a b : S) (ha : born D p ≤ D.context.position a) (hb : born D p ≤ D.context.position b) :
    D.N.ought D.x (Identity.insert D a b (unpaid D p a - unpaid D p b)) ∧
    ∀ z, Normative.Equivalent (jointContent D) (Identity.insert D a b z) ↔
      z = unpaid D p a - unpaid D p b := by
  rw [unpaid_eq D p time a ha,unpaid_eq D p time b hb,← Identity.balance]
  exact ⟨(Normative.ought_equivalent _ _ _ _ (Identity.source_value D a b)).mp
    (Identity.source D),Identity.identity_RE D a b⟩

theorem count (q : E → Rat) (p : E → Bool) (es : List E) :
    ATI.Magnitude.total NoTruncationTrace.ratCarrier q (es.filter p) = accumulated q p es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : p e with
    | false => simp [h,accumulated,ih,Rat.zero_add]
    | true =>
      simp only [List.filter_cons,h,ite_true,ATI.Magnitude.total,accumulated,ih]
      rfl

abbrev Flags (E A : Type) := A → Chain E → ATI.Quantity.Outcome
/-- D10 is applied to the events present at the projected cut.
    Outcome is separate from the amount and can vary across rows. -/
def d10 (flags : Flags E Act) (a : Act) (C : Chain E) :=
  ATI.Quantity.Q NoTruncationTrace.ratCarrier C.weight (flags a C)
    (C.events.filter (C.present (r.start+r.length)))

theorem d10_read (flags : Flags E Act) (a : Act) (C : Chain E) :
    d10 r flags a C = (match flags a C with
      | .failed => 0
      | .succeeded => Joint.endRead r C) := by
  unfold d10
  cases flags a C
  · rfl
  · exact count _ _ _

abbrev Instruments := (a : Act) → Indicator.Rule (records r a).rows

/-- Actual application of a table operator to the case quantities. -/
def evaluate (T : Instruments r) (f : Act → Chain E → Rat) (a : Act) :=
  (T a).run (Indicator.sample (records r a).rows (f a))

theorem eval_eq (T : Instruments r) (f : Act → Chain E → Rat) (a : Act) :
    evaluate r T f a = mean (records r a) (f a) :=
  Indicator.unique _ _ _

theorem prior_unique (T : Instruments r) (flags : Flags E Act) (a : Act) :
    evaluate r T (d10 r flags) a = prior r flags a := by
  rw [eval_eq]
  unfold prior
  exact congrArg (mean (records r a)) (funext (d10_read r flags a))

/-- A closed development has exhausted its own event list at its own end.
    This classifies the whole development, not success at an earlier cut. -/
def resolved (_ : Act) (C : Chain E) : ATI.Quantity.Outcome :=
  if U C C.finish = 0 then .succeeded else .failed

theorem resolved_full (a : Act) (C : Chain E) :
    resolved a C = .succeeded := ite_eq_left (factual_terminal C)

theorem closed_total (T : Instruments r) (a : Act) :
    evaluate r T (d10 r resolved) a = Joint.total r a := by
  rw [prior_unique]
  apply prior_eq
  intro z _ _ bad
  rw [resolved_full] at bad
  contradiction

/-- This removes even the global assumption that the simulated end has been
    reached by the scoring cut. Never identify the two times. -/
theorem closed_increment (a : Act) (C : Chain E) :
    d10 r resolved a C - Q C r.start = U C r.start - U C (r.start+r.length) := by
  rw [d10_read,resolved_full]
  exact (factual_direction C (Nat.le_add_right r.start r.length)).1

theorem forward (T : Instruments r) (a : Act) :
    evaluate r T (d10 r resolved) a =
      mean (records r a) (fun C => Q C r.start) + eventReport r a := by
  rw [closed_total]
  unfold Joint.total Joint.endRead
  rw [estimate_mean]
  have eq := meter_reads_gain r.meter (records r a) (Nat.le_add_right r.start r.length)
  change _ = _ + r.meter.v (eventRows (records r a) r.start (r.start + r.length))
  rw [eq]
  grind only

/-- The two independent traces need only have equal *mean prefixes*. -/
theorem exact_difference (T : Instruments r) (a b : Act)
    (same : mean (records r a) (fun C => Q C r.start) =
      mean (records r b) (fun C => Q C r.start)) :
    evaluate r T (d10 r resolved) a - evaluate r T (d10 r resolved) b =
      forecastRemaining R r b - forecastRemaining R r a := by
  rw [forward,forward,same]
  have ha := ascent_eq R r a
  have hb := ascent_eq R r b
  unfold ascent at ha hb
  grind only

end
end ATI.Reconstruction.HistoricalReversal.Process.WindowProof
