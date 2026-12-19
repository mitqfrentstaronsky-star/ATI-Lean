import V3.T19LocalAuthority
namespace ATI.Reconstruction.HistoricalReversal.Process.Subdivision
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)
open WindowProof

/-- The finite tests alone fix the cross product, without any calibration
    of the sign, price of the unit, or terminal numerical value. -/
theorem cross_table {V : Reader} {d : Rat} {xs : Table} (h : Check V d xs) :
    V xs * d = V [(1,d)] * weighted xs := by
  induction xs with
  | nil =>
    change V [] = 0 at h
    change V [] * d = V [(1,d)] * 0
    rw [h,Rat.zero_mul,Rat.mul_zero]
  | cons z xs ih =>
    obtain ⟨p,x⟩ := z
    obtain ⟨e,a,b,t⟩ := h
    have f : V [(p,x)] * d = V [(p,d)] * x := cross a
    have g : V [(p,d)] * 1 = V [(1,d)] * p := cross b
    have l := ih t
    change V ((p,x)::xs) * d = V [(1,d)] * (p*x + weighted xs)
    rw [e]
    grind

theorem ratio {V : Reader} {display : Out → Table}
    {d : Rat} (nz : d ≠ 0) {flags : Flags E Act}
    (forecasts : ModelLaw (M := M) x r display flags)
    {a : Act} (ha : M.present x a)
    (test : Check V d (display (M.predicts x a))) :
    V (display (M.predicts x a)) = (V [(1,d)] / d) * prior r flags a := by
  have e := r.meter.invariant _ _ (forecasts a ha)
  rw [lmc,lmc] at e
  have q : weighted (display (M.predicts x a)) = prior r flags a := by
    let T : Instruments r := fun b => Indicator.standard (records r b).rows
    rw [← prior_unique r T flags a,eval_eq]
    exact e
  have t := cross_table test
  rw [q] at t
  have u : V [(1,d)] / d * d = V [(1,d)] := Rat.div_mul_cancel nz
  apply cancel _ nz
  grind

/-- All differences obey the same conversion, including for zero slope. -/
theorem uncalibrated {V : Reader} {display : Out → Table}
    {d : Rat} (nz : d ≠ 0)
    (forecasts : ModelLaw (M := M) x r display resolved)
    (tests : ∀ m, M.present x m → Check V d (display (M.predicts x m)))
    {a b : Act} (ha : M.present x a) (hb : M.present x b)
    (same : mean (records r a) (fun C => Q C r.start) =
      mean (records r b) (fun C => Q C r.start)) :
    V (display (M.predicts x a)) - V (display (M.predicts x b)) =
      (V [(1,d)] / d) * (forecastRemaining R r b - forecastRemaining R r a) := by
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  rw [ratio x r nz forecasts ha (tests a ha),ratio x r nz forecasts hb (tests b hb),
    ← exact_difference R r T _ _ same,prior_unique,prior_unique]
  grind

variable (gs : G → AdvancePurpose M) (read : S → Out) (star : G)
variable (calls : S → G → G → Prop)

/-- The existing one-way licensing rule rules out reversal. The cross
    product rules out a false tie unless the reference receives zero.
    No positive reference price, anchor identity or active menu pair assumed. -/
theorem order_or_zero
    {V : Reader} {display : Out → Table} {d : Rat} (nz : d ≠ 0)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (update : Governance.Updated R calls x star r gs read)
    (forecasts : ModelLaw (M := M) x r display resolved)
    (tests : ∀ m, M.present x m → Check V d (display (M.predicts x m)))
    (actual : Value.Represents (gs star) x (fun m => V (display (M.predicts x m))))
    (b : Rat) (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = b) :
    BoundEquivalenceGoal R r gs read x star ∨
      (V [(1,d)] = 0 ∧ ∀ m, M.present x m → V (display (M.predicts x m)) = 0) := by
  by_cases zero : V [(1,d)] = 0
  · right
    refine ⟨zero,?_⟩
    intro m hm
    have e := cross_table (tests m hm)
    rw [zero,Rat.zero_mul] at e
    exact (Rat.mul_eq_zero.mp e).resolve_right nz
  left
  apply (adopted_equivalence_iff R r gs read x star update.content.adopted).mpr
  intro a c ha hc
  refine ⟨Governance.licensed_step R calls x star r gs read ok update ha hc,?_⟩
  intro lt
  apply (actual a c ha hc).mpr
  change V (display (M.predicts x c)) < V (display (M.predicts x a))
  apply Classical.byContradiction
  intro no
  have rev : ¬ V (display (M.predicts x a)) < V (display (M.predicts x c)) := by
    intro gt
    have opposite := Governance.licensed_step R calls x star r gs read ok update hc ha ((actual c a hc ha).mpr gt)
    grind only
  have eq : V (display (M.predicts x a)) = V (display (M.predicts x c)) := by grind only
  have e := uncalibrated R x r nz forecasts tests ha hc ((base _ ha).trans (base _ hc).symm)
  have mult : V [(1,d)] / d * (forecastRemaining R r c - forecastRemaining R r a) = 0 := by grind only
  have diff := (physical_advance_iff R r a c).mp lt
  have q := (Rat.mul_eq_zero.mp mult).resolve_right (by grind only)
  have t : V [(1,d)] / d * d = V [(1,d)] := Rat.div_mul_cancel nz
  rw [q,Rat.zero_mul] at t
  exact zero t.symm

/-- No calibration, all-zero branch, or unknown sign of the scale is silently
    discarded. This gives the choice result as soon as the reference is detected. -/
theorem unpriced_choice
    {V : Reader} {display : Out → Table} {d : Rat} (nz : d ≠ 0)
    (detect : V [(1,d)] ≠ 0)
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (update : Governance.Updated R calls x star r gs read)
    (forecasts : ModelLaw (M := M) x r display resolved)
    (tests : ∀ m, M.present x m → Check V d (display (M.predicts x m)))
    (actual : Value.Represents (gs star) x (fun m => V (display (M.predicts x m))))
    (b : Rat) (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = b)
    (dom : AdvanceDefinition.Conforms (gs star) x) {c : Act} (sel : M.selected x c) :
    BoundEquivalenceGoal R r gs read x star ∧ GeneralChoice.Top (M.present x) (prior r resolved) c := by
  have g := (order_or_zero R x r gs read star calls nz ok update forecasts tests actual b base).resolve_right
    (fun z => detect z.1)
  have e := (adopted_equivalence_iff R r gs read x star update.content.adopted).mp g
  have hc := dom c sel
  refine ⟨g,hc.1,?_⟩
  intro m hm
  let T : Instruments r := fun a => Indicator.standard (records r a).rows
  rw [← prior_unique r T _ m,← prior_unique r T _ c,forward,forward,base m hm,base c hc.1]
  have no : ¬ eventReport r c < eventReport r m :=
    fun lt => hc.2.2 ⟨m,hm,(e m c hm hc.1).mpr lt⟩
  grind only

end
end ATI.Reconstruction.HistoricalReversal.Process.Subdivision
