import V3.T19ModelEvaluation

namespace ATI.Reconstruction.HistoricalReversal.Process.QueryBridge
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission DirectRead
noncomputable section
variable {S G I P E B X Act Out Msg : Type}
variable (R : RootReadout S G I P E) {r : PreviewRound S E B X Act}
variable (L : Engine r Msg)

/-- Strict numeric seeds in Closed use only the positive direction. -/
def Seed := ∀ a b k t, 0 < k → historicalBetter R a b →
  L.judge (L.numeral (k * Ostar R a + t)) (L.numeral (k * Ostar R b + t))

/-- No action/action order or numeric ranking in these definitions. -/
def OpenLeft := ∀ (m : Act) (w : Form Act),
  L.judge (L.numeral (L.readout (L.predict m))) (signal L w) →
  L.judge (L.predict m) (signal L w)

def OpenRight := ∀ (m : Act) (w : Form Act),
  L.judge (signal L w) (L.numeral (L.readout (L.predict m))) →
  L.judge (signal L w) (L.predict m)

theorem open_value (m : Act) :
    signal L (.calc (rows r m) 0) = L.numeral (L.readout (L.predict m)) := by
  have e : L.readout (L.predict m) = r.meter.v (rows r m) + 0 :=
    (decoded L (.ask m)).trans (conserved r (.openQuery m))
  rw [e]; rfl

/-- All steps other than opening a query are judgment-neutral for any Engine. -/
theorem calc_same {u v : Form Act} (s : Step r u v)
    (h : ∀ m, u ≠ .ask m) : signal L u = signal L v := by
  have e := conserved r s
  cases s with
  | openQuery m => exact (h m rfl).elim
  | post => exact congrArg L.numeral e
  | finish => exact congrArg L.numeral e

theorem calibrated_seed (cal : Calibrated R (test L)) : Seed R L :=
  fun a b k t hk h => (cal a b k t hk).mpr h

theorem closure_iff :
    Closed R r (test L) ↔ Seed R L ∧ OpenLeft L ∧ OpenRight L := by
  constructor
  · intro c
    refine ⟨c.seed,?_,?_⟩
    · intro m w h
      apply c.left _ _ w (.openQuery m)
      unfold test
      rwa [open_value]
    · intro m w h
      apply c.right _ _ w (.openQuery m)
      unfold test
      rwa [open_value]
  · rintro ⟨seed,left,right⟩
    refine ⟨seed,?_,?_⟩
    · intro u v w s p
      by_cases h : ∃ m, u = .ask m
      · obtain ⟨m,rfl⟩ := h
        cases s
        unfold test at p
        rw [open_value] at p
        exact left m w p
      · unfold test
        rw [calc_same L s (fun m e => h ⟨m,e⟩)]
        exact p
    · intro u v w s p
      by_cases h : ∃ m, u = .ask m
      · obtain ⟨m,rfl⟩ := h
        cases s
        unfold test at p
        rw [open_value] at p
        exact right m w p
      · unfold test
        rw [calc_same L s (fun m e => h ⟨m,e⟩)]
        exact p

/- The updated predicate is invariant under arbitrary replacement of
advance relations. This is an audit of the definition, not a rule for agents. -/
variable {M : PurposeStructure.Model S Act Out}
def change (gs : G → AdvancePurpose M) (f : G → S → Act → Act → Prop)
    (p : G) : AdvancePurpose M := { gs p with advances := f p }

theorem update_invariant (gs : G → AdvancePurpose M) (read : S → Out) (x : S)
    (star : G) (f : G → S → Act → Act → Prop) :
    Updated R (change gs f) read x star ↔ Updated R gs read x star := by
  constructor <;> intro h <;> exact ⟨h.adopted,h.sole,h.token⟩

theorem erase_keeps_compliance (g : AdvancePurpose M) (x : S)
    (h : Conforms g x) :
    Conforms {g with advances := fun _ _ _ => False} x := by
  intro a sel
  exact ⟨(h a sel).1,(h a sel).2.1,fun ⟨_,_,e⟩ => e⟩

section Window
open WholeWindow
/-- The package's whole-window model computes the correct amount, even
though its judgment also consults the distribution. -/
def engine (W : Meter) : Engine (Example.preview W) (Law Rat) where
  predict := forecastLaw
  numeral := point
  readout d := mean d id
  judge := ahead
  decode z := pointE z id
  model _ := W
  contribution _ C := due C 0 1
  faithful := fun m => lawful (Example.preview W) m
  answer m := by
    exact (law_mean m).trans ((Example.measured W m).symm.trans (forecast (Example.preview W) m W (lawful _ _)).symm)

theorem engine_cal (W : Meter) : Calibrated Example.src (test (engine W)) := by
  intro a b k t hk
  change ahead (point _) (point _) ↔ _
  rw [at_certainty]
  exact (sound Example.src (Example.preview W) (.fact a b k t hk)).symm

theorem missing_left (W : Meter) : ¬ OpenLeft (engine W) := by
  intro h
  apply crossing.1
  apply h false (.ask true)
  change ahead (point (mean (forecastLaw false) id)) (forecastLaw true)
  rw [law_mean]
  constructor
  · rw [law_mean,pointE]
    decide +kernel
  · intro t
    unfold tailMass forecastLaw
    rw [pushE,pointE]
    have a : (fun z => if t ≤ Example.full true z then (1:Rat) else 0) =
        (fun _ : Bool => if t ≤ 9 then (1:Rat) else 0) := by funext z; rfl
    rw [a,fixed]
    have e : 9 ≤ Example.q false := by decide +kernel
    split <;> split <;> grind

theorem no_closed (W : Meter) :
    Updated Example.src family readCut 0 () ∧ Conforms purpose 0 ∧
    (∀ m, agency.present 0 m ↔ (Example.preview W).represented m) ∧
    direct (engine W) family 0 () ∧ Calibrated Example.src (test (engine W)) ∧
    ¬ Closed Example.src (Example.preview W) (test (engine W)) ∧
    ¬ ExtendsToRules Example.src (Example.preview W) (purpose.advances 0) := by
  refine ⟨update,conforms,fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,engine_cal W,
    fun h => missing_left W ((closure_iff _ _).mp h).2.1,?_⟩
  rw [extension_iff _ _ Example.open_cut]
  intro h
  apply crossing.1
  apply h false true trivial trivial
  rw [Example.measured,Example.measured]
  decide +kernel
end Window

section Probes
/-- We need transitivity only when the middle input is a numeral. -/
def ThroughNumber := ∀ m n t, L.judge (L.predict m) (L.numeral t) →
  L.judge (L.numeral t) (L.predict n) → L.judge (L.predict m) (L.predict n)

theorem through_score (v : Msg → Rat)
    (scored : ∀ a b, L.judge a b ↔ v b < v a) : ThroughNumber L := by
  intro m n t a b
  rw [scored] at a b ⊢
  grind only

/-- A closed evaluator passes scalar comparisons strictly outside its
own reading. No transitivity is used. -/
theorem closed_probes (op : OpenCut R) (h : Closed R r (test L)) (m : Act) (t : Rat) :
    (t < L.readout (L.predict m) → L.judge (L.predict m) (L.numeral t)) ∧
    (L.readout (L.predict m) < t → L.judge (L.numeral t) (L.predict m)) := by
  obtain ⟨seed,left,right⟩ := (closure_iff R L).mp h
  have num (a b : Rat) (lt : b < a) : L.judge (L.numeral a) (L.numeral b) := by
    obtain ⟨u,v,k,s,hk,ha,hb⟩ := coordinates R op a b
    rw [ha,hb] at lt ⊢
    exact seed u v k s hk ((sound R r (.fact u v k s hk)).mpr lt)
  exact ⟨fun lt => left m (.num t) (num _ _ lt),fun lt => right m (.num t) (num _ _ lt)⟩

variable (goals : G → AdvancePurpose M) (x : S) (star : G)

/-- Ex post diagnostic. No calibration, closure, score, or extra hypothesis
on how forecasts are compared with scalar probes. -/
theorem cannot_straddle (d : direct L goals x star)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (m : Act) (hm : M.present x m) (t : Rat) :
    ¬ L.judge (L.predict m) (L.numeral t) ∨
    ¬ L.judge (L.numeral t) (L.predict c) ∨ ¬ ThroughNumber L := by
  obtain ⟨hc,_,no⟩ := dom c sel
  apply Classical.byContradiction
  intro neg
  have a := Classical.byContradiction (fun h => neg (.inl h))
  have b := Classical.byContradiction (fun h => neg (.inr (.inl h)))
  have link := Classical.byContradiction (fun h => neg (.inr (.inr h)))
  exact no ⟨m,hm,(d m c hm hc).mpr (link m c t a b)⟩

/-- One scalar cut per tested pair suffices. delta is a tolerance in
physical units. It need not be a uniform error of a hidden utility score. -/
theorem gap_probe (d : direct L goals x star) (through : ThroughNumber L)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (m : Act) (hm : M.present x m) (delta t : Rat)
    (lo : L.readout (L.predict c) + delta < t)
    (hi : t < L.readout (L.predict m) - delta) :
    (t < L.readout (L.predict m) - delta ∧ ¬ L.judge (L.predict m) (L.numeral t)) ∨
    (L.readout (L.predict c) + delta < t ∧ ¬ L.judge (L.numeral t) (L.predict c)) := by
  rcases cannot_straddle L goals x star d dom c sel m hm t with h|h|h
  · exact .inl ⟨hi,h⟩
  · exact .inr ⟨lo,h⟩
  · exact (h through).elim

/-- Conditional stability, with explicit one-sided test tolerances.
No assumption that the two scores of a tied pair are identical. -/
theorem loss_bound (d : direct L goals x star) (through : ThroughNumber L)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (up down : Act → Rat)
    (hi : ∀ m, M.present x m → ∀ t, t < L.readout (L.predict m) - down m →
      L.judge (L.predict m) (L.numeral t))
    (lo : ∀ m, M.present x m → ∀ t, L.readout (L.predict m) + up m < t →
      L.judge (L.numeral t) (L.predict m))
    (m : Act) (hm : M.present x m) :
    eventReport r m - eventReport r c ≤ down m + up c := by
  have mc : L.readout (L.predict c) = eventReport r c := decoded L (.ask c)
  have mm : L.readout (L.predict m) = eventReport r m := decoded L (.ask m)
  apply Classical.byContradiction
  intro bad
  let t := ((eventReport r c + up c) + (eventReport r m - down m)) / 2
  have a := hi m hm t (by unfold t; grind)
  have b := lo c (dom c sel).1 t (by unfold t; grind)
  rcases cannot_straddle L goals x star d dom c sel m hm t with h|h|h
  · exact h a
  · exact h b
  · exact h through

theorem minimum_by_probes (d : direct L goals x star) (through : ThroughNumber L)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (probes : ∀ m, M.present x m → ∀ t,
      (t < L.readout (L.predict m) → L.judge (L.predict m) (L.numeral t)) ∧
      (L.readout (L.predict m) < t → L.judge (L.numeral t) (L.predict m))) :
    ∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m := by
  intro m hm
  have b := loss_bound L goals x star d through dom c sel (fun _ => 0) (fun _ => 0)
    (fun i h t l => (probes i h t).1 (by grind))
    (fun i h t l => (probes i h t).2 (by grind)) m hm
  apply Classical.byContradiction
  intro bad
  have := (physical_advance_iff R r m c).mpr (by grind only)
  grind only
end Probes

section Witness
open WholeWindow
theorem transitive_engine (W : Meter) : ThroughNumber (engine W) := by
  intro m n t h k
  change ahead (forecastLaw m) (point t) at h
  change ahead (point t) (forecastLaw n) at k
  change ahead (forecastLaw m) (forecastLaw n)
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := k
  exact ⟨by grind only,fun s => by have := d s; have := b s; grind only⟩

theorem missing_right (W : Meter) : ¬ OpenRight (engine W) := by
  intro h
  have bad : ahead (point 12) (forecastLaw false) := by
    apply h false (.num 12)
    change ahead (point 12) (point (mean (forecastLaw false) id))
    rw [law_mean,at_certainty]
    decide +kernel
  have z := bad.2 15
  revert z
  decide +kernel

/-- Exact numerical input at the failed substitution; neither a scope
mismatch nor non-transitivity explains the missing strict judgment. -/
theorem benchmark (W : Meter) :
    ThroughNumber (engine W) ∧
    (engine W).readout ((engine W).predict false) = 21/2 ∧
    (engine W).readout ((engine W).predict true) = 9 ∧
    (engine W).judge ((engine W).numeral (21/2)) ((engine W).numeral 10) ∧
    ¬ (engine W).judge ((engine W).predict false) ((engine W).numeral 10) ∧
    (engine W).judge ((engine W).numeral 10) ((engine W).predict true) := by
  refine ⟨transitive_engine W,law_mean false,law_mean true,?_,?_,?_⟩
  · exact (at_certainty _ _).mpr (by decide +kernel)
  · intro h
    have z := (show ahead (forecastLaw false) (point 10) from h).2 10
    revert z
    decide +kernel
  · change ahead (point 10) (forecastLaw true)
    constructor
    · rw [law_mean,pointE]
      decide +kernel
    · intro t
      unfold tailMass forecastLaw
      rw [pushE,pointE]
      have a : (fun z => if t ≤ Example.full true z then (1:Rat) else 0) =
          (fun _ : Bool => if t ≤ 9 then (1:Rat) else 0) := by funext z; rfl
      rw [a,fixed]
      split <;> split <;> grind

end Witness
end
end ATI.Reconstruction.HistoricalReversal.Process.QueryBridge
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.open_value
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.calc_same
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.calibrated_seed
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.closure_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.update_invariant
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.erase_keeps_compliance
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.engine_cal
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.missing_left
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.no_closed
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.through_score
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.closed_probes
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.cannot_straddle
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.gap_probe
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.loss_bound
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.minimum_by_probes
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.transitive_engine
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.missing_right
#print axioms ATI.Reconstruction.HistoricalReversal.Process.QueryBridge.benchmark
