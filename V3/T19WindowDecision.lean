import V3.T19WindowReading
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowProof
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)

variable (gs : G → AdvancePurpose M) (read : S → Out) (star : G)

/-- The D24 role is explicit. The input is the D10 quantity in each case,
    and the operator is arbitrary subject to just the L-MC tests.
    No comparison, winner, or maximality requirement occurs in this equation. -/
def Reads (T : Instruments r) (flags : Flags E Act) (v : Act → Rat) :=
  ∀ a, M.present x a → v a = evaluate r T (d10 r flags) a

/-- The selection result for Q itself requires no success assumption,
    common prefix, numerical full amount, or horizon coincidence. -/
theorem prior_exclusion {T : Instruments r} {flags : Flags E Act} {v : Act → Rat}
    (numeric : Value.Represents (gs star) x v)
    (role : Reads (M := M) x r T flags v)
    {m c : Act} (hm : M.present x m) (hc : M.present x c)
    (better : prior r flags c < prior r flags m) :
    ¬ Permits (gs star) x c := by
  intro permit
  have le := ((Value.permits_iff numeric c).mp permit).2.2 m hm
  rw [role m hm, role c hc, prior_unique, prior_unique] at le
  grind only

theorem d24_selection {T : Instruments r} {flags : Flags E Act} {v : Act → Rat}
    (numeric : Value.Represents (gs star) x v)
    (role : Reads (M := M) x r T flags v)
    (dom : AdvanceDefinition.Conforms (gs star) x) {c : Act} (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (prior r flags) c := by
  have hc := dom c sel
  refine ⟨hc.1,?_⟩
  intro m hm
  exact Classical.byContradiction (fun n =>
    prior_exclusion x r gs star numeric role hm hc.1 (by grind only) hc)

/-- For closed developments the only unknown between v and the negative
    decision balance is one additive origin. -/
theorem conversion {T : Instruments r} {v : Act → Rat}
    (role : Reads (M := M) x r T resolved v)
    (b : Rat) (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = b)
    {a : Act} (ha : M.present x a) :
    v a = b + mean (Joint.startLaw r) (rootRemaining R) - forecastRemaining R r a := by
  rw [role a ha,forward,base a ha]
  have h := ascent_eq R r a
  unfold ascent at h
  grind only

/-- The numerical scale on this particular menu, before any D7 command. -/
theorem numerical_order {T : Instruments r} {v : Act → Rat}
    (numeric : Value.Represents (gs star) x v)
    (role : Reads (M := M) x r T resolved v)
    (b : Rat) (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = b)
    (a c : Act) (ha : M.present x a) (hc : M.present x c) :
    (gs star).advances x a c ↔ eventReport r c < eventReport r a := by
  rw [numeric a c ha hc,role a ha,role c hc,forward,forward,base a ha,base c hc]
  grind only

/-- The actual numerical table now passes the blend test, even on menus
    with no strict pair. Only blocks to the frontier are needed for differences. -/
theorem instrument_blend {T : Instruments r} {v : Act → Rat}
    (role : Reads (M := M) x r T resolved v)
    (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = w.past)
    (measure : Measured (M := M) x r w) {K : Nat} (cover : w.b (M.present x) ≤ K)
    (W : Meter) : Blend.Test W (M.present x) (w.q K) v := by
  apply Blend.affine_test
  have value (m : Act) (hm : M.present x m) : w.q (w.B (M.present x)) m = v m := by
    rw [total_eq x r w measure hm (base m hm),role m hm,closed_total]
  by_cases all : ∃ m, M.present x m
  · obtain ⟨m,hm⟩ := all
    refine ⟨1,v m - w.q K m,by decide,?_⟩
    intro a ha
    have e := w.windowDiff (M.present x) cover (w.b_le_B (M.present x)) ha hm
    rw [value a ha,value m hm] at e
    rw [Rat.one_mul]
    grind only
  · exact ⟨1,0,by decide,fun a ha => (all ⟨a,ha⟩).elim⟩

/-- Consequences for every audited log on the same measured window.
    The actual judgment is supplied here by the previously proved strong goal. -/
theorem audit_consequences
    (ad : AdoptedJoint R gs read x star)
    (goal : BoundEquivalenceGoal R r gs read x star)
    (measure : Measured (M := M) x r w)
    {H : Nat} (cover : w.b (M.present x) ≤ H) {L : List (Entry Act)} (audit : Audit w H L)
    (inside : ∀ e ∈ L, e.answer ≠ none → M.present x e.a ∧ M.present x e.b) :
    Effective ((gs star).advances x) L ∧ WindowChoice.Revision R x star r gs L := by
  have cmp := (adopted_equivalence_iff R r gs read x star ad).mp goal
  constructor
  · apply (effective_iff cover cover audit inside).mpr
    intro a b ha hb _ ne
    rw [cmp a b ha hb,cmp b a hb ha]
    have e := window_diff R x r w measure cover ha hb
    rw [ascent_eq,ascent_eq] at e
    grind only
  · unfold WindowChoice.Revision Fidelity.audited
    apply Fidelity.cost.mpr
    rintro c hc ⟨a,ha,earlier⟩ live
    have lt := ((WindowChoice.seen_iff x r w H L (aligned x r w measure)
      cover audit ha hc).mp earlier).2
    exact (live ⟨a,ha,(cmp a c ha hc).mpr lt⟩).elim

/-- Main result relative to the explicit D24 use of the estimated quantity.
    No assumption of a comparison history, a selection algorithm, complete
    graph, survivor tie, nonnegative balance, or special numerical winner. -/
theorem t19_window {T : Instruments r} {v : Act → Rat}
    (ad : AdoptedJoint R gs read x star)
    (numeric : Value.Represents (gs star) x v)
    (role : Reads (M := M) x r T resolved v)
    (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = w.past)
    (measure : Measured (M := M) x r w)
    (dom : AdvanceDefinition.Conforms (gs star) x) {c : Act} (sel : M.selected x c) :
    R.N.ought R.x (jointContent R) ∧
    BoundEquivalenceGoal R r gs read x star ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    (∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c) ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    (∀ H, w.b (M.present x) ≤ H → ∀ L : List (Entry Act), Audit w H L →
      (∀ e ∈ L, e.answer ≠ none → M.present x e.a ∧ M.present x e.b) →
      Effective ((gs star).advances x) L ∧ WindowChoice.Revision R x star r gs L) := by
  have cmp := numerical_order x r gs star numeric role w.past base
  have goal := (adopted_equivalence_iff R r gs read x star ad).mpr cmp
  have hv := ((Value.conforms_iff numeric).mp dom).2 c sel
  have hc := hv.1
  have least (m : Act) (hm : M.present x m) : forecastRemaining R r c ≤ forecastRemaining R r m := by
    have le := hv.2 m hm
    rw [conversion R x r role w.past base hm,conversion R x r role w.past base hc] at le
    grind only
  refine ⟨Identity.source R,goal,d24_selection x r gs star numeric role dom sel,
    ⟨hc,?_⟩,?_,least,fun _ h _ a i => audit_consequences R x r w gs read star ad goal measure h a i⟩
  · intro m hm
    rw [← closed_total r T m,← closed_total r T c,← role m hm,← role c hc]
    exact hv.2 m hm
  · intro K cover
    refine ⟨hc,?_⟩
    intro m hm
    have l := least m hm
    have e := window_diff R x r w measure cover hm hc
    unfold ascent at e
    grind only

end
end ATI.Reconstruction.HistoricalReversal.Process.WindowProof
