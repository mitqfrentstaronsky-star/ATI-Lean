import V3.T19Subdivision
namespace ATI.Reconstruction.HistoricalReversal.Process.Subdivision
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)
open WindowProof

/-- Presentation of forecasts. Equality is tested on masses of observable
    values. No restriction on the decomposition, identity of events, scoring
    operator, or selected action. -/
def ModelLaw (display : Out → Table) (flags : Flags E Act) : Prop :=
  ∀ m, M.present x m →
    Joint.sameLaw (display (M.predicts x m)) (Joint.table (records r m) (d10 r flags m))

/-- Compute the estimate, rather than imposing it on the value table.
    The only numerical calibration concerns the original factual segment. -/
theorem derived_reading {V : Reader} {display : Out → Table}
    {flags : Flags E Act} {i j : S}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (nz : delta R i j ≠ 0) (one : Anchor R V i j)
    (matchLaw : ModelLaw (M := M) x r display flags)
    (localTests : ∀ m, M.present x m → Check V (delta R i j) (display (M.predicts x m)))
    (T : Instruments r) :
    Reads (M := M) x r T flags (fun m => V (display (M.predicts x m))) := by
  intro m hm
  change V (display (M.predicts x m)) = _
  rw [value nz ((anchor_iff R ok V i j).mp one) (localTests m hm),eval_eq]
  have e := r.meter.invariant _ _ (matchLaw m hm)
  rw [lmc,lmc] at e
  exact e

/-- D7 for the purpose's actual value on the actual predictions. An
    arbitrary table reader may depend on risk or truncate. Only the local
    tests and the original segment eliminate those possibilities here. -/
theorem normative_direction_necessary
    {V : Reader} {display : Out → Table} {flags : Flags E Act} {i j : S}
    {p : AdvancePurpose M}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (nz : delta R i j ≠ 0) (one : Anchor R V i j)
    (matchLaw : ModelLaw (M := M) x r display flags)
    (localTests : ∀ m, M.present x m → Check V (delta R i j) (display (M.predicts x m)))
    (actual : Value.Represents p x (fun m => V (display (M.predicts x m))))
    {m c : Act} (hm : M.present x m) (hc : M.present x c)
    (better : prior r flags c < prior r flags m) :
    ¬ Permits p x c := by
  have role := derived_reading R x r ok nz one matchLaw localTests
    (fun a => Indicator.standard (records r a).rows)
  intro permit
  have le := ((Value.permits_iff actual c).mp permit).2.2 m hm
  rw [role m hm,role c hc,prior_unique,prior_unique] at le
  grind only

/-- One bad command forces a failure on one of the two inputs, even if
    comparison logs are incomplete. -/
theorem locate_failure
    {V : Reader} {display : Out → Table} {flags : Flags E Act} {i j : S}
    {p : AdvancePurpose M}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (nz : delta R i j ≠ 0) (one : Anchor R V i j)
    (matchLaw : ModelLaw (M := M) x r display flags)
    (actual : Value.Represents p x (fun m => V (display (M.predicts x m))))
    (dom : AdvanceDefinition.Conforms p x)
    {m c : Act} (hm : M.present x m) (sel : M.selected x c)
    (better : prior r flags c < prior r flags m) :
    ¬ Check V (delta R i j) (display (M.predicts x c)) ∨
    ¬ Check V (delta R i j) (display (M.predicts x m)) := by
  have eq (a : Act) (ha : M.present x a)
      (h : Check V (delta R i j) (display (M.predicts x a))) :
      V (display (M.predicts x a)) = prior r flags a := by
    let T : Instruments r := fun b => Indicator.standard (records r b).rows
    rw [value nz ((anchor_iff R ok V i j).mp one) h, ← prior_unique r T flags a,eval_eq]
    have e := r.meter.invariant _ _ (matchLaw a ha)
    rw [lmc,lmc] at e
    exact e
  have top := ((Value.conforms_iff actual).mp dom).2 c sel
  have le := top.2 m hm
  by_cases left : Check V (delta R i j) (display (M.predicts x c))
  · right
    intro right
    change V (display (M.predicts x m)) ≤ V (display (M.predicts x c)) at le
    rw [eq c top.1 left,eq m hm right] at le
    grind only
  · exact Or.inl left

variable (gs : G → AdvancePurpose M) (read : S → Out) (star : G)
variable (calls : S → G → G → Prop)

/-- In particular the richer update and settlement record can be
    constructed from the order. No assumption on what competitors survive. -/
theorem governance_from_order
    (ok : ¬ RootAuthority.Der R (fun _ => False)) (op : OpenCut R)
    (up : Self.Updated R gs read x star) (scope : SamePreviewDomain (M := M) x r)
    (goal : BoundEquivalenceGoal R r gs read x star)
    (dom : AdvanceDefinition.Conforms (gs star) x) :
    Governance.Conforms R calls x star r gs read := by
  have e := (adopted_equivalence_iff R r gs read x star up.adopted).mp goal
  have u : Governance.Updated R calls x star r gs read := by
    refine ⟨up,scope,?_⟩
    intro a b ha hb d
    refine ⟨star,?_⟩
    exact (Permission.direction R r op a b).mpr ((e a b ha hb).mp d)
      _ (RootAuthority.at_root R calls x r up.adopted.1)
  apply (Governance.stop_iff R calls x star r gs read ok op u dom).mpr
  intro a b ha hb
  have h : ¬ eventReport r a < eventReport r b :=
    fun lt => ha.2 ⟨b,hb.1,(e b a hb.1 ha.1).mpr lt⟩
  have k : ¬ eventReport r b < eventReport r a :=
    fun lt => hb.2 ⟨a,ha.1,(e a b ha.1 hb.1).mpr lt⟩
  grind only

/-- Integrated version. The stronger governance conclusions use an open cut
    and matching menus. The exclusion theorem above does not require either. -/
theorem t19_local
    {V : Reader} {display : Out → Table} {i j : S}
    (ok : ¬ RootAuthority.Der R (fun _ => False))
    (nz : delta R i j ≠ 0) (one : Anchor R V i j)
    (matchLaw : ModelLaw (M := M) x r display resolved)
    (localTests : ∀ m, M.present x m → Check V (delta R i j) (display (M.predicts x m)))
    (actual : Value.Represents (gs star) x (fun m => V (display (M.predicts x m))))
    (up : Self.Updated R gs read x star) (scope : SamePreviewDomain (M := M) x r)
    (base : ∀ a, M.present x a → mean (records r a) (fun C => Q C r.start) = w.past)
    (measure : Measured (M := M) x r w)
    (dom : AdvanceDefinition.Conforms (gs star) x) {c : Act} (sel : M.selected x c) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    BoundEquivalenceGoal R r gs read x star ∧
    Governance.Conforms R calls x star r gs read ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    (∀ K, w.b (M.present x) ≤ K → GeneralChoice.Top (M.present x) (w.q K) c) ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    (∀ K, w.b (M.present x) ≤ K → ∀ W, Blend.Test W (M.present x) (w.q K)
       (fun m => V (display (M.predicts x m)))) ∧
    (∀ H, w.b (M.present x) ≤ H → ∀ L : List (Entry Act), Audit w H L →
      (∀ e ∈ L, e.answer ≠ none → M.present x e.a ∧ M.present x e.b) →
      Effective ((gs star).advances x) L ∧ WindowChoice.Revision R x star r gs L) := by
  have op : OpenCut R := by
    apply Classical.byContradiction
    intro no
    apply nz
    have all (s : S) : rootRemaining R s = 0 :=
      (joint_zero R s).mp (Classical.byContradiction (fun n => no ⟨s,n⟩))
    unfold delta
    rw [all,all]
    grind only
  have role := derived_reading R x r ok nz one matchLaw localTests
    (fun a => Indicator.standard (records r a).rows)
  obtain ⟨_,goal,q,t,k,l,logs⟩ :=
    t19_window R x r w gs read star up.adopted actual role base measure dom sel
  exact ⟨(Self.self_application R gs read x star up).2.2.2.1,goal,
    governance_from_order R x r gs read star calls ok op up scope goal dom,q,t,k,l,
    fun _ h W => instrument_blend x r w role base measure h W,logs⟩

end
end ATI.Reconstruction.HistoricalReversal.Process.Subdivision
