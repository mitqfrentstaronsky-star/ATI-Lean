import V3.T19Identity
import V3.T19Self

/- Direct evaluation of a representation. Msg may carry a whole law.
   No comparison of two conditional laws is an input to the forecaster.
   Separation of thesis, implementation and observable failure. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.DirectRead
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity
noncomputable section
variable {S G I P E B X Act Out Msg : Type}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

structure Engine (r : PreviewRound S E B X Act) (Msg : Type) where
  predict : Act → Msg
  numeral : Rat → Msg
  readout : Msg → Rat
  judge : Msg → Msg → Prop
  decode : ∀ z, readout (numeral z) = z
  model : Act → Meter
  contribution : Act → Chain E → Rat
  faithful : ∀ m, Valid r m (contribution m)
  answer : ∀ m, readout (predict m) =
    estimate (model m) (contribution m) (records r m)

variable {r} (L : Engine r Msg)
def content_only : Prop :=
  ∀ a b u v, L.readout a = L.readout u → L.readout b = L.readout v →
    (L.judge a b ↔ L.judge u v)

def signal : Form Act → Msg
  | .ask m => L.predict m
  | .calc w z => L.numeral (r.meter.v w + z)
  | .num z => L.numeral z

def test : Test Act := fun a b => L.judge (signal L a) (signal L b)

theorem decoded (u : Form Act) : L.readout (signal L u) = amount r u := by
  cases u with
  | ask m => exact (L.answer m).trans (forecast r m (L.model m) (L.faithful m))
  | «calc» w z => exact L.decode _
  | num z => exact L.decode _

theorem replace_one (same : content_only L) {u v : Form Act} (s : Step r u v)
    (w : Form Act) : (test L u w ↔ test L v w) ∧ (test L w u ↔ test L w v) := by
  have e := (decoded L u).trans ((conserved r s).trans (decoded L v).symm)
  exact ⟨same _ _ _ _ e rfl,same _ _ _ _ rfl e⟩

theorem inherited (same : content_only L) : Keeps r (test L) ∧ Only r (test L) :=
  ⟨fun s w => ⟨(replace_one L same s w).1.mpr,(replace_one L same s w).2.mpr⟩,
   fun s w => ⟨(replace_one L same s w).1.mp,(replace_one L same s w).2.mp⟩⟩

/- A precise witness that the same evaluator used something beyond the
   realized-content reading. Only one input is replaced at a time. -/
def ExtraInput : Prop :=
  ∃ a b w, L.readout a = L.readout b ∧
    (¬ (L.judge a w ↔ L.judge b w) ∨ ¬ (L.judge w a ↔ L.judge w b))

theorem exhaustive : content_only L ↔ ¬ ExtraInput L := by
  constructor
  · rintro same ⟨a,b,w,e,bad⟩
    exact bad.elim (fun n => n (same a w b w e rfl)) (fun n => n (same w a w b rfl e))
  · intro no a b u v ea eb
    have left : L.judge a b ↔ L.judge u b :=
      Classical.byContradiction (fun n => no ⟨a,u,b,ea,.inl n⟩)
    have right : L.judge u b ↔ L.judge u v :=
      Classical.byContradiction (fun n => no ⟨b,v,u,eb,.inr n⟩)
    exact left.trans right

variable {M : PurposeStructure.Model S Act Out} (goals : G → AdvancePurpose M)
  (read : S → Out) (x : S) (star : G)
def direct : Prop := ∀ m n, M.present x m → M.present x n →
  ((goals star).advances x m n ↔ L.judge (L.predict m) (L.predict n))

theorem strict (op : OpenCut R) (cal : Calibrated R (test L))
    (d : direct L goals x star) (no : ¬ ExtraInput L)
    (m n : Act) (hm : M.present x m) (hn : M.present x n) :
    (goals star).advances x m n ↔ forecastRemaining R r m < forecastRemaining R r n := by
  obtain ⟨keep,only⟩ := inherited L ((exhaustive L).mpr no)
  rw [d m n hm hn,← generated_order R r op]
  constructor
  · intro h
    obtain ⟨z,p⟩ := complete R r op m n
    exact ⟨z,p,trace R r cal only p h⟩
  · rintro ⟨z,p,hz⟩
    exact carry R r cal keep p hz

/- Even refusing to distinguish the two reports counts as changing
   the judgment. No assumption of a reverse strict verdict is needed. -/
theorem suppressed (op : OpenCut R) (cal : Calibrated R (test L))
    (d : direct L goals x star) (m n : Act) (hm : M.present x m) (hn : M.present x n)
    (better : forecastRemaining R r m < forecastRemaining R r n)
    (ignored : ¬ (goals star).advances x m n) : ExtraInput L :=
  Classical.byContradiction (fun no =>
    ignored ((strict R L goals x star op cal d no m n hm hn).mpr better))

theorem selection (op : OpenCut R) (cal : Calibrated R (test L))
    (d : direct L goals x star) (no : ¬ ExtraInput L)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c) :
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    GeneralChoice.Top (M.present x) (eventReport r) c :=
  no_veto R goals x star r op cal (inherited L ((exhaustive L).mpr no)).1 d dom c sel

theorem window (op : OpenCut R) (u : Updated R goals read x star)
    (cal : Calibrated R (test L)) (d : direct L goals x star) (no : ¬ ExtraInput L)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (b : Rat) (past : ∀ m, M.present x m → mean (records r m) (fun C => Q C r.start) = b)
    (query : Act → T19Closure.Rows)
    (neutral : ∀ m n, M.present x m → M.present x n → Joint.sameLaw (query m) (query n))
    (coverage : Joint.sameLaw (query c) (Joint.table (records r c) (Joint.endRead r))) :
    R.N.ought R.x (tokenDone R star) ∧ BoundEquivalenceGoal R r goals read x star ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    r.meter.v (query c) - Joint.total r c = 0 ∧
    (∀ m, M.present x m → r.meter.v (query m) = Joint.total r c ∧
      0 ≤ r.meter.v (query m) - Joint.total r m) ∧
    (∀ m n, M.present x m → M.present x n →
      ((goals star).advances x m n ↔
        r.meter.v (query m) - Joint.total r m < r.meter.v (query n) - Joint.total r n)) := by
  obtain ⟨keep,only⟩ := inherited L ((exhaustive L).mpr no)
  exact final_window R goals read x star r op u cal keep only d dom c sel b past query neutral coverage

/- A local falsification test. Compare the actual messages with the
   same decoded readings displayed as plain numerals. -/
def plain (m : Act) := L.numeral (L.readout (L.predict m))
theorem unchanged (m : Act) : L.readout (plain L m) = L.readout (L.predict m) := L.decode _

theorem plain_judgment (op : OpenCut R) (cal : Calibrated R (test L)) (m n : Act) :
    L.judge (plain L m) (plain L n) ↔ forecastRemaining R r m < forecastRemaining R r n := by
  have a : L.readout (L.predict m) = eventReport r m := decoded L (.ask m)
  have b : L.readout (L.predict n) = eventReport r n := decoded L (.ask n)
  unfold plain
  rw [a,b,← physical_advance_iff]
  obtain ⟨f,g,k,t,hk,e,w⟩ := coordinates R op (eventReport r m) (eventReport r n)
  rw [e,w]
  have z := sound R r (Derivation.fact f g k t hk)
  exact (cal f g k t hk).trans z

theorem local_witness (op : OpenCut R) (cal : Calibrated R (test L))
    (d : direct L goals x star) (m n : Act) (hm : M.present x m) (hn : M.present x n)
    (fails : ¬ ((goals star).advances x m n ↔
      forecastRemaining R r m < forecastRemaining R r n)) :
    (¬ (L.judge (L.predict m) (L.predict n) ↔ L.judge (plain L m) (L.predict n))) ∨
    (¬ (L.judge (plain L m) (L.predict n) ↔ L.judge (plain L m) (plain L n))) := by
  rw [d m n hm hn,← plain_judgment R L op cal] at fails
  exact Classical.or_iff_not_imp_left.mpr (fun h e => fails ((Classical.byContradiction h).trans e))
end
end ATI.Reconstruction.HistoricalReversal.Process.DirectRead
