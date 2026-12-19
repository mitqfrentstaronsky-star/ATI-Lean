import T19PStarProcess
import T19OutcomeBridge
import T19ComparisonPaths

/-!
输入 f 保留原始预测。原始行上的 status 可以属于局部任务，它不参与 P* 的物理读数。
P* 的表直接由原概率与窗口内的事件量构成。forRoot 只在复用一般 D10 接口时使用。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical
noncomputable section
variable {S G E A O : Type} {M : PurposeStructure.Model S A O}
variable (D : Data S G E) (f : A → Law (Row E))

/-- 在同一实际窗口中做分解。part 可以标记失败活动所涉的事件。
    只对已在窗口内的事件分组。局部 Q 为零时，对应的 M 仍是总量的一部分。 -/
theorem failure_inside (b : Row E) (k : Nat) (part : E → Bool) (bad : b.status = .failed) :
    let es := through D k b
    let C := NoTruncationTrace.ratCarrier
    ATI.Quantity.Q C D.weight b.status (es.filter part) = 0 ∧
    massAt D k b = ATI.Magnitude.total C D.weight (es.filter part) +
      ATI.Magnitude.total C D.weight (es.filter fun e => !(part e)) ∧ es.Nodup := by
  dsimp only
  rw [bad]
  exact ⟨rfl,StarProcess.split_events _ _ _ _,(no_double_count D b).filter _⟩

/-- 不给局部标签赋予根目的的含义。 -/
def sheetAt (k : Nat) (m : A) := Joint.table (f m) (massAt D k)
def value (V : ATI.FourScore.Reader) (k : Nat) := readTable V (sheetAt D f k)

/-- 在有限过程解释下逐行对 D10 求值。允许不同预测行有不同的后续前沿。
    本轮只用共同切口 k，对齐窗口的条件在 process_sheet 里明确写出。 -/
def d10At (base : Nat) (ends : Row E → List Nat) (k : Nat) (b : Row E) :=
  ATI.TargetHistory.Q NoTruncationTrace.ratCarrier D.weight
    (StarProcess.process base (ends b)) () (through D (min k (ATI.WindowOnly.lastOf base (ends b))) b)

theorem process_sheet (base : Nat) (ends : Row E → List Nat) (k : Nat) (m : A)
    (inside : ∀ z ∈ (f m).rows, k ≤ ATI.WindowOnly.lastOf base (ends z.1)) :
    Joint.table (f m) (d10At D base ends k) = sheetAt D f k m := by
  apply List.map_congr_left
  intro z hz
  simp only [d10At, Nat.min_eq_left (inside z hz),StarProcess.full,massAt]

/-- 下面是同一物理行的根目的视图，供已有通用 D10 证明使用。 -/
def forRoot (b : Row E) : Row E := ⟨b.events,b.unique,.succeeded⟩
def projected (m : A) := push (f m) forRoot

theorem tag_justified (b : Row E) (base : Nat) (ends : List Nat) :
    (forRoot b).status = ATI.TargetHistory.outcome (StarProcess.process base ends) () :=
  (ATI.TargetHistory.possible_outcome _ _ (StarProcess.possible base ends)).symm

theorem raw_data (k : Nat) (b : Row E) :
    through D k (forRoot b) = through D k b ∧
    credit D k (forRoot b) = massAt D k b := ⟨rfl,rfl⟩

theorem same_rows (m : A) :
    (projected f m).rows = (f m).rows.map fun z => (forRoot z.1,z.2) := by
  change mixRows (f m).rows (fun x => point (forRoot x)) = _
  generalize (f m).rows = xs
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change (forRoot z.1,z.2 * (1 : Rat)) :: mixRows xs (fun x => point (forRoot x)) = _
    rw [Rat.mul_one,ih]
    rfl

theorem sheet_eq (k : Nat) :
    tables D (projected f) k = sheetAt D f k := by
  funext m
  unfold tables sheetAt Joint.table
  rw [same_rows,List.map_map]
  rfl

theorem score_eq (V : ATI.FourScore.Reader) (k : Nat) :
    score D (projected f) V k = value D f V k := by rw [score,sheet_eq]; rfl

theorem expected_eq (k : Nat) : expected D (projected f) k = raw D f k := by
  funext m
  unfold expected projected raw
  rw [pushE]
  rfl

theorem zero_loss (k : Nat) (m : A) : loss D (projected f) k m = 0 := by
  rw [← loss_exact,expected_eq]
  unfold raw projected
  rw [pushE]
  exact Rat.sub_self

/-- 期望形式来自读数公理。手段失误使事件、概率发生变化时，期望值也可改变。 -/
theorem faithful {V : ATI.FourScore.Reader} (fold : ATI.FourScore.Fold.Fold V)
    (units : UnitChange V) (resp : ATI.FourScore.Fold.ProbabilityMatters V) (k : Nat) :
    value D f V k = raw D f k := by
  rw [← score_eq,← expected_eq]
  exact funext (fun m => score_faithful D (projected f) fold units resp k m)

def frontAt (ms : List A) := first D (projected f) ms
def endAt (ms : List A) (old : Nat) := max old (frontAt D f ms)

theorem physical_front (ms : List A) (H : Nat) :
    frontAt D f ms ≤ H ↔ D.now ≤ H ∧
      ∀ m n, m ∈ ms → n ∈ ms → ∀ i, H ≤ i →
        raw D f (i+1) m - raw D f (i+1) n = raw D f i m - raw D f i n := by
  unfold frontAt
  rw [first_iff]
  simp only [expected_eq]

theorem same_endpoint (g : A → Law (Row E)) (ms : List A) (old : Nat)
    (same : ∀ k, raw D f k = raw D g k) : endAt D f ms old = endAt D g ms old := by
  have e (k) : frontAt D f ms ≤ k ↔ frontAt D g ms ≤ k := by
    rw [physical_front,physical_front]
    simp only [same]
  have eq := Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e _).mp (Nat.le_refl _))
  rw [endAt,endAt,eq]

#print axioms failure_inside
#print axioms process_sheet
#print axioms zero_loss
#print axioms faithful
#print axioms same_endpoint
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar
