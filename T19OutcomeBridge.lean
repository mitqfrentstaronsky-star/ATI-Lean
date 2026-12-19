import T19Replay
import T19OpenHistory

/-!
旧版预测接口的精确适用范围。把一个有限预测行按出现时刻编码为 Chain。
这里的链终点只是列举完该行事件的时刻。它没有宣称该行的目标必定实现。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan Applied AuditBridge LocalDecision
open ATI.FourScore.Empirical
open ATI.PStarWindow (peak peak_le)
noncomputable section
variable {S G I P E A O : Type} {M : PurposeStructure.Model S A O}
variable (D : Data S G E) (pred : A → Law (Row E))

def raw (k : Nat) (m : A) := mean (pred m) (massAt D k)

def missed (k : Nat) (b : Row E) : Rat :=
  match b.status with
  | .failed => massAt D k b
  | .succeeded => 0

def loss (k : Nat) (m : A) := mean (pred m) (missed D k)

/-- 失败行的期望物理量，精确等于不分成败的累计量与 D10 预计量之差。 -/
theorem loss_exact (k : Nat) (m : A) :
    raw D pred k m - expected D pred k m = loss D pred k m := by
  unfold raw expected loss mean Coupling.E
  rw [← avg_sub]
  apply congrArg (avg (pred m).rows Prod.snd)
  funext z
  rw [credit_rule]
  unfold missed
  cases z.1.status <;> simp <;> grind only

theorem gap_iff_loss (k : Nat) (m n : A) :
    (raw D pred k m - raw D pred k n = expected D pred k m - expected D pred k n) ↔
    loss D pred k m = loss D pred k n := by
  rw [← loss_exact, ← loss_exact]
  grind only

theorem no_fail_loss (k : Nat) (m : A) (hs : ∀ z ∈ (pred m).rows, 0 < z.2 → z.1.status = .succeeded) :
    loss D pred k m = 0 := by
  rw [← fixed (pred m) 0]
  unfold loss mean Coupling.E avg weighted
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply]
  by_cases hp : z.2 = 0
  · rw [hp]; grind
  · have nn := (pred m).pos z hz
    have pos : 0 < z.2 := by grind only
    simp [missed,hs z hz pos]

def encode (b : Row E) : Chain E where
  events := trace D b
  nodup := no_double_count D b
  weight := D.weight
  present := fun i e => decide (D.time e ≤ i)
  finish := peak ((trace D b).map D.time)
  positive := fun e _ => D.positive e
  advance := fun _ _ ij _ _ h => decide_eq_true (Nat.le_trans (of_decide_eq_true h) ij)
  doneAt := by
    intro e he
    apply decide_eq_true
    exact (peak_le _ _).mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem encoded (b : Row E) (k : Nat) : Q (encode D b) k = massAt D k b :=
  (WindowProof.count D.weight (fun e => decide (D.time e ≤ k)) (trace D b)).symm

def view (meter : Meter) (x : S) (menu : A → Prop) (H : Nat) :
    PreviewRound S E Unit (Row E) A where
  meter := meter
  background := point ()
  base := fun _ => x
  kernel := fun _ => pred
  history := fun _ _ b => encode D b
  start := D.now
  length := H - D.now
  represented := menu

variable (W : Meter) (x : S) (menu : A → Prop) (H : Nat)

theorem view_prefix (m : A) (b : Row E) :
    T19Review.seenList ((view D pred W x menu H).history m () b) D.now = past D :=
  common_past D b

theorem view_noEarlier (m : A) (b : Row E) (k : Nat) (hk : k < D.birth) :
    T19Review.seenList ((view D pred W x menu H).history m () b) k = [] :=
  before_birth D k hk b

theorem view_domain : SamePreviewDomain (M := M) x (view D pred W x (M.present x) H) :=
  fun _ => Iff.rfl

theorem level_raw (k : Nat) (m : A) :
    WindowRatchet.level (view D pred W x menu H) m k = raw D pred k m := by
  unfold WindowRatchet.level records laws
  rw [tower]
  change mean (point ()) (fun _ : Unit => mean (push (pred m) (encode D)) (fun C => Q C k)) = _
  rw [pointE,pushE]
  exact congrArg (mean (pred m)) (funext fun b => encoded D b k)

def pastMass := ATI.Magnitude.total NoTruncationTrace.ratCarrier D.weight (past D)

theorem raw_at_start (m : A) : raw D pred D.now m = pastMass D := by
  unfold raw
  have eq : massAt D D.now = fun _ => pastMass D := by
    funext b
    unfold massAt
    rw [common_past]
    rfl
  rw [eq,fixed]

theorem physical_prefix : Prefix (view D pred W x menu H) menu (pastMass D) := by
  intro m _
  exact (level_raw D pred W x menu H D.now m).trans (raw_at_start D pred m)

theorem old_prior (hk : D.now ≤ H) (m : A) :
    prior (view D pred W x menu H) resolved m = raw D pred H m := by
  rw [total_amount,Joint.total,estimate_mean]
  change WindowRatchet.level (view D pred W x menu H) m (D.now + (H - D.now)) = _
  rw [Nat.add_sub_of_le hk,level_raw]

variable (R : OpenHistory.OpenRoot S G I P E)

theorem signed_value (hk : D.now ≤ H) (m : A) :
    OpenHistory.forecast R (view D pred W x menu H) m =
    OpenHistory.leftU R x + pastMass D - raw D pred H m := by
  have eq := OpenHistory.forecast_eq R (view D pred W x menu H) (H - D.now) m
  change OpenHistory.forecast R (view D pred W x menu H) m =
    mean (point ()) (fun _ : Unit => OpenHistory.leftU R x) -
      (WindowRatchet.level (view D pred W x menu H) m (D.now + (H - D.now)) -
       WindowRatchet.level (view D pred W x menu H) m D.now) at eq
  rw [pointE,Nat.add_sub_of_le hk,level_raw,level_raw,raw_at_start] at eq
  grind only

/-- 对旧版预计余量的数学修正。只把被成功门控剔除的物理量加回余量。
    原 forecast 的定义不变。 -/
theorem corrected (hk : D.now ≤ H) (m : A) :
    OpenHistory.forecast R (view D pred W x menu H) m + loss D pred H m =
    OpenHistory.leftU R x + pastMass D - expected D pred H m := by
  rw [signed_value D pred W x menu H R hk,← loss_exact]
  grind only

def adjusted : ForwardNorm S A where
  completion := fun y => OpenHistory.leftU R y = 0
  better := fun m n => OpenHistory.forecast R (view D pred W x menu H) m + loss D pred H m <
    OpenHistory.forecast R (view D pred W x menu H) n + loss D pred H n

/-- 在同一组实际完成的比较上精确接回两种规范。
    旧目标与未门控量的兼容性用一个可单独检验的严格序条件刻画。 -/
theorem bridge {gs : G → AdvancePurpose M} {read : S → O} {star : G}
    {J : ContentReflection.Reflection S G}
    (target : OpenHistory.TargetMatch R x gs read star J)
    (hk : D.now ≤ H)
    (order : ∀ m n, M.present x m → M.present x n →
      ((gs star).advances x m n ↔ expected D pred H n < expected D pred H m)) :
    EquivalentOn (M.present x) (SourceV (gs star) read x)
       (adjusted D pred W x (M.present x) H R) ∧
    (OpenHistory.OpenGoal R x (view D pred W x (M.present x) H) gs read star ↔
      ∀ m n, M.present x m → M.present x n →
        (expected D pred H n < expected D pred H m ↔ raw D pred H n < raw D pred H m)) := by
  have cmp (m n : A) :
      (OpenHistory.descent R (view D pred W x (M.present x) H)).better m n ↔
        raw D pred H n < raw D pred H m := by
    change OpenHistory.forecast _ _ _ < OpenHistory.forecast _ _ _ ↔ _
    rw [signed_value D pred W x (M.present x) H R hk,signed_value D pred W x (M.present x) H R hk]
    grind only
  refine ⟨⟨OpenHistory.target_iff R x target,?_⟩,?_⟩
  · intro m n hm hn
    refine (order m n hm hn).trans ?_
    change _ ↔ OpenHistory.forecast _ _ _ + _ < OpenHistory.forecast _ _ _ + _
    rw [corrected D pred W x (M.present x) H R hk,corrected D pred W x (M.present x) H R hk]
    grind only
  · constructor
    · intro g m n hm hn
      exact (order m n hm hn).symm.trans ((g.2 m n hm hn).trans (cmp m n))
    · intro same
      exact ⟨OpenHistory.target_iff R x target,fun m n hm hn =>
        (order m n hm hn).trans ((same m n hm hn).trans (cmp m n).symm)⟩

theorem equal_loss_order (common : ∀ m n, menu m → menu n →
    loss D pred H m = loss D pred H n) (m n : A) (hm : menu m) (hn : menu n) :
    expected D pred H n < expected D pred H m ↔ raw D pred H n < raw D pred H m := by
  have eq := (gap_iff_loss D pred H m n).mpr (common m n hm hn)
  grind only

#print axioms loss_exact
#print axioms gap_iff_loss
#print axioms old_prior
#print axioms physical_prefix
#print axioms bridge
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound
