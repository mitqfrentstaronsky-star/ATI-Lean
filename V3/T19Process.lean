import V3.HistoricalReversalEquivalence

/-!
T19. A comparison of changes in the SAME measured realization.
All inclusions in this file are between cuts of ONE actual history.
No comparison assumes inclusion of two forecasts, no chosen command
is used to construct a direction, and no free compensating term is used.
The exact strength of the new interpretation is proved in both directions.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer
noncomputable section
variable {S G I P E B X Act Out : Type}

section Blocks
/-- Fix the rest of the record. Only the contribution of [i,i+n] is unknown.
This test speaks about an endpoint predicate, not just a true equation. -/
def faithfulBlock (C : Chain E) (i n : Nat) (a : Rat) : Prop :=
  ∀ k, U C k = 0 ↔ a + (Q C k - Q C (i+n)) = U C i

theorem block_unique (C : Chain E) (i n : Nat) (a : Rat) :
    faithfulBlock C i n a ↔ a = due C i n := by
  have part (k : Nat) : Q C k - Q C (i+n) = U C (i+n) - U C k :=
    partition_balance C.weight (C.present (i+n)) (C.present k) C.events
  rw [suffix]
  constructor
  · intro h
    have eq := (h C.finish).mp (factual_terminal C)
    rw [part, factual_terminal] at eq
    grind only
  · intro h k
    rw [part]
    grind only

/-- On the original source this is exactly an RE test. The norm does
not license changing the unused suffix to rescue an arbitrary a. -/
theorem actual_authority (R : RootReadout S G I P E)
    (C : Normative.Claim S) (same : Normative.Equivalent C (jointContent R))
    (i n : Nat) (a : Rat) :
    Normative.Equivalent C (ActionTransfer.replaceBlock R i n a) ↔
      faithfulBlock (rootChain R) i n a := by
  rw [block_unique, ← ActionTransfer.replacement_iff R i n a]
  have e (y : S) := (same y).trans (joint_zero R y)
  exact ⟨fun h y => (e y).symm.trans (h y), fun h y => (e y).trans (h y)⟩

theorem authorized_ought (R : RootReadout S G I P E) (i n : Nat) (a : Rat)
    (ha : faithfulBlock (rootChain R) i n a) :
    R.N.ought R.x (ActionTransfer.replaceBlock R i n a) := by
  rw [(block_unique _ _ _ _).mp ha]
  exact ActionTransfer.norm_block R i n

variable (r : PreviewRound S E B X Act)
def records (m : Act) := laws r.background r.kernel r.history m

/-- Report the one quantity identified by the endpoint test. Each command
can use its own encoding and its own calibrated additive meter. -/
def Report (m : Act) (a : Rat) : Prop :=
  ∃ (V : Meter) (f : Chain E → Rat),
    (∀ z ∈ (records r m).rows, 0 < z.2 →
      faithfulBlock z.1 r.start r.length (f z.1)) ∧
    a = estimate V f (records r m)

theorem report_iff (m : Act) (a : Rat) : Report r m a ↔ a = eventReport r m := by
  constructor
  · rintro ⟨V,f,h,rfl⟩
    have ok : ActionTransfer.audited (records r) f m r.start r.length := by
      intro z hz ne
      have nn := (records r m).pos z hz
      exact (ActionTransfer.joins_iff _ _ _ _).mpr
        ((block_unique _ _ _ _).mp (h z hz (by grind only)))
    change ActionTransfer.report (records r) V f m = _
    rw [ActionTransfer.identified r.start r.length _ _ _ _ ok, eventReport_eq_gain]
    unfold gain
    rw [estimate_mean]
    rfl
  · intro h
    refine ⟨r.meter, fun C => due C r.start r.length, ?_, ?_⟩
    · intro z hz hp
      exact (block_unique _ _ _ _).mpr rfl
    · exact h.trans (eventReport_eq_gain r m)

/-- No matching or coupling of histories, including at a tie. -/
def Difference (m n : Act) (d : Rat) : Prop :=
  ∃ a b, Report r m a ∧ Report r n b ∧ d = a - b

theorem difference_iff (m n : Act) (d : Rat) :
    Difference r m n d ↔ d = eventReport r m - eventReport r n := by
  simp only [Difference, report_iff]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,rfl,rfl,h⟩

end Blocks

section Calibration
variable (R : RootReadout S G I P E)
def changeOf (a b : S) := Ostar R a - Ostar R b

theorem factual_sign (a b : S) :
    historicalBetter R a b ↔ 0 < changeOf R a b := by
  rw [factual_advance]
  unfold changeOf Ostar
  grind only

/-- One not-yet-complete cut. No forecast or alternative history is needed. -/
def OpenCut := ∃ h : S, ¬ jointContent R h

theorem anchor (openCut : OpenCut R) :
    ∃ f h : S, historicalBetter R f h := by
  obtain ⟨h,bad⟩ := openCut
  exact Classical.byContradiction (fun no =>
    bad ((joint_iff_exhaustion R h).mpr (fun ⟨f,hf⟩ => no ⟨f,h,hf⟩)))

/-- One question asked of a net amount. No verdict on actions, arbitrary
realizations, or rewards is specified by these calibration tests. -/
structure Dial (judge : Rat → Prop) : Prop where
  fact : ∀ a b, judge (changeOf R a b) ↔ historicalBetter R a b
  units : ∀ d k : Rat, 0 < k → (judge (k*d) ↔ judge d)

theorem mulpos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a*b := by
  have nn := Rat.mul_nonneg (show 0 ≤ a by grind only) (show 0 ≤ b by grind only)
  have ne : a*b ≠ 0 := fun h => by
    have alt := Rat.mul_eq_zero.mp h
    grind only
  grind only

theorem canonical : Dial R (fun d => 0 < d) := by
  refine ⟨fun a b => (factual_sign R a b).symm, ?_⟩
  intro d k hk
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have le := Rat.mul_le_mul_of_nonneg_left (show d ≤ 0 by grind only)
      (show 0 ≤ k by grind only)
    grind
  · exact mulpos hk

/-- Strict orientation at every rational magnitude is derived, not assumed.
Rescale both reports to a common product, without dividing or splitting events. -/
theorem identified_dial (openCut : OpenCut R) {judge : Rat → Prop}
    (J : Dial R judge) (d : Rat) : judge d ↔ 0 < d := by
  obtain ⟨f,h,more⟩ := anchor R openCut
  have pos := (factual_sign R f h).mp more
  have yes := (J.fact f h).mpr more
  have neg : changeOf R h f = -changeOf R f h := by unfold changeOf; grind only
  constructor
  · intro hd
    apply Classical.byContradiction
    intro no
    by_cases z : d = 0
    · have hh : changeOf R h h = d := by unfold changeOf; grind only
      have k := (factual_sign R h h).mp ((J.fact h h).mp (hh.symm ▸ hd))
      grind only
    · have p : 0 < -d := by grind only
      have v := (J.units d _ pos).mpr hd
      have eq : changeOf R f h * d = (-d) * changeOf R h f := by rw [neg]; grind
      rw [eq] at v
      have bad := (factual_sign R h f).mp ((J.fact h f).mp ((J.units _ _ p).mp v))
      grind only
  · intro hd
    have v := (J.units _ _ hd).mpr yes
    rw [Rat.mul_comm] at v
    exact (J.units _ _ pos).mp v
end Calibration

section Transfer
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)

/-- Derivable just from the quantity question: every calibrated reading
accepts this comparison. This definition contains no ranking of actions. -/
def forced (m n : Act) : Prop :=
  ∀ judge, Dial R judge → ∀ d, Difference r m n d → judge d

theorem forced_iff (op : OpenCut R) (m n : Act) :
    forced R r m n ↔ eventReport r n < eventReport r m := by
  constructor
  · intro h
    have v : 0 < eventReport r m - eventReport r n :=
      h _ (canonical R) _ ((difference_iff r m n _).mpr rfl)
    grind only
  · intro lt judge J d hd
    apply (identified_dial R op J d).mpr
    rw [(difference_iff r m n d).mp hd]
    grind only

/-- At the level of generated normative content, the original O is kept. -/
theorem generated (C : Normative.Claim S)
    (same : Normative.Equivalent C (jointContent R)) (op : OpenCut R) :
    R.N.ought R.x C ∧
    EquivalentOn r.represented
      (⟨C, forced R r⟩ : ForwardNorm S Act) (descentV R r) := by
  have e : Normative.Equivalent C (fun y => rootRemaining R y = 0) :=
    fun y => (same y).trans (joint_zero R y)
  refine ⟨(Normative.ought_equivalent _ _ _ _ e).mpr (root_norm R),e,?_⟩
  intro m n _ _
  exact (forced_iff R r op m n).trans (physical_advance_iff R r m n)

/-- The semantic issue for a pre-existing D7 relation is left explicit.
The decision answers the same quantity question as the factual cuts.
No tags of acts, distributions, quotas or independent second criteria
are available to the final test. This is NOT implied by Meter alone. -/
def OneQuestion (ok : Act → Prop) (D : Act → Act → Prop) : Prop :=
  ∃ judge, Dial R judge ∧ ∀ m n, ok m → ok n →
    ∀ d, Difference r m n d → (D m n ↔ judge d)

variable {M : PurposeStructure.Model S Act Out} (goals : G → AdvancePurpose M)
    (read : S → Out) (x : S) (star : G)

/-- Sharpness: the condition is necessary as well as sufficient. -/
theorem exact_boundary (op : OpenCut R) (ad : AdoptedJoint R goals read x star) :
    BoundEquivalenceGoal R r goals read x star ↔
      OneQuestion R r (M.present x) ((goals star).advances x) := by
  rw [adopted_equivalence_iff R r goals read x star ad]
  constructor
  · intro h
    refine ⟨fun d => 0 < d,canonical R,?_⟩
    intro m n hm hn d hd
    rw [h m n hm hn, (difference_iff r m n d).mp hd]
    grind only
  · rintro ⟨judge,J,h⟩ m n hm hn
    rw [h m n hm hn _ ((difference_iff r m n _).mpr rfl), identified_dial R op J]
    grind only

/-- The same bound root, with the original D7 prerequisites and selection.
No score, argmax, ex ante upper bound or actual success is a hypothesis. -/
theorem selection (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (one : OneQuestion R r (M.present x) ((goals star).advances x))
    (dom : Conforms (goals star) x)
    (c : Act) (sel : M.selected x c) :
    BoundEquivalenceGoal R r goals read x star ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  have eq := (exact_boundary R r goals read x star op ad).mpr one
  have low (m : Act) (hm : M.present x m) :
      forecastRemaining R r c ≤ forecastRemaining R r m := by
    apply Classical.byContradiction
    intro bad
    exact excludes_after_equivalence R r goals read x star eq dom m c hm
      (by grind only) sel
  refine ⟨eq,low,M.selected_present x c sel,?_⟩
  intro m hm
  have h := low m hm
  have e := physical_advance_iff R r m c
  grind only

/-- L-FIX and complete coverage enter only here. Saturation is only on c.
The common reference need not dominate any other forecast in the inputs. -/
theorem joint_solution (op : OpenCut R) (ad : AdoptedJoint R goals read x star)
    (one : OneQuestion R r (M.present x) ((goals star).advances x))
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (b e : Rat) (q : Act → Rat)
    (window : ∀ m, M.present x m → q m = b + eventReport r m)
    (base : estimate r.meter (rootRemaining R) (push r.background r.base) = e - b)
    (link : e = q c) :
    BoundEquivalenceGoal R r goals read x star ∧
    forecastRemaining R r c = 0 ∧ GeneralChoice.Top (M.present x) q c ∧
    ∀ m, M.present x m → forecastRemaining R r m = e - q m ∧ 0 ≤ e - q m := by
  obtain ⟨eq,low,top⟩ := selection R r goals read x star op ad one dom c sel
  have z (m : Act) (hm : M.present x m) : forecastRemaining R r m = e - q m := by
    unfold forecastRemaining balanceAt
    rw [base, window m hm, eventReport_eq_gain r m]
    grind only
  have zero : forecastRemaining R r c = 0 := by rw [z c top.1,link]; grind only
  refine ⟨eq,zero,⟨top.1,?_⟩,?_⟩
  · intro m hm
    have h := low m hm
    rw [zero,z m hm] at h
    grind only
  · intro m hm
    have h := low m hm
    rw [zero,z m hm] at h
    exact ⟨z m hm,h⟩
end Transfer
end
end ATI.Reconstruction.HistoricalReversal.Process
