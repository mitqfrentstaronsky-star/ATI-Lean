import T19FailureExample

/-! 将 9/6 例子接回一个有实际持有、反思、共同起点和联合目标身份的历史。
    检查的是把有失败行的评分接回旧的全成功排序时会发生什么。
    这不是原 t19_final_fold 的反例，原版来源要求针对的是另一张评分表。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.FailureExample
open ForwardDefinition AdvanceDefinition NoTruncation NoTruncationTrace Coupling
open OpenHistory
noncomputable section

def a : Facts.Frame Nat Unit Nat Nat where
  operative := fun i _ => i < 2
  root := fun i _ => i < 2
  independent := fun _ _ => True
  faithful := fun i _ => i < 2
  incompatible := fun _ _ _ => False
  history := ⟨fun i => min i 2,fun _ => 2⟩
  afterGeneration := fun _ i => 0 ≤ i
  root_iff := fun _ _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def scope (i : Nat) := i ≤ 1
def member : HistoricalClosure.Selected a id scope :=
  ⟨(),⟨1,by change 1 ≤ 1; decide,by change 1 < 2; decide⟩,2,Nat.zero_le 2,rfl⟩

def ctx : HistoricalClosure.Context a id scope Nat where
  timeline := clock
  generated := fun _ => 0
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun _ => {
    endpoint := 2
    after_generation := Nat.zero_le _
    target_at_end := rfl
    first := by
      intro i _ h
      change min i 2 = 2 at h
      change 2 ≤ i
      omega
  }
  position := id
  actualUniverseEvent := fun e => e = 1 ∨ e = 3
  eventPosition := d.time
  endpointEvent := fun _ => 3
  endpoint_actual := fun _ => Or.inr rfl
  endpoint_position := fun _ => rfl

theorem life : Lifecycle.Laws a ctx.timeline id ctx.generated where
  operative_started := fun _ _ _ => Nat.zero_le _
  achieved_is_past := by
    rintro t p ⟨i,_,le,hit⟩ active
    change min i 2 = 2 at hit
    change i ≤ t at le
    change t < 2 at active
    omega

def listing : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame ctx)) where
  events := [1,3]
  nodup := by decide
  represents := by
    intro e
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨?_,And.left⟩
    rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,member,Nat.zero_le _,by change 1 ≤ 2; decide⟩
    · exact ⟨Or.inr rfl,member,Nat.zero_le _,by change 2 ≤ 2; decide⟩

def actualRecord : RootReadout Nat Unit Nat Nat Nat where
  A := a
  stateAt := id
  horizon := scope
  context := ctx
  N := T19.derivationLayer a (HistoricalClosure.achievementSpan ctx) id scope
  rules := {
    possible_root_achievement := fun _ h _ el => T19.Derives.possibleRoot h el
    conjunction := fun _ _ _ h i => T19.Derives.conjunction h i
  }
  x := 0
  highest := T19.Derives.highest
  roots := [member]
  nonempty := by simp
  complete := by
    intro p
    have h : p = member := Subtype.ext (by cases p.val; rfl)
    exact h ▸ List.mem_cons_self
  carrier := ratCarrier
  weight := d.weight
  events := listing
  positive := fun e _ => d.positive e
  numericalPositive := fun e _ => d.positive e
  stage := id
  finish := 2
  advance := fun _ _ h => h
  completed := by
    intro r
    exact (FiniteClosureContent.achieved_iff_endpoint_reached _ _ r).mpr (Nat.le_refl 2)

abbrev R := forget actualRecord
abbrev goals : Unit → AdvancePurpose model := fun _ => purpose
def reflection : ContentReflection.Reflection Nat Unit where
  targetContent := fun _ y => 2 ≤ y
  recognizes := fun i _ => i = 0
  step := fun i j => i = 0 ∧ j = 1

def factualRead (i : Nat) : Law (Row Nat) :=
  point (if 2 ≤ i then winSix else ⟨[1],by decide,.failed⟩)

theorem matching : TargetMatch R 1 goals factualRead () reflection where
  content := by
    intro y
    refine Iff.trans ?_ (joint_amount R y)
    rw [all_iff]
    constructor
    · intro h r
      exact (FiniteClosureContent.achieved_iff_endpoint_reached _ _ r).mpr h
    · intro h
      exact (FiniteClosureContent.achieved_iff_endpoint_reached _ _ member).mp (h member)
  own := by
    intro y
    change purpose.purpose.target (point _) ↔ 2 ≤ y
    rw [row_target]
    split <;> simp_all [winSix]

theorem reflected : T19Review.ReflectionInput actualRecord 1 goals factualRead () reflection :=
  ⟨matching.content,matching.own,rfl,⟨rfl,rfl⟩,fun _ _ _ => ⟨by change 1 < 2; decide,trivial⟩⟩

theorem consistent : ¬ RootAuthority.Der actualRecord (fun _ => False) := by
  apply (RootAuthority.consistency actualRecord).mpr
  refine ⟨2,?_,EquivalenceAttempt.factual_finish actualRecord⟩
  intro p h
  change 2 < 2 at h
  omega

abbrev r := view d f Example.Arithmetic.meter 1 (model.present 1) 2

theorem base : T19Review.BaseRecords r actualRecord := by
  intro m u b
  cases u
  change (through d d.now b).Perm ([1,3].filter (occurs R 1))
  rw [common_past]
  change [1].Perm ([1,3].filter (occurs R 1))
  have h1 : occurs R 1 1 = true :=
    (FiniteClosureContent.present_iff _ _ _).mpr (Nat.le_refl 1)
  have h3 : occurs R 1 3 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have bad : 2 ≤ 1 := (FiniteClosureContent.present_iff
      (HistoricalClosure.closureFrame R.context) 1 3).mp h
    omega
  simp [h1,h3]

theorem real_window : T19Review.PStarRound r actualRecord () 0 2 :=
  ⟨rfl,Nat.zero_le _,rfl,fun _ _ _ k h => False.elim (Nat.not_lt_zero k h),fun _ _ _ _ _ => rfl⟩

theorem menu_ok (m : Bool) : model.present 1 m ↔ m ∈ ms := by
  change True ↔ _
  cases m <;> decide

theorem checked (m n : Bool) (_ : m ∈ ms) (_ : n ∈ ms) : tested log m n := by
  unfold tested
  cases m <;> cases n <;> decide

theorem ratchet_two : endpoint d f ms 0 = 2 := by rw [endpoint,actual_front]; decide

theorem goal_separation :
    EquivalentOn (model.present 1) (SourceV purpose factualRead 1)
      (adjusted d f Example.Arithmetic.meter 1 (model.present 1) 2 R) ∧
    ¬ BoundEquivalenceGoal actualRecord r goals factualRead 1 () := by
  have src (tag : Prop → Prop) :
      supported d f calls reader (endpoint d f ms 0) (model.present 1) log (purpose.advances 1) tag := by
    rw [ratchet_two]
    exact sources tag
  have link := t19_link d ms Example.Arithmetic.meter 1 R matching id 0 menu_ok
    calls log fold units resp (src id) (src Not) checked
  have adjustedOK := link.1
  change EquivalentOn (model.present 1) (SourceV purpose factualRead 1)
    (adjusted d f Example.Arithmetic.meter 1 (model.present 1) (endpoint d f ms 0) R) at adjustedOK
  rw [ratchet_two] at adjustedOK
  exact ⟨adjustedOK,fun bad => old_order_fails R Example.Arithmetic.meter bad.2⟩

open AuditBridge WindowProof

/-- 原版在这张投影表上一律按实现读数。 -/
theorem old_read (m : Bool) : vRead r reader resolved m = raw d f 2 m := by
  rw [vRead_eq_prior r (ATI.FourScore.Fold.audit_of_three fold units
    (ATI.FourScore.Fold.noncollapse_of_response fold units resp))]
  exact old_prior d f Example.Arithmetic.meter 1 (model.present 1) 2 (by decide) m

/-- 原版的读数规则不会发出相同的命令。 -/
theorem different_call : ¬ GeneralChoice.Uses rule (vRead r reader resolved) false := by
  intro h
  have eq := GeneralChoice.same_command h
  unfold rule at eq
  rw [old_read,old_read,decide_eq_true reversed.2] at eq
  exact Bool.false_ne_true eq

/-- 原版的推进来源条件也不成立。这排除了将本例误认为原定理的反例。 -/
theorem different_source (via : Nat → Unit → Unit → Prop) :
    ¬ SourceClosure.Sourced (M := model) r actualRecord via 1 reader
       (WindowRatchet.formedDone r) (purpose.advances 1) := by
  intro h
  obtain ⟨g,l⟩ := h false true trivial trivial ⟨trivial,trivial⟩ ⟨rfl,rfl⟩
  have lt : vRead r reader resolved true < vRead r reader resolved false :=
    soundA r actualRecord via 1 reader consistent (licenseP_sub r actualRecord via 1 reader l)
  rw [old_read,old_read] at lt
  have := reversed.2
  grind only

#print axioms old_read
#print axioms different_call
#print axioms different_source
#print axioms reflected
#print axioms consistent
#print axioms real_window
#print axioms base
#print axioms goal_separation
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.FailureExample
