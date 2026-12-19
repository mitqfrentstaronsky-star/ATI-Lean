import V3.ExampleRecord

/-!
反例是两个单历史模型的比较。没有在任一模型中把互斥历史合并。
两次比较的物理事件、根的持有时间、目标、生成时刻和前缀完全相同。
-/
namespace ATI.Reconstruction.ScopeBoundary
open HistoricalClosure
noncomputable section

def birth (p : Bool) : Nat := if p then 1 else 0
def goal (p : Bool) : Nat := if p then 2 else 1
def endTime (p : Bool) : Nat := if p then 3 else 1
def held (t : Nat) (p : Bool) : Prop := if p then t = 1 ∨ t = 2 else t = 0

def actual (m : Bool) (k : Nat) : Nat :=
  if k = 1 then 1 else if 3 ≤ k then (if m then 2 else 0) else 0

def agent (m : Bool) : Facts.Frame Nat Bool Nat Nat where
  operative := held
  root := held
  independent := fun _ _ => True
  faithful := held
  incompatible := fun _ _ _ => False
  history := ⟨actual m,goal⟩
  afterGeneration := fun p t => birth p ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def scope (_ : Nat) := True
abbrev Chosen (m : Bool) := Selected (agent m) id scope

theorem hit_iff (m p : Bool) (k : Nat) :
    actual m k = goal p ↔ if p then m = true ∧ 3 ≤ k else k = 1 := by
  cases m <;> cases p <;> simp [actual,goal] <;> split <;> simp_all <;> omega

theorem short_ok (m : Bool) : HistoricalRoots.Eligible (agent m) id scope false :=
  ⟨⟨0,trivial,rfl⟩,1,by change 0 ≤ 1; decide,rfl⟩

theorem long_iff (m : Bool) :
    HistoricalRoots.Eligible (agent m) id scope true ↔ m = true := by
  constructor
  · rintro ⟨_,i,_,hi⟩
    have a := (hit_iff m true i).mp hi
    exact (show m = true ∧ 3 ≤ i from a).1
  · rintro rfl
    exact ⟨⟨2,trivial,Or.inr rfl⟩,3,by change 1 ≤ 3; decide,rfl⟩

theorem live (m : Bool) :
    Lifecycle.Laws (agent m) NoTruncationTrace.clock id birth where
  operative_started := by
    intro t p h
    change held t p at h
    change birth p ≤ t
    cases p <;> simp [held,birth] at * <;> omega
  achieved_is_past := by
    rintro t p ⟨i,hi,ht,hit⟩ h
    change held t p at h
    change i ≤ t at ht
    have a := (hit_iff m p i).mp hit
    cases p <;> simp [held] at h a <;> omega

def context (m : Bool) : Context (agent m) id scope Nat where
  timeline := NoTruncationTrace.clock
  generated := birth
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun r => {
    endpoint := endTime r.val
    after_generation := by
      change birth r.val ≤ endTime r.val
      cases r.val <;> decide
    target_at_end := by
      rcases r with ⟨p,h⟩
      change actual m (endTime p) = goal p
      cases p with
      | false => rfl
      | true => rw [(long_iff m).mp h]; rfl
    first := by
      intro i _ hit
      have a := (hit_iff m r.val i).mp hit
      change endTime r.val ≤ i
      cases h : r.val <;> simp [h,endTime] at * <;> omega
  }
  position := id
  actualUniverseEvent := fun e => 1 ≤ e ∧ e ≤ 3
  eventPosition := id
  endpointEvent := fun r => endTime r.val
  endpoint_actual := by
    intro r
    change 1 ≤ endTime r.val ∧ endTime r.val ≤ 3
    cases r.val <;> decide
  endpoint_position := fun _ => rfl

def counted (m : Bool) (e : Nat) :=
  FiniteClosureContent.UniverseWindow (closureFrame (context m)) e

theorem counted_iff (m : Bool) (e : Nat) :
    counted m e ↔ e = 1 ∨ (m = true ∧ 1 ≤ e ∧ e ≤ 3) := by
  constructor
  · rintro ⟨act,⟨p,hp⟩,_,hi⟩
    change 1 ≤ e ∧ e ≤ 3 at act
    change e ≤ endTime p at hi
    cases p with
    | false => left; change e ≤ 1 at hi; omega
    | true => exact Or.inr ⟨(long_iff m).mp hp,act⟩
  · rintro (rfl|⟨h,lo,hi⟩)
    · exact ⟨by change 1 ≤ 1 ∧ 1 ≤ 3; decide,⟨false,short_ok m⟩,
        by change 0 ≤ 1; decide,by change 1 ≤ 1; decide⟩
    · exact ⟨⟨lo,hi⟩,⟨true,(long_iff m).mpr h⟩,lo,hi⟩

/-- 两个模型都有非空、有限的历史计量域。 -/
def listing (m : Bool) : PaperI.FiniteMeasure.Enumeration (counted m) where
  events := if m then [1,2,3] else [1]
  nodup := by cases m <;> decide
  represents := by
    intro e
    rw [counted_iff]
    cases m <;> simp <;> omega

/-- 即使推导一致，这一现象也存在。3 是两个模型的共同满足态。 -/
theorem consistent (m : Bool) :
    ¬ T19.Derives (agent m) (achievementSpan (context m)) id scope (fun _ => False) := by
  have valid (C : Normative.Claim Nat)
      (d : T19.Derives (agent m) (achievementSpan (context m)) id scope C) : C 3 := by
    induction d with
    | highest =>
      intro p h
      change held 3 p at h
      cases p <;> simp [held] at h
    | possibleRoot _ el _ =>
      apply (selected_achievement_equivalent (context m) ⟨_,el⟩ 3).mpr
      apply (FiniteClosureContent.achieved_iff_endpoint_reached _ _ _).mpr
      change endTime _ ≤ 3
      exact (show ∀ p, endTime p ≤ 3 from by intro p; cases p <;> decide) _
    | conjunction _ _ a b => exact ⟨a,b⟩
    | equivalent _ e i => exact (e 3).mp i
  exact fun d => valid _ d

def visible (m : Bool) : List Nat := (List.range 3).map (actual m)

theorem same_past : (∀ i, i ≤ 2 → actual false i = actual true i) ∧
    visible false = visible true ∧ (agent false).root 2 true ∧ (agent true).root 2 true := by
  refine ⟨?_,rfl,Or.inr rfl,Or.inr rfl⟩
  intro i hi
  simp [actual,show ¬ 3 ≤ i by omega]

theorem cannot_decide_from_prefix :
    ¬ ∃ f : List Nat → Prop, ∀ m : Bool, f (visible m) ↔ counted m 2 := by
  rintro ⟨f,h⟩
  have yes := (h true).mpr ((counted_iff true 2).mpr (Or.inr ⟨rfl,by decide⟩))
  rw [← same_past.2.1] at yes
  have bad := (counted_iff false 2).mp ((h false).mp yes)
  simp at bad

#print axioms consistent
#print axioms cannot_decide_from_prefix
end
end ATI.Reconstruction.ScopeBoundary
