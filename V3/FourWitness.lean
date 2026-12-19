import V3.FourAudit
namespace ATI.Reconstruction.HistoricalReversal.Process.FourAudit.Witness
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Realization
noncomputable section
open Classical

/- A single root, two physical events of unit weight, three cuts.
   Based on ExampleRecord, with the initial and intermediate cuts distinct. -/
def agent : Facts.Frame Nat Unit Nat Nat where
  operative := fun t _ => t = 0
  root := fun t _ => t = 0
  independent := fun _ _ => True
  faithful := fun t _ => t = 0
  incompatible := fun _ _ _ => False
  history := { actual := fun t => min t 2, target := fun _ => 2 }
  afterGeneration := fun _ t => 0 ≤ t
  root_iff := fun _ _ => ⟨fun h => ⟨h,True.intro⟩,fun h => h.1⟩
  purpose_requires_fidelity := fun _ _ h => h
  conflict_excludes_joint_fidelity := fun _ _ _ h => h.elim

def horizon (t : Nat) : Prop := t = 0
theorem eligible : HistoricalRoots.Eligible agent id horizon () :=
  ⟨⟨0,rfl,rfl⟩,⟨2,Nat.zero_le _,rfl⟩⟩
def sole : HistoricalClosure.Selected agent id horizon := ⟨(),eligible⟩
def atTime (e : Bool) : Nat := if e then 2 else 1
def ctx : HistoricalClosure.Context agent id horizon Bool where
  timeline := NoTruncationTrace.clock
  generated := fun _ => 0
  birth_scope := fun _ _ => Iff.rfl
  resolved := fun _ => {
    endpoint := 2
    after_generation := Nat.zero_le _
    target_at_end := rfl
    first := by
      intro t _ h
      change min t 2 = 2 at h
      change 2 ≤ t
      omega
  }
  position := id
  actualUniverseEvent := fun _ => True
  eventPosition := atTime
  endpointEvent := fun _ => true
  endpoint_actual := fun _ => True.intro
  endpoint_position := fun _ => rfl

abbrev frame := HistoricalClosure.closureFrame ctx
def ev : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow frame) where
  events := [false,true]
  nodup := by decide
  represents := by
    intro e
    constructor
    · intro _
      refine ⟨True.intro,sole,?_⟩
      change 0 ≤ atTime e ∧ atTime e ≤ 2
      cases e <;> decide
    · intro _
      cases e <;> decide

def src : RootReadout Nat Unit Nat Nat Bool where
  A := agent
  stateAt := id
  horizon := horizon
  context := ctx
  N := T19.derivationLayer agent (HistoricalClosure.achievementSpan ctx) id horizon
  rules := {
    possible_root_achievement := fun _ h _ el => T19.Derives.possibleRoot h el
    conjunction := fun _ _ _ hp hq => T19.Derives.conjunction hp hq
  }
  x := 0
  highest := T19.Derives.highest
  roots := [sole]
  nonempty := by simp
  complete := by
    intro r
    have h : r = sole := Subtype.ext (by cases r.val; rfl)
    simp [h]
  carrier := NoTruncationTrace.ratCarrier
  weight := fun _ => 1
  events := ev
  positive := fun _ _ => show (0:Rat) < 1 by decide
  numericalPositive := fun _ _ => by decide
  stage := id
  finish := 2
  advance := fun _ _ h => h
  completed := by
    apply (FiniteClosureContent.all_achieved_iff_window_present _ _).mpr
    intro e _
    apply (FiniteClosureContent.present_iff _ _ _).mpr
    change atTime e ≤ 2
    cases e <;> decide

def part (e : Bool) : Parts src := ⟨e,by change e ∈ [false,true]; cases e <;> decide⟩
def hit (e : Bool) (u : Status src) : Prop := u (part e)
theorem is_test (e : Bool) : PartTest src (hit e) :=
  ⟨True.intro,fun _ _ h => h (part e)⟩
theorem when_hit (e : Bool) (y : Nat) : hit e (status src y) ↔ atTime e ≤ y :=
  FiniteClosureContent.present_iff frame y e

def amount (y : Nat) := rootAccumulated src y
theorem amount_eq (y : Nat) :
    amount y = (if 1 ≤ y then 1 else 0) + (if 2 ≤ y then 1 else 0) := by
  change accumulated (fun _ : Bool => (1:Rat)) (FiniteClosureContent.present frame y) [false,true] = _
  have e (b : Bool) : FiniteClosureContent.present frame y b = true ↔ atTime b ≤ y :=
    when_hit b y
  simp only [accumulated,e,atTime,Bool.false_eq_true,ite_false,ite_true]
  grind

/- The same status profile is read at certainty and under uncertainty.
   No priority or utility for an event is added. Unanimity is a possible
   extension of the order, NOT a derived obligation to give each test a veto. -/
def law : Bool → Law Nat
  | true => point 1
  | false => ⟨[(0,1/4),(2,3/4)],by decide +kernel,by
      intro r h
      simp at h
      rcases h with rfl|rfl <;> decide +kernel⟩
def chance (d : Law Nat) (C : Status src → Prop) :=
  mean d (fun y => if C (status src y) then 1 else 0)
def weak (d f : Law Nat) :=
  mean f amount ≤ mean d amount ∧
  ∀ C, PartTest src C → chance f C ≤ chance d C
def advances (d f : Law Nat) := weak d f ∧ ¬ weak f d

theorem exact_order (a b : Nat) :
    advances (point a) (point b) ↔ historicalBetter src a b := by
  have lift (i j : Nat) : weak (point i) (point j) ↔ amount j ≤ amount i := by
    unfold weak chance
    simp only [pointE]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    intro C hc
    have preserve := hc.2 _ _ ((order src j i).mpr h)
    split <;> split <;> first | decide | grind
  rw [advances,lift,lift,factual_judge,progress_iff]
  unfold amount
  grind only

theorem values : mean (law true) amount = 1 ∧ mean (law false) amount = 3/2 := by
  rw [show amount = (fun y => (if 1 ≤ y then 1 else 0) + (if 2 ≤ y then 1 else 0)) from
    funext amount_eq]
  decide +kernel

theorem conflict : ¬ advances (law false) (law true) ∧ ¬ advances (law true) (law false) := by
  constructor
  · intro h
    have k := h.1.2 _ (is_test false)
    unfold chance at k
    have e : (fun y => if hit false (status src y) then (1:Rat) else 0) =
        (fun y => if 1 ≤ y then 1 else 0) := by
      funext y
      simp only [when_hit,atTime,Bool.false_eq_true,ite_false]
    rw [e] at k
    revert k
    decide +kernel
  · intro h
    have k := h.1.1
    rw [values.1,values.2] at k
    revert k
    decide +kernel

/- A direct test of whether the original amount's mean is enough for
   this particular extension. Two inputs have the same amount forecast,
   yet their comparisons with a fixed third input disagree. -/
def half : Law Nat := ⟨[(0,1/2),(2,1/2)],by decide +kernel,by
  intro r h
  simp at h
  rcases h with rfl|rfl <;> decide +kernel⟩

theorem sensitivity :
    mean half amount = mean (law true) amount ∧
    advances (law false) half ∧ ¬ advances (law false) (law true) := by
  have eq : mean half amount = mean (law true) amount := by
    rw [show amount = (fun y => (if 1 ≤ y then 1 else 0) + (if 2 ≤ y then 1 else 0)) from
      funext amount_eq]
    decide +kernel
  have lt : mean half amount < mean (law false) amount := by
    rw [eq,values.1,values.2]
    decide +kernel
  refine ⟨eq,⟨⟨by grind only,?_⟩,fun h => (by have := h.1; grind only)⟩,conflict.1⟩
  intro C hc
  have h : C (status src 2) :=
    hc.2 _ _ (fun e _ => (joint_factors src 2).mp (factual_finish src) e) hc.1
  let b := if C (status src 0) then (1:Rat) else 0
  let c := if C (status src 2) then (1:Rat) else 0
  change 1/2*b+(1/2*c+0) ≤ 1/4*b+(3/4*c+0)
  have hc' : c = 1 := ite_eq_left h
  rw [hc']
  unfold b
  split <;> decide +kernel

def model : PurposeStructure.Model Nat Bool (Law Nat) where
  present := fun _ _ => True
  predicts := fun _ => law
  selected := fun _ m => m = true
  selected_present := fun _ _ _ => True.intro
def goal : AdvancePurpose model where
  purpose := {
    target := fun d => ∃ y, d = point y ∧ jointContent src y
    condition := fun _ _ => True
    necessary := fun _ _ _ => True.intro
    directs := fun _ _ => True
    evaluation := fun _ _ _ => Iff.rfl
  }
  advances := fun _ m n => advances (law m) (law n)
def goals : Unit → AdvancePurpose model := fun _ => goal
theorem updated : Updated src goals point 0 () := by
  have j : Normative.Equivalent (contentOf goals point 0 ()) (jointContent src) := by
    intro y
    change (∃ k, point y = point k ∧ jointContent src k) ↔ _
    refine ⟨?_,fun h => ⟨y,rfl,h⟩⟩
    rintro ⟨k,eq,h⟩
    have e : [(y,(1:Rat))] = [(k,(1:Rat))] := congrArg Law.rows eq
    simp at e
    exact e.symm ▸ h
  refine ⟨⟨rfl,j⟩,fun p _ => by cases p; rfl,?_⟩
  intro y
  rw [j]
  constructor
  · intro h
    obtain ⟨t,_,seen,hit'⟩ := h () eligible
    exact ⟨t,Nat.zero_le _,seen,hit'⟩
  · rintro ⟨t,_,seen,hit'⟩
    intro p hp
    cases p
    change t ≤ y at seen
    change min t 2 = 2 at hit'
    exact ⟨2,⟨hp,Nat.zero_le _,Nat.le_refl 2⟩,show 2 ≤ y by omega,rfl⟩

theorem complete_status : CompleteCode src (status src) :=
  ⟨⟨id,fun _ => rfl⟩,fun C _ => ⟨C,fun _ => Iff.rfl⟩⟩

theorem witness :
    Updated src goals point 0 () ∧ CompleteCode src (status src) ∧
    src.N.ought src.x (tokenDone src ()) ∧
    (∀ C, PartTest src C → src.N.ought src.x (fun w => tokenDone src () w ∧ C (status src w))) ∧
    SameO src amount ∧
    (∀ a b, advances (point a) (point b) ↔ historicalBetter src a b) ∧
    Conforms goal 0 ∧ model.selected 0 true ∧
    mean (law true) amount < mean (law false) amount ∧ ¬ goal.advances 0 false true := by
  have a := joint_audit src goals point 0 () updated ⟨0,rfl,rfl⟩ (status src)
    complete_status (tokenDone src ()) (fun _ => Iff.rfl)
  refine ⟨updated,complete_status,a.1,a.2.1,fun i j => source_value src i j,
    exact_order,?_,rfl,?_,conflict.1⟩
  · intro m h
    change m = true at h
    subst m
    refine ⟨True.intro,True.intro,?_⟩
    rintro ⟨n,_,better⟩
    cases n
    · exact conflict.1 better
    · exact better.2 better.1
  · rw [values.1,values.2]
    decide +kernel

#print axioms sensitivity
#print axioms witness
end
end ATI.Reconstruction.HistoricalReversal.Process.FourAudit.Witness
