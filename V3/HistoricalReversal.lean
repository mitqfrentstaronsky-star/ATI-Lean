import ATI.Reconstruction.DirectGeneration
import V3.GoalOrder
import V3.FactualMeans
import V3.OPhysical

/- Based on PStar_HistoricalCompleteness_Draft. No new global rules. -/
namespace ATI.Reconstruction.HistoricalReversal
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
noncomputable section
variable {S G I P E B X Act : Type}

section Update
variable (A : Facts.Frame S G I P) (W : Achievement.Span S G I)
  (states : I → S) (scope : I → Prop)
local notation "Joint" => HistoricalRoots.JointRealization A W states scope
local notation "Eligible" => HistoricalRoots.Eligible A states scope
local notation "Der" => T19.Derives A W states scope

/-- No readout, weights, actual chosen action or known finish required. -/
theorem joint_source (gs : List G) (ne : gs ≠ [])
    (all : ∀ p, p ∈ gs ↔ Eligible p) (x : S) : Der Joint :=
  HistoricalRoots.finite_complete_history_jointly_required A
    (T19.derivationLayer A W states scope) (fun _ _ _ a b => .conjunction a b)
    W states scope x (fun _ h => .possibleRoot .highest h) gs ne all

variable (N : Normative.Layer S) (rules : T19.SourceRules A N W states scope)
  (x y : S) (highest : D16.RootPossibilityNorm A N x)
  (T : ContentReflection.Reflection S G) (star : G)
  (idStar : Normative.Equivalent (T.targetContent star) (HistoricalRoots.JointRealization A W states scope))
  (recog : T.recognizes x star)

include rules highest idStar in
theorem joint_ought (gs : List G) (ne : gs ≠ [])
    (all : ∀ p, p ∈ gs ↔ Eligible p) : N.ought x (T.targetContent star) :=
  T19.derivation_sound A N W states scope rules x highest _
    (.equivalent (joint_source A W states scope gs ne all x) (fun z => (idStar z).symm))

include rules highest idStar recog in
theorem activation (gs : List G) (ne : gs ≠ [])
    (all : ∀ p, p ∈ gs ↔ Eligible p)
    (done : ContentReflection.Completed A N T x y) :
    A.operative y star ∧ (A.root y star ↔ A.independent y star) := by
  have op := done.2 star ⟨joint_ought A W states scope N rules x highest T star idStar gs ne all,recog⟩
  exact ⟨op,by rw [A.root_iff]; exact ⟨And.right,fun a => ⟨op,a⟩⟩⟩

/- Normative status and content retention are different projections.
Conflict here is incompatibility of faithful operation at y. -/
include rules highest idStar recog in
theorem reversal (gs : List G) (ne : gs ≠ [])
    (all : ∀ p, p ∈ gs ↔ Eligible p)
    (done : T19.CompletedIndependentReflection A W states scope T x y) :
    N.ought x (T.targetContent star) ∧ T.step x y ∧ A.root y star ∧
    (∀ p, A.incompatible y star p → ¬ A.operative y p) ∧
    (∀ p, Eligible p → N.ought x (Achievement.Realized A.history W p) ∧
      ∀ z, T.targetContent star z → Achievement.Realized A.history W p z) := by
  have d : Der (T.targetContent star) :=
    .equivalent (joint_source A W states scope gs ne all x) (fun z => (idStar z).symm)
  have op := done.2 star d recog
  refine ⟨T19.derivation_sound A N W states scope rules x highest _ d,
    done.1,(A.root_iff y star).mpr op,?_,?_⟩
  · intro p clash held
    exact A.conflict_excludes_joint_fidelity y star p clash
      ⟨A.purpose_requires_fidelity y star op.1,A.purpose_requires_fidelity y p held⟩
  · intro p eligible
    exact ⟨rules.possible_root_achievement x highest p eligible,
      fun z h => (idStar z).mp h p eligible⟩

/-- An omitted required route rules out factual eligibility, irrespective of
when the goal ceased to operate. No inference from abandonment alone. -/
theorem route (visited : I → B → Prop) (p : G) (r : B)
    (need : ∀ t, A.afterGeneration p t → A.history.actual t = A.history.target p → visited t r)
    (possible : Facts.Possible A p) :
    ∃ t, A.afterGeneration p t ∧ A.history.actual t = A.history.target p ∧ visited t r := by
  obtain ⟨t,b,h⟩ := possible
  exact ⟨t,b,h,need t b h⟩
/- Direct route using the old generation rule. No completed trajectory,
recognized token, numerical representation or preselected star. -/
include rules highest in
theorem direct_reversal (gs : List G) (ne : gs ≠ [])
    (all : ∀ p, p ∈ gs ↔ Eligible p)
    (content : G → Normative.Claim S)
    (generate : DirectGeneration.Rule A content Der y) :
    ∃ star, A.root y star ∧ N.ought x (content star) ∧
      Normative.Equivalent (content star) Joint ∧
      ∀ p, Eligible p →
        (N.ought x (Achievement.Realized A.history W p) ∧
         Normative.Equivalent (content star)
           (fun z => content star z ∧ Achievement.Realized A.history W p z)) := by
  have d := joint_source A W states scope gs ne all x
  obtain ⟨p,root,eq⟩ := generate _ d
  have ob := T19.derivation_sound A N W states scope rules x highest _ d
  refine ⟨p,root,(Normative.ought_equivalent _ _ _ _ eq).mpr ob,eq,?_⟩
  intro r eligible
  exact ⟨rules.possible_root_achievement x highest r eligible,fun z =>
    ⟨fun h => ⟨h,(eq z).mp h r eligible⟩,And.left⟩⟩
end Update

section Events
variable (R : RootReadout S G I P E)
local notation "K" => R.context
local notation "CF" => HistoricalClosure.closureFrame R.context
local notation "JR" => HistoricalRoots.JointRealization R.A
  (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon

def factor (e : {e // e ∈ R.events.events}) (y : S) :=
  FiniteClosureContent.present CF y e.val = true

theorem joint_factors (y : S) : JR y ↔ ∀ e, factor R e y := by
  have h : JR y ↔ FiniteClosureContent.AllAchieved CF y :=
    ⟨fun a r => (HistoricalClosure.selected_achievement_equivalent K r y).mp (a _ r.property),
      fun a p hp => (HistoricalClosure.selected_achievement_equivalent K ⟨p,hp⟩ y).mpr (a _)⟩
  rw [h,FiniteClosureContent.all_achieved_iff_window_present]
  exact ⟨fun a e => a _ ((R.events.represents _).mp e.property),
    fun a e he => a ⟨e,(R.events.represents _).mpr he⟩⟩

theorem joint_zero (y : S) : JR y ↔ rootRemaining R y = 0 := by
  rw [joint_factors,rootRemaining,remaining_zero_iff _ _ _ R.numericalPositive]
  exact ⟨fun h e he => h ⟨e,he⟩,fun h e => h _ e.property⟩

theorem historical_cut (y : S) : JR y ↔
    ∀ r : HistoricalClosure.Selected R.A R.stateAt R.horizon,
      R.context.timeline.le (R.context.resolved r).endpoint (R.context.position y) := by
  constructor
  · intro h r
    exact (FiniteClosureContent.achieved_iff_endpoint_reached CF y r).mp
      ((HistoricalClosure.selected_achievement_equivalent K r y).mp (h _ r.property))
  · intro h p hp
    exact (HistoricalClosure.selected_achievement_equivalent K ⟨p,hp⟩ y).mpr
      ((FiniteClosureContent.achieved_iff_endpoint_reached CF y ⟨p,hp⟩).mpr (h _))

def Ostar (y : S) := -rootRemaining R y

theorem included (a b : S) (h : R.context.timeline.le (R.context.position a) (R.context.position b)) :
    GoalOrder.incl id (factor R) a b := by
  intro e ha
  exact (FiniteClosureContent.present_iff CF b e.val).mpr
    (R.context.timeline.trans ((FiniteClosureContent.present_iff CF a e.val).mp ha) h)

theorem no_loss (a b : S) (h : GoalOrder.incl id (factor R) a b) :
    Ostar R a ≤ Ostar R b := by
  obtain ⟨_,d,pos⟩ := actual_transition R.weight (FiniteClosureContent.present CF a)
    (FiniteClosureContent.present CF b) R.events.events (fun e he => h ⟨e,he⟩)
    (fun e he => by have := R.numericalPositive e he; grind only)
  unfold Ostar rootRemaining
  grind only

/-- The factors are physical events on the joint window, fixed before
the order proof. Totality is used only for cuts of ONE history. -/
theorem physical_representation : GoalOrder.represents id (Ostar R) (factor R) := by
  intro a b
  refine ⟨fun le e ha => ?_,no_loss R a b⟩
  rcases R.context.timeline.total (R.context.position a) (R.context.position b) with ab|ba
  · exact included R a b ab e ha
  by_cases hb : factor R e b
  · exact hb
  have hb0 : FiniteClosureContent.present CF b e.val = false := by
    unfold factor at hb
    exact Bool.eq_false_iff.mpr hb
  have pos := (new_event_positive R.weight (FiniteClosureContent.present CF b)
    (FiniteClosureContent.present CF a) R.events.events R.numericalPositive).mp
    ⟨e.val,e.property,hb0,ha⟩
  have d := (actual_transition R.weight (FiniteClosureContent.present CF b)
    (FiniteClosureContent.present CF a) R.events.events
    (fun f hf => included R b a ba ⟨f,hf⟩)
    (fun f hf => by have := R.numericalPositive f hf; grind only)).2.1
  unfold Ostar rootRemaining at le
  exfalso
  grind only
end Events

section Synthesis
variable (R : RootReadout S G I P E)
local notation "Wspan" => HistoricalClosure.achievementSpan R.context
local notation "JointR" => HistoricalRoots.JointRealization R.A
  (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon
local notation "EligibleR" => HistoricalRoots.Eligible R.A R.stateAt R.horizon
local notation "ValidR" => T19.Derives R.A
  (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon

theorem joint_derives : ValidR JointR := by
  apply joint_source R.A Wspan R.stateAt R.horizon (R.roots.map Subtype.val) _ _ R.x
  · intro h
    exact R.nonempty (List.map_eq_nil_iff.mp h)
  · intro p
    constructor
    · intro h
      obtain ⟨r,_,e⟩ := List.mem_map.mp h
      exact e ▸ r.property
    · exact fun h => List.mem_map.mpr ⟨⟨p,h⟩,R.complete _,rfl⟩

/-- Absorption concerns fulfillment content. A former root need not be
operative at the new state. -/
theorem absorption (q : Normative.Claim S) (same : Normative.Equivalent q JointR)
    (p : G) (held : Lifecycle.RootsOn R.A R.stateAt R.horizon p)
    (poss : Facts.Possible R.A p) :
    Normative.Equivalent q (fun z => q z ∧ Achievement.Realized R.A.history Wspan p z) :=
  fun z => ⟨fun a => ⟨a,(same z).mp a p ⟨held,poss⟩⟩,And.left⟩

/-- DirectGeneration.Rule is the pre-existing STRONG reading, not mere
ability. The identity of the generated goal is existential. -/
theorem generated_joint (content : G → Normative.Claim S) (y : S)
    (generate : DirectGeneration.Rule R.A content ValidR y) :
    ∃ star, R.A.root y star ∧ R.N.ought R.x (content star) ∧
      Normative.Equivalent (content star) JointR ∧
      (∀ z, content star z ↔ ∀ e, factor R e z) ∧
      (∀ p, EligibleR p → Normative.Equivalent (content star)
        (fun z => content star z ∧ Achievement.Realized R.A.history Wspan p z)) ∧
      (∀ z, content star z ↔ rootRemaining R z = 0) ∧
      GoalOrder.represents id (Ostar R) (factor R) := by
  have d := joint_derives R
  obtain ⟨star,root,eq⟩ := generate _ d
  have hn := T19.derivation_sound R.A R.N Wspan R.stateAt R.horizon R.rules R.x R.highest _ d
  exact ⟨star,root,(Normative.ought_equivalent _ _ _ _ eq).mpr hn,eq,
    fun z => (eq z).trans (joint_factors R z),
    fun p h => absorption R _ eq p h.1 h.2,
    fun z => (eq z).trans (joint_zero R z),physical_representation R⟩

/-- Physical progress read independently from accumulated events. -/
theorem value_identity (z : S) :
    rootAccumulated R z - rootAccumulated R (R.stage 0) =
      Ostar R z - Ostar R (R.stage 0) := by
  have h : rootAccumulated R z - rootAccumulated R (R.stage 0) =
      rootRemaining R (R.stage 0) - rootRemaining R z :=
    partition_balance R.weight
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) (R.stage 0))
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) z) R.events.events
  unfold Ostar
  grind only

theorem total_order (a b : S) :
    rootAccumulated R a ≤ rootAccumulated R b ↔ GoalOrder.incl id (factor R) a b := by
  rw [← physical_representation R a b]
  have := value_identity R a
  have := value_identity R b
  grind only
end Synthesis

section Preview
open FactualMeans OTransfer
variable (R : RootReadout S G I P E) (V : Meter) (d : Law B)
  (base : B → S) (k : B → Act → Law X) (hist : Act → B → X → Chain E)

/-- Estimate the displacement by the recursive event sum, with each
simulation using its own continuation. Not a chosen action or D7 score. -/
def gain (i n : Nat) (m : Act) :=
  estimate V (fun C => due C i n) (laws d k hist m)

def balanceAt (i n : Nat) (m : Act) :=
  estimate V (rootRemaining R) (push d base) - gain V d k hist i n m

theorem numerical (i n : Nat) (m : Act) :
    balanceAt R V d base k hist i n m =
    mean d (fun b => rootRemaining R (base b)) -
      (mean (laws d k hist m) (fun C => Q C (i+n)) -
       mean (laws d k hist m) (fun C => Q C i)) := by
  unfold balanceAt gain
  rw [estimate_mean,pushE,estimate_mean,← estimate_due V,
    meter_reads_gain _ _ (Nat.le_add_right i n)]

theorem trial_contrast (i n : Nat) (m a : Act)
    (init : ∀ u b x, Q (hist u b x) i = rootAccumulated R (base b)) :
    balanceAt R V d base k hist i n m - balanceAt R V d base k hist i n a =
      mean (laws d k hist a) (fun C => Q C (i+n)) -
      mean (laws d k hist m) (fun C => Q C (i+n)) := by
  rw [numerical,numerical,initial_mean d k hist (fun b => rootAccumulated R (base b)) i init,
    initial_mean d k hist (fun b => rootAccumulated R (base b)) i init]
  grind only

/-- In a replay of the actual record the same construction recovers U.
This test does not require a trial to be a replay. -/
theorem actual_calibration (i n : Nat) :
    balanceAt R V (point ()) (fun _ => R.stage i)
      (fun _ (_ : Unit) => point ()) (fun _ _ _ => rootChain R) i n () =
        rootRemaining R (R.stage (i+n)) := by
  rw [numerical,pointE,root_stage,root_stage]
  unfold laws
  rw [tower,tower,pointE,pointE,pushE,pushE,pointE,pointE]
  have := (factual_direction (rootChain R) (Nat.le_add_right i n)).1
  grind only
end Preview
end
end ATI.Reconstruction.HistoricalReversal

namespace ATI.Reconstruction.HistoricalReversal
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis OTransfer
noncomputable section
variable {S G I P E B X Act : Type} (R : RootReadout S G I P E)
  (T : G → Normative.Claim S) (p : G)
  (identityP : Normative.Equivalent (T p) (HistoricalRoots.JointRealization R.A
    (HistoricalClosure.achievementSpan R.context) R.stateAt R.horizon))

/- Even separately supplied thresholds are fixed by preserving the joint
target at the common information state. No trial history enters this test. -/
include identityP in
theorem reference_unique (V : Meter) (d : Law S) (a : Rat) :
    Normative.Equivalent (T p) (fun y => OPhysical.advance R V d y = a) ↔
      a = estimate V (rootRemaining R) d := by
  rw [← OPhysical.only_threshold R V V d a]
  have eq : ∀ y, T p y ↔ rootRemaining R y = 0 := fun y =>
    (identityP y).trans (joint_zero R y)
  unfold Normative.Equivalent
  simp only [eq]

/- A threshold is tested against the common historical target, and the
subtracted term is metered directly from trial events. The two operations
remain visible; no forecast is required to be a state in the known history. -/
include identityP in
theorem report_unique (V : Meter) (d : Law B) (base : B → S)
    (k : B → Act → Law X) (hist : Act → B → X → Chain E) (i n : Nat)
    (a : Act → Rat)
    (test : ∀ m, Normative.Equivalent (T p)
      (fun y => OPhysical.advance R V (push d base) y = a m)) (m : Act) :
    a m - V.v (eventRows (laws d k hist m) i (i+n)) =
    balanceAt R V d base k hist i n m := by
  rw [(reference_unique R T p identityP V _ _).mp (test m),FactualMeans.estimate_due]
  unfold balanceAt gain
  rw [estimate_mean V (fun C => FactualMeans.due C i n)]

/- Actual start and end are not input to this theorem. -/
include identityP in
theorem report_contrast (V : Meter) (d : Law B) (base : B → S)
    (k : B → Act → Law X) (hist : Act → B → X → Chain E) (i n : Nat)
    (a : Act → Rat)
    (test : ∀ m, Normative.Equivalent (T p)
      (fun y => OPhysical.advance R V (push d base) y = a m))
    (init : ∀ u b x, Q (hist u b x) i = rootAccumulated R (base b))
    (m l : Act) :
    (a m - V.v (eventRows (laws d k hist m) i (i+n))) -
    (a l - V.v (eventRows (laws d k hist l) i (i+n))) =
    mean (laws d k hist l) (fun C => Q C (i+n)) -
    mean (laws d k hist m) (fun C => Q C (i+n)) := by
  rw [report_unique R T p identityP V d base k hist i n a test m,
      report_unique R T p identityP V d base k hist i n a test l]
  exact trial_contrast R V d base k hist i n m l init

end
end ATI.Reconstruction.HistoricalReversal
#print axioms ATI.Reconstruction.HistoricalReversal.joint_source
#print axioms ATI.Reconstruction.HistoricalReversal.joint_ought
#print axioms ATI.Reconstruction.HistoricalReversal.activation
#print axioms ATI.Reconstruction.HistoricalReversal.reversal
#print axioms ATI.Reconstruction.HistoricalReversal.route
#print axioms ATI.Reconstruction.HistoricalReversal.direct_reversal
#print axioms ATI.Reconstruction.HistoricalReversal.joint_factors
#print axioms ATI.Reconstruction.HistoricalReversal.joint_zero
#print axioms ATI.Reconstruction.HistoricalReversal.historical_cut
#print axioms ATI.Reconstruction.HistoricalReversal.included
#print axioms ATI.Reconstruction.HistoricalReversal.no_loss
#print axioms ATI.Reconstruction.HistoricalReversal.physical_representation
#print axioms ATI.Reconstruction.HistoricalReversal.joint_derives
#print axioms ATI.Reconstruction.HistoricalReversal.absorption
#print axioms ATI.Reconstruction.HistoricalReversal.generated_joint
#print axioms ATI.Reconstruction.HistoricalReversal.value_identity
#print axioms ATI.Reconstruction.HistoricalReversal.total_order
#print axioms ATI.Reconstruction.HistoricalReversal.numerical
#print axioms ATI.Reconstruction.HistoricalReversal.trial_contrast
#print axioms ATI.Reconstruction.HistoricalReversal.actual_calibration
#print axioms ATI.Reconstruction.HistoricalReversal.reference_unique
#print axioms ATI.Reconstruction.HistoricalReversal.report_unique
#print axioms ATI.Reconstruction.HistoricalReversal.report_contrast
