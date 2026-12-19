import V3.T19DirectRead

/- Evaluate the constitutive realization of the original root on one
   factual history. No forecasts, utilities or comparisons of acts occur
   in the factorization or in the order theorem. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.Realization
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity
noncomputable section
variable {S G I P E Act Out Z : Type}
variable (R : RootReadout S G I P E)

abbrev Parts := { e // e ∈ R.events.events }
abbrev Status := Parts R → Prop
def status (y : S) : Status R := fun e => factor R e y
def within (a b : Status R) := ∀ e, a e → b e

theorem order (a b : S) :
    within R (status R a) (status R b) ↔ rootAccumulated R a ≤ rootAccumulated R b := by
  change GoalOrder.incl id (factor R) a b ↔ _
  rw [← physical_representation R a b]
  have h := balance R a b
  unfold Ostar
  grind only

theorem same (a b : S) :
    status R a = status R b ↔ rootAccumulated R a = rootAccumulated R b := by
  have u := order R a b
  have v := order R b a
  constructor
  · intro e
    have h := u.mp (by rw [e]; exact fun _ p => p)
    have k := v.mp (by rw [e]; exact fun _ p => p)
    grind only
  · intro e
    have h := u.mpr (by grind only)
    have k := v.mpr (by grind only)
    exact funext (fun i => propext ⟨h i,k i⟩)

/- Restoration is relative to R. It is exact on the attained range.
   There is deliberately no assertion about unattained means. -/
def restore (z : Rat) : Status R :=
  fun e => ∃ y, rootAccumulated R y = z ∧ status R y e
theorem restored (a : S) : restore R (rootAccumulated R a) = status R a := by
  funext e
  apply propext
  constructor
  · rintro ⟨y,eq,hy⟩
    rw [(same R y a).mpr eq] at hy
    exact hy
  · exact fun h => ⟨a,rfl,h⟩

def byAmount (J : Status R → Status R → Z) (u v : Rat) : Z :=
  J (restore R u) (restore R v)

theorem factorization (J : Status R → Status R → Z) (a b : S) :
    J (status R a) (status R b) =
      byAmount R J (rootAccumulated R a) (rootAccumulated R b) := by
  rw [byAmount,restored,restored]

theorem unique_on_range (J : Status R → Status R → Z) (g : Rat → Rat → Z)
    (ok : ∀ a b, J (status R a) (status R b) = g (rootAccumulated R a) (rootAccumulated R b))
    (a b : S) :
    g (rootAccumulated R a) (rootAccumulated R b) =
      byAmount R J (rootAccumulated R a) (rootAccumulated R b) :=
  (ok a b).symm.trans (factorization R J a b)

/- Tests of realization: established by full achievement and preserved
   when more of the constitutive factors have occurred. No quantity
   appears in these hypotheses. -/
def PartTest (C : Status R → Prop) :=
  C (fun _ => True) ∧ ∀ u v, within R u v → C u → C v
def covers (a b : S) :=
  ∀ C, PartTest R C → C (status R b) → C (status R a)

theorem recovered_tests (a b : S) :
    covers R a b ↔ within R (status R b) (status R a) := by
  constructor
  · intro h e
    exact h (fun u => u e) ⟨True.intro,fun _ _ sub => sub e⟩
  · exact fun h _ ok => ok.2 _ _ h

theorem progress_iff (a b : S) :
    (covers R a b ∧ ¬ covers R b a) ↔ rootAccumulated R b < rootAccumulated R a := by
  rw [recovered_tests,recovered_tests,order,order]
  grind only

theorem profile_iff (a b : S) :
    (∀ C, PartTest R C → (C (status R a) ↔ C (status R b))) ↔
      rootAccumulated R a = rootAccumulated R b := by
  rw [← same]
  constructor
  · intro h
    exact funext (fun e => propext (h (fun u => u e) ⟨True.intro,fun _ _ sub => sub e⟩))
  · intro e C _
    rw [e]

theorem factual_judge (a b : S) :
    historicalBetter R a b ↔ (covers R a b ∧ ¬ covers R b a) := by
  rw [recovered_tests,recovered_tests]
  rfl

variable {M : PurposeStructure.Model S Act Out}
variable (goals : G → AdvancePurpose M) (read : S → Out) (x : S) (star : G)

theorem self_realization (ad : AdoptedJoint R goals read x star)
    (token : Normative.Equivalent (contentOf goals read x star) (tokenDone R star))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    R.N.ought R.x (tokenDone R star) ∧
    (∀ y, tokenDone R star y ↔ rootAccumulated R y = rootAccumulated R (R.stage R.finish)) ∧
    (∀ C, PartTest R C →
      Normative.Equivalent (tokenDone R star)
        (fun y => tokenDone R star y ∧ C (status R y)) ∧
      R.N.ought R.x (fun y => tokenDone R star y ∧ C (status R y))) ∧
    (∀ a b, (covers R a b ∧ ¬ covers R b a) ↔ rootAccumulated R b < rootAccumulated R a) := by
  obtain ⟨_,_,_,ought⟩ := self_without_sole R goals read x star ad token covered
  have j (y : S) : tokenDone R star y ↔ jointContent R y := (token y).symm.trans (ad.2 y)
  refine ⟨ought,fun y => (j y).trans (full R y),?_,progress_iff R⟩
  intro C ok
  have eq : Normative.Equivalent (tokenDone R star)
      (fun y => tokenDone R star y ∧ C (status R y)) := by
    intro y
    refine ⟨fun p => ⟨p,?_⟩,And.left⟩
    have all := (joint_factors R y).mp ((j y).mp p)
    exact ok.2 _ _ (fun e _ => all e) ok.1
  exact ⟨eq,(Normative.ought_equivalent _ _ _ _ eq).mp ought⟩

/- A Boolean completion flag alone cannot support this distinction. -/
theorem boolean_loss (a b : S) (ha : ¬ jointContent R a) (hb : ¬ jointContent R b)
    (h : historicalBetter R a b) :
    (jointContent R a ↔ jointContent R b) ∧
    ∃ C, PartTest R C ∧ C (status R a) ∧ ¬ C (status R b) := by
  refine ⟨by grind only,?_⟩
  have miss := ((factual_judge R a b).mp h).2
  apply Classical.byContradiction
  intro no
  exact miss (fun C hc yes => Classical.byContradiction (fun bad => no ⟨C,hc,yes,bad⟩))


/- Extension of the DIRECTION only. No profile is restored at an
   unattained mean. All assessments are tests on the original source. -/
def Apply (u v : Rat) :=
  ∃ a b : S, ∃ k : Rat, 0 < k ∧
    u-v = k * (rootAccumulated R a - rootAccumulated R b) ∧
    covers R a b ∧ ¬ covers R b a

theorem change (a b : S) :
    changeOf R a b = rootAccumulated R a - rootAccumulated R b := by
  have h := balance R b a
  unfold changeOf Ostar
  grind only

theorem extension (op : OpenCut R) (u v : Rat) : Apply R u v ↔ v < u := by
  constructor
  · rintro ⟨a,b,k,hk,w,p⟩
    have pos := (progress_iff R a b).mp p
    have := mulpos hk (show 0 < rootAccumulated R a - rootAccumulated R b by grind only)
    grind only
  · intro lt
    obtain ⟨a,b,k,t,hk,f,g⟩ := coordinates R op u v
    have e : u-v = k * (rootAccumulated R a-rootAccumulated R b) := by
      rw [← change R a b]
      unfold changeOf
      grind
    refine ⟨a,b,k,hk,e,(progress_iff R a b).mpr ?_⟩
    apply Classical.byContradiction
    intro no
    have := Rat.mul_le_mul_of_nonneg_left
      (show rootAccumulated R a - rootAccumulated R b ≤ 0 by grind only)
      (show 0 ≤ k by grind only)
    grind

theorem restrict (op : OpenCut R) (a b : S) :
    Apply R (rootAccumulated R a) (rootAccumulated R b) ↔ historicalBetter R a b := by
  rw [extension R op,factual_judge,progress_iff]

theorem unique_direction (op : OpenCut R) (J : Rat → Prop)
    (src : ∀ a b, J (rootAccumulated R a-rootAccumulated R b) ↔
      (covers R a b ∧ ¬ covers R b a))
    (unit : ∀ d k : Rat, 0 < k → (J (k*d) ↔ J d)) (u v : Rat) :
    J (u-v) ↔ Apply R u v := by
  have dial : Dial R J := ⟨fun a b => by rw [change,src,factual_judge],unit⟩
  rw [identified_dial R op dial,extension R op]
  grind only

variable {B X Msg : Type} {r : PreviewRound S E B X Act} (L : DirectRead.Engine r Msg)

/- Use the original evaluator with the reported quantity as input.
   This computes the relation generated by that mechanism. -/
def assessed (m n : Act) :=
  Apply R (L.readout (L.predict m)) (L.readout (L.predict n))

theorem projected (op : OpenCut R) (m n : Act) :
    assessed R L m n ↔ forecastRemaining R r m < forecastRemaining R r n := by
  have a : L.readout (L.predict m) = eventReport r m := DirectRead.decoded L (.ask m)
  have b : L.readout (L.predict n) = eventReport r n := DirectRead.decoded L (.ask n)
  rw [assessed,extension R op,a,b,physical_advance_iff]

theorem generated_self (op : OpenCut R)
    (ad : AdoptedJoint R goals read x star)
    (token : Normative.Equivalent (contentOf goals read x star) (tokenDone R star))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    R.N.ought R.x (tokenDone R star) ∧
    EquivalentOn (M.present x)
      (⟨tokenDone R star, assessed R L⟩ : ForwardNorm S Act) (descentV R r) := by
  have result := self_realization R goals read x star ad token covered
  refine ⟨result.1,?_,fun m n _ _ => projected R L op m n⟩
  intro y
  exact (token y).symm.trans ((ad.2 y).trans (joint_zero R y))

/- Separate a held purpose with its own implementation from the
   constructed norm. No relation on arbitrary D7 engines is assumed
   to agree with assessed without identifying its input. -/
theorem actual (op : OpenCut R)
    (ad : AdoptedJoint R goals read x star)
    (d : DirectRead.direct L goals x star)
    (onSource : ∀ a b, L.judge a b ↔ Apply R (L.readout a) (L.readout b)) :
    BoundEquivalenceGoal R r goals read x star := by
  refine ⟨fun y => (ad.2 y).trans (joint_zero R y),?_⟩
  intro m n hm hn
  exact (d m n hm hn).trans ((onSource _ _).trans (projected R L op m n))


theorem same_judge_iff (op : OpenCut R) :
    (∀ a b, L.judge a b ↔ Apply R (L.readout a) (L.readout b)) ↔
    Calibrated R (DirectRead.test L) ∧ ¬ DirectRead.ExtraInput L := by
  constructor
  · intro h
    constructor
    · intro a b k t hk
      change L.judge (L.numeral (k * Ostar R a + t)) (L.numeral (k * Ostar R b + t)) ↔ _
      rw [h,L.decode,L.decode,extension R op]
      exact (sound R r (Derivation.fact a b k t hk)).symm
    · apply (DirectRead.exhaustive L).mp
      intro a b u v ea eb
      rw [h,h,ea,eb]
  · rintro ⟨cal,no⟩ a b
    have same := (DirectRead.exhaustive L).mpr no
    obtain ⟨f,g,k,t,hk,e,w⟩ := coordinates R op (L.readout a) (L.readout b)
    have eq := same a b (L.numeral (L.readout a)) (L.numeral (L.readout b))
      (L.decode _).symm (L.decode _).symm
    rw [eq,extension R op,e,w]
    exact (cal f g k t hk).trans (sound R r (Derivation.fact f g k t hk))

end
end ATI.Reconstruction.HistoricalReversal.Process.Realization
