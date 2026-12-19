import V3.T19PureChoice
import V3.T19NoDispersionVeto
import V3.T19SixNine

namespace ATI.Reconstruction.HistoricalReversal.Process.Applied.Demo
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open RootAuthority AuthorityUpdate Self WindowProof ProjectedSpan
open NoTruncationTrace WindowWitness WindowWitness.A
noncomputable section

/-- One actual, certified judgment on the original 1/2 example. -/
def finding : Finding A := ⟨risky,sure,true⟩

theorem valid_finding : Valid Example.src Check.noneCalled 0 trial finding :=
  show ∃ g, License Example.src Check.noneCalled 0 trial g (.ask risky) (.ask sure)
    from ⟨(),amount_license⟩

theorem weak_empty :
    Practical Example.src Check.noneCalled 0 trial [] ((team ()).advances 0) := by
  intro f hf
  contradiction

theorem cannot_ignore :
    ¬ Practical Example.src Check.noneCalled 0 trial [finding] ((team ()).advances 0) := by
  intro binds
  exact apply_yes Example.src Check.noneCalled 0 trial (p := team ()) (a := risky) (b := sure)
    binds List.mem_cons_self valid_finding True.intro ((causal 0 rfl).1 sure command.1)

theorem changed :
    ¬ AdvanceDefinition.Conforms (registered 0 (team ()) [finding]) 0 := by
  intro c
  have checked : Checked Example.src Check.noneCalled 0 trial [finding] := by
    intro f h
    obtain rfl := List.mem_singleton.mp h
    exact valid_finding
  have h := replay_practical Example.src Check.noneCalled 0 trial Check.original_consistent
    checked ((team ()).advances 0)
  rw [← registered_here 0 (team ())] at h
  exact apply_yes Example.src Check.noneCalled 0 trial (p := registered 0 (team ()) [finding])
    (a := risky) (b := sure) h List.mem_cons_self valid_finding True.intro (c sure command.1)

theorem risk_best : GeneralChoice.Top trial.represented (prior trial resolved) risky := by
  refine ⟨True.intro,?_⟩
  intro m _
  rw [prediction,prediction]
  cases m <;> decide +kernel

theorem exact_lottery (π : Law A) :
    returnQ trial resolved π ≤ 21/2 ∧ (returnQ trial resolved π = 21/2 ↔
      ∀ z ∈ π.rows, 0 < z.2 → z.1 = risky) := by
  have h := lottery_effect trial risk_best π (fun _ _ _ => True.intro)
  have e : prior trial resolved risky = 21/2 := (prediction risky).trans values.2.2.1
  rw [e] at h
  refine ⟨h.1,h.2.2.trans ?_⟩
  constructor
  · intro all z hz pos
    have k := (all z hz pos).2 risky True.intro
    rw [prediction,prediction] at k
    revert k
    cases z.1 <;> decide +kernel
  · intro all z hz pos
    rw [all z hz pos]
    exact risk_best

variable (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)

def coin : Law Bool :=
  ⟨[(false,1-p),(true,p)],by
      change (1-p)+(p+0)=1
      grind only,
    by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> simp only <;> grind only⟩

/-- Change only the forecast probabilities, preserving all branch records. -/
def varying := { trial with kernel := fun _ _ => coin p lo hi }

theorem prior_at (a : A) :
    prior (varying p lo hi) resolved a = (1-p)*pay a false + p*pay a true := by
  rw [total_amount]
  unfold Joint.total
  rw [estimate_mean]
  unfold records laws
  rw [tower]
  simp only [varying,trial,pushE,pointE]
  change mean (coin p lo hi) (fun z => Q (casesOf a z) 1) = _
  have eq : (fun z => Q (casesOf a z) 1) = pay a := funext fun z => (raw a z).2.1
  rw [eq]
  change (1-p)*pay a false + (p*pay a true+0) = _
  rw [Rat.add_zero]

theorem payoffs :
    prior (varying p lo hi) resolved low = 6 ∧
    prior (varying p lo hi) resolved sure = 9 ∧
    prior (varying p lo hi) resolved risky = 6+9*p := by
  simp only [prior_at,pay,ite_true,Bool.false_eq_true,ite_false]
  grind

theorem turning_point :
    let q := prior (varying p lo hi) resolved
    (q sure < q risky ↔ 1/3 < p) ∧ (q sure = q risky ↔ p = 1/3) ∧
    (q risky < q sure ↔ p < 1/3) := by
  dsimp only
  obtain ⟨_,s,k⟩ := payoffs p lo hi
  rw [s,k]
  have h : 9 * ((1:Rat)/3) = 3 := by decide +kernel
  grind only

/-- This is an internal probability change, not randomization of the command. -/
theorem normative_switch :
    let r := varying p lo hi
    (Permission.permitted Example.src r sure ↔ p ≤ 1/3) ∧
    (Permission.permitted Example.src r risky ↔ 1/3 ≤ p) ∧
    ¬ Permission.permitted Example.src r low := by
  let r := varying p lo hi
  have pre : Prefix r r.represented 0 := by
    intro a _
    unfold records laws
    rw [tower]
    simp only [r,varying,trial,pushE,pointE]
    change mean (coin p lo hi) (fun z => Q (casesOf a z) 0) = 0
    rw [show (fun z => Q (casesOf a z) 0) = (fun _ => 0) from funext fun z => (raw a z).1,fixed]
  have test (a : A) : Permission.permitted Example.src r a ↔
      GeneralChoice.Top r.represented (prior r resolved) a :=
    (Permission.permission_iff Example.src r Example.open_cut a).trans (top_prior_iff r pre a).symm
  dsimp only
  rw [test sure,test risky,test low]
  obtain ⟨l,s,k⟩ := payoffs p lo hi
  change prior r resolved low = 6 at l
  change prior r resolved sure = 9 at s
  change prior r resolved risky = 6+9*p at k
  have h : 9 * ((1:Rat)/3) = 3 := by decide +kernel
  constructor
  · constructor
    · intro t
      have v := t.2 risky True.intro
      grind only
    · intro le
      refine ⟨True.intro,?_⟩
      intro a _
      cases a <;> grind only
  · constructor
    · constructor
      · intro t
        have v := t.2 sure True.intro
        grind only
      · intro le
        refine ⟨True.intro,?_⟩
        intro a _
        cases a <;> grind only
    · intro t
      have v := t.2 sure True.intro
      grind only

/-- Same two equally probable cases. The old dispersion score fails both
    L-MC tests when offered as an instrument for the original quantity. -/
def score (u v : Rat) := price [(1/2,u),(1/2,v)]

theorem dispersion_breaks_lmc :
    score 0 1 = 1/3 ∧ score 0 1 ≠ 1/2 ∧
    score 6 15 + score 15 6 = 18 ∧ score (6+15) (15+6) = 21 ∧
    score 6 15 + score 15 6 ≠ score (6+15) (15+6) := by decide +kernel

theorem no_penalty_reading (T : Indicator.Rule (records trial risky).rows) :
    T.run (Indicator.sample _ (d10 trial resolved risky)) = 21/2 ∧
    T.run (Indicator.sample _ (d10 trial resolved risky)) ≠ v risky := by
  have e : T.run (Indicator.sample _ (d10 trial resolved risky)) = prior trial resolved risky := by
    rw [Indicator.unique]
    let V : Instruments trial := fun a => Indicator.standard (records trial a).rows
    rw [← prior_unique trial V resolved risky,eval_eq]
    rfl
  rw [e,prediction]
  decide +kernel

/-- The old example keeps its predictions and its original ranking as input.
    Apply all the certified comparisons before looking at any command. -/
theorem repaired_round :
    ∃ L, Checked Example.src Check.noneCalled 0 trial L ∧
      (∀ V : Meter, Value.Represents (registered 0 (team ()) L) 0
        (fun a => V.v (display (agency.predicts 0 a)))) ∧
      (∀ c, Permits (registered 0 (team ()) L) 0 c ↔ c = risky) := by
  obtain ⟨L,h,_,rep,per⟩ := predecision Example.src Check.noneCalled 0 trial
    team actualAt () updated.content Check.original_consistent Example.open_cut
    (b := 0) (fun a _ => base a) [low,sure,risky]
    (by intro a; change True ↔ _; cases a <;> simp) model_law
  refine ⟨L,h,rep,?_⟩
  intro c
  rw [per]
  constructor
  · intro k
    have h := k.2.2 risky True.intro
    rw [prediction,prediction] at h
    revert h
    cases c <;> decide +kernel
  · rintro rfl
    exact ⟨True.intro,risk_best⟩

/-- Two certain means. The issuer is not consulted for this comparison. -/
theorem two_certain :
    ∃ L, Checked Example.src Check.noneCalled 0 SixNine.two L ∧
      (∀ c, Permits (registered 0 (SixNine.family ()) L) 0 c ↔ c = sure) := by
  obtain ⟨L,h,_,_,per⟩ := predecision Example.src Check.noneCalled 0 SixNine.two
    SixNine.family actualAt () SixNine.original Check.original_consistent Example.open_cut
    (b := 0) (fun a _ => base a) [low,sure]
    (by intro a; change a ≠ risky ↔ _; cases a <;> simp) SixNine.forecasts
  refine ⟨L,h,?_⟩
  intro c
  rw [per]
  constructor
  · rintro ⟨_,hc,t⟩
    have h := t sure (by exact nofun)
    change c ≠ risky at hc
    change prior trial resolved sure ≤ prior trial resolved c at h
    rw [prediction,prediction] at h
    revert hc h
    cases c <;> decide +kernel
  · rintro rfl
    refine ⟨True.intro,by exact nofun,?_⟩
    intro a ha
    change a ≠ risky at ha
    change prior trial resolved a ≤ prior trial resolved sure
    rw [prediction,prediction]
    revert ha
    cases a <;> decide +kernel
end
end ATI.Reconstruction.HistoricalReversal.Process.Applied.Demo
