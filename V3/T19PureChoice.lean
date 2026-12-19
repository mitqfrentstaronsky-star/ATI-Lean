import V3.T19PureLottery
import V3.T19LocalAuthority

/-!
Compare the normative theorem, what a particular agent has concluded,
and the order on which its D7 choice operates. No second numerical judge.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Applied
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open RootAuthority AuthorityUpdate Self WindowProof ProjectedSpan
noncomputable section

variable {S G I P E B X A O : Type} {M : PurposeStructure.Model S A O}
variable (R : RootReadout S G I P E) (calls : S → G → G → Prop) (x : S)
  (r : PreviewRound S E B X A)

/-- A common expected prefix. No identification of the continuations. -/
def Prefix (menu : A → Prop) (b : Rat) :=
  ∀ a, menu a → mean (records r a) (fun C => Q C r.start) = b

theorem prior_formula {menu : A → Prop} {b : Rat} (base : Prefix r menu b)
    {a : A} (ha : menu a) :
    prior r resolved a = b + eventReport r a := by
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  rw [←prior_unique r T,forward,base a ha]

theorem amount_order {menu : A → Prop} {b : Rat} (base : Prefix r menu b)
    {a c : A} (ha : menu a) (hc : menu c) :
    prior r resolved c < prior r resolved a ↔ eventReport r c < eventReport r a := by
  rw [prior_formula r base hc,prior_formula r base ha]
  grind only

theorem total_amount (a : A) : prior r resolved a = Joint.total r a := by
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  exact (prior_unique r T resolved a).symm.trans (closed_total r T a)

theorem top_prior_iff {menu : A → Prop} {b : Rat} (base : Prefix r menu b) (c : A) :
    GeneralChoice.Top menu (prior r resolved) c ↔ GeneralChoice.Top menu (eventReport r) c := by
  constructor
  · rintro ⟨hc,t⟩
    refine ⟨hc,?_⟩
    intro a ha
    have k := t a ha
    rw [prior_formula r base ha, prior_formula r base hc] at k
    grind only
  · rintro ⟨hc,t⟩
    refine ⟨hc,?_⟩
    intro a ha
    rw [prior_formula r base ha, prior_formula r base hc]
    have k := t a ha
    grind only

/-- No actual choice, acceptance or transcript in the theorem about what
    the existing comparison calculus permits. -/
theorem pure_optimum {b : Rat} (op : OpenCut R) (base : Prefix r r.represented b) (c : A) :
    Permission.permitted R r c ↔ r.represented c ∧
      ∀ π : Law A, Supported r.represented π → returnQ r resolved π ≤ prior r resolved c := by
  rw [Permission.permission_iff R r op,← top_prior_iff r base,
      best_against_lotteries r r.represented resolved]

theorem pure_exists {b : Rat} (op : OpenCut R) (base : Prefix r r.represented b)
    (ms : List A) (ne : ms ≠ []) (scope : ∀ m, r.represented m ↔ m ∈ ms) :
    ∃ c, Permission.permitted R r c ∧
      ∀ π : Law A, Supported r.represented π → returnQ r resolved π ≤ prior r resolved c := by
  obtain ⟨c,h⟩ := Permission.finite_permission R r op ms ne scope
  exact ⟨c,h,((pure_optimum R r op base c).mp h).2⟩

/-- Both positive and negative findings under pure P* trace to the same
    independent root, even when reported by a subordinate purpose. -/
theorem origin_of_answer (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    (up : Self.Updated R gs read x star)
    (ok : ¬ Der R (fun _ => False)) {f : Finding A} (h : Valid R calls x r f) :
    ∃ p, Trace R calls x star p ∧
      (if f.yes then License R calls x r p (.ask f.challenger) (.ask f.incumbent)
       else Refusal R calls x r p (.ask f.challenger) (.ask f.incumbent)) := by
  unfold Valid at h
  split at h
  · next hy =>
    obtain ⟨p,l⟩ := h
    exact ⟨p,(unique_origin R calls x star up.sole p).mp (erase R calls x r ok l).1,
      by rw [ite_eq_left hy]; exact l⟩
  · next hn =>
    obtain ⟨p,l⟩ := h
    exact ⟨p,(unique_origin R calls x star up.sole p).mp (erase_no R calls x r ok l).1,
      by rw [ite_eq_right hn]; exact l⟩

/-- Neutral about the answer sign. Challenges against the candidate suffice.
    Other losing acts need not have been compared to one another. -/
def Examined (L : Journal A) (menu : A → Prop) (c : A) :=
  ∀ m, menu m → m ≠ c → Answered R calls x r L m c

theorem no_ignored_gain {L : Journal A} {p : AdvancePurpose M} {m c : A}
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L (p.advances x))
    (answer : Answered R calls x r L m c)
    (hm : M.present x m)
    (better : eventReport r c < eventReport r m) :
    ¬ Permits p x c := by
  obtain ⟨s,mem,h⟩ := answer
  have yes := (truthful R calls x r ok h).mpr better
  subst s
  exact apply_yes R calls x r binds mem h hm

/-- The first result is about expected *advance*, without a prefix equality,
    a sign restriction on the decision balance or a numerical D7 evaluator. -/
theorem gain_max {L : Journal A} {p : AdvancePurpose M} {c : A}
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L (p.advances x))
    (answered : Examined R calls x r L (M.present x) c)
    (dom : AdvanceDefinition.Conforms p x) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  have permit := dom c sel
  refine ⟨permit.1,?_⟩
  intro m hm
  by_cases e : m = c
  · rw [e]; exact Rat.le_refl
  have no : ¬ eventReport r c < eventReport r m :=
    fun lt => no_ignored_gain R calls x r ok binds (answered m hm e) hm lt permit
  grind only

/-- Failure diagnostic. No menu coverage assumption. -/
theorem missed_comparison {L : Journal A} {p : AdvancePurpose M} {m c : A} {b : Rat}
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L (p.advances x))
    (dom : AdvanceDefinition.Conforms p x) (sel : M.selected x c)
    (base : Prefix r (M.present x) b) (hm : M.present x m)
    (lt : prior r resolved c < prior r resolved m) :
    ¬ Answered R calls x r L m c := by
  intro a
  have permit := dom c sel
  exact no_ignored_gain R calls x r ok binds a hm
    ((amount_order r base hm permit.1).mp lt) permit

/-- All questions answered gives the stronger pairwise conclusion. -/
theorem full_comparison (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    {L : Journal A} (up : Self.Updated R gs read x star)
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L ((gs star).advances x))
    (all : ∀ a b, M.present x a → M.present x b → Answered R calls x r L a b) :
    BoundEquivalenceGoal R r gs read x star := by
  apply (adopted_equivalence_iff R r gs read x star up.adopted).mpr
  exact fun a b ha hb => comparison R calls x r ok binds (all a b ha hb)

/-- Pure P* after adoption. Any actually issued command is constrained by
    the judgments reached in this round. The price of a lottery is computed
    on the flattened outcome law, using L-MC at both levels. -/
theorem pure_issued (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    {L : Journal A} {c : A} {b : Rat}
    (up : Self.Updated R gs read x star)
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L ((gs star).advances x))
    (answered : Examined R calls x r L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (gs star) x) (sel : M.selected x c)
    (base : Prefix r (M.present x) b) :
    R.N.ought R.x (Self.tokenDone R star) ∧
    (∀ f ∈ L, Valid R calls x r f → ∃ p, Trace R calls x star p ∧
      (if f.yes then License R calls x r p (.ask f.challenger) (.ask f.incumbent)
       else Refusal R calls x r p (.ask f.challenger) (.ask f.incumbent))) ∧
    GeneralChoice.Top (M.present x) (eventReport r) c ∧
    GeneralChoice.Top (M.present x) (prior r resolved) c ∧
    GeneralChoice.Top (M.present x) (Joint.total r) c ∧
    (∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m) ∧
    (∀ π : Law A, Supported (M.present x) π →
      returnQ r resolved π ≤ prior r resolved c ∧
      (returnQ r resolved π < prior r resolved c ↔
        ∃ z ∈ π.rows, 0 < z.2 ∧ prior r resolved z.1 < prior r resolved c) ∧
      (returnQ r resolved π = prior r resolved c ↔
        ∀ z ∈ π.rows, 0 < z.2 → GeneralChoice.Top (M.present x) (prior r resolved) z.1)) := by
  have gain := gain_max R calls x r ok binds answered dom sel
  have top := (top_prior_iff r base c).mpr gain
  refine ⟨(Self.self_application R gs read x star up).2.2.2.1,?_,gain,top,?_,?_,
    fun π inside => lottery_effect r top π inside⟩
  · intro f _ hf
    exact origin_of_answer R calls x r gs read star up ok hf
  · rw [show prior r resolved = Joint.total r from funext (total_amount r)] at top
    exact top
  · intro m hm
    have h := gain.2 m hm
    have no : ¬ forecastRemaining R r m < forecastRemaining R r c :=
      fun lt => by
        have k := (physical_advance_iff R r m c).mpr lt
        grind only
    grind only

/-- Direct procedure. The initial comparison table is arbitrary. A replay of
    verified judgments yields the practical instance so it need not be assumed.
    The same table is passed on to the original D7 relation. -/
def registered (x : S) (p : AdvancePurpose M) (L : Journal A) : AdvancePurpose M := by
  classical
  exact { p with advances := fun y => if y = x then replay (p.advances y) L else p.advances y }

theorem registered_here (p : AdvancePurpose M) (L : Journal A) :
    (registered x p L).advances x = replay (p.advances x) L := by simp [registered]

theorem registered_elsewhere {y : S} (ne : y ≠ x) (p : AdvancePurpose M) (L : Journal A) :
    (registered x p L).advances y = p.advances y := by simp [registered,ne]

theorem from_register {L : Journal A} {p : AdvancePurpose M} {c : A} {b : Rat}
    (ok : ¬ Der R (fun _ => False)) (checked : Checked R calls x r L)
    (answered : Examined R calls x r L (M.present x) c)
    (dom : AdvanceDefinition.Conforms (registered x p L) x) (sel : M.selected x c)
    (base : Prefix r (M.present x) b) :
    GeneralChoice.Top (M.present x) (prior r resolved) c := by
  have bind : Practical R calls x r L ((registered x p L).advances x) := by
    rw [registered_here]
    exact replay_practical R calls x r ok checked (p.advances x)
  exact (top_prior_iff r base c).mpr
    (gain_max R calls x r (p := registered x p L) ok bind answered dom sel)

/-- A fixed finite agenda, before any command is issued. Every initial
    comparison table yields the same strict order on the menu after replay. -/
theorem finite_round {star : G} {b : Rat}
    (root : R.A.root x star) (op : OpenCut R) (ok : ¬ Der R (fun _ => False))
    {menu : A → Prop} (base : Prefix r menu b) (ms : List A)
    (scope : ∀ m, menu m ↔ m ∈ ms) :
    ∃ L, Checked R calls x r L ∧
      L.map (fun f => (f.challenger,f.incumbent)) =
        ms.flatMap (fun a => ms.map (fun b => (a,b))) ∧
      (∀ a b, menu a → menu b → Answered R calls x r L a b) ∧
      ∀ D : A → A → Prop, ∀ a b, menu a → menu b →
        (replay D L a b ↔ prior r resolved b < prior r resolved a) := by
  obtain ⟨L,checked,eq,done⟩ := compile_questions R calls x r root op
    (ms.flatMap (fun a => ms.map (fun b => (a,b))))
  have full (a b : A) (ha : menu a) (hb : menu b) :
      Answered R calls x r L a b :=
    done a b (List.mem_flatMap.mpr ⟨a,(scope a).mp ha,
      List.mem_map.mpr ⟨b,(scope b).mp hb,rfl⟩⟩)
  refine ⟨L,checked,eq,full,?_⟩
  intro D a c ha hc
  exact (comparison R calls x r ok (replay_practical R calls x r ok checked D)
    (full a c ha hc)).trans (amount_order r base ha hc).symm

/-- Check the exact value of any finite action mixture on its own joint
    table. Both instruments are arbitrary L-MC instruments. -/
theorem any_meter {menu : A → Prop} {c : A} (top : GeneralChoice.Top menu (prior r resolved) c)
    (T : Instruments r) (π : Law A) (inside : Supported menu π)
    (W : Indicator.Rule (outcomes r resolved π).rows) :
    W.run (Indicator.sample _ id) ≤ evaluate r T (d10 r resolved) c ∧
    (W.run (Indicator.sample _ id) < evaluate r T (d10 r resolved) c ↔
      ∃ z ∈ π.rows, 0 < z.2 ∧ evaluate r T (d10 r resolved) z.1 <
                              evaluate r T (d10 r resolved) c) := by
  simp only [lmc_mixture,prior_unique]
  exact ⟨lottery_bound top π inside,strict_iff top π inside⟩

/-- Only positive conclusions need be applied for this necessity result.
    No constraint on whether the agent adds further comparisons to its table. -/
def AcceptsYes (L : Journal A) (D : A → A → Prop) :=
  Follows (fun f : Finding A => f ∈ L ∧ f.yes = true) (Valid R calls x r)
    (fun f d => d f.challenger f.incumbent) D

theorem positive_part {L : Journal A} {D : A → A → Prop}
    (binds : Practical R calls x r L D) : AcceptsYes R calls x r L D :=
  fun f h hf => (binds f h.1 hf).mpr h.2

/-- An arbitrary actual D7 decision. Only strict affirmative judgments
    already obtained by the agent constrain its comparisons in this result. -/
theorem d7_lmc {g : D7Action.Goal O} {d : D7Action.Decision A O}
    (dom : D7Action.PurposeDominance g d) {L : Journal A} {b : Rat}
    (ok : ¬ Der R (fun _ => False))
    (apply : AcceptsYes R calls x r L dom.advances)
    (answered : Examined R calls x r L d.represented d.selected)
    (base : Prefix r d.represented b) :
    GeneralChoice.Top d.represented (prior r resolved) d.selected ∧
      ∀ (T : Instruments r) (π : Law A), Supported d.represented π →
      ∀ W : Indicator.Rule (outcomes r resolved π).rows,
        W.run (Indicator.sample _ id) ≤ evaluate r T (d10 r resolved) d.selected ∧
        (W.run (Indicator.sample _ id) < evaluate r T (d10 r resolved) d.selected ↔
         ∃ z ∈ π.rows, 0 < z.2 ∧ evaluate r T (d10 r resolved) z.1 <
                                 evaluate r T (d10 r resolved) d.selected) := by
  have top : GeneralChoice.Top d.represented (prior r resolved) d.selected := by
    refine ⟨d.selected_represented,?_⟩
    intro a ha
    apply Classical.byContradiction
    intro bad
    have lt : prior r resolved d.selected < prior r resolved a := by grind only
    have ne : a ≠ d.selected := by rintro rfl; grind only
    obtain ⟨s,mem,h⟩ := answered a ha ne
    have y := (truthful R calls x r ok h).mpr
      ((amount_order r base ha d.selected_represented).mp lt)
    exact dom.strict_direction a d.selected ha d.selected_represented
      (apply _ ⟨mem,y⟩ h) rfl
  exact ⟨top,any_meter r top⟩

/-- On a presentation of the agent's own forecasts, L-MC recovers the
    D10 amount. Only the distribution of the represented quantity is shared. -/
theorem presented_amount {display : O → T19Closure.Rows}
    (law : Subdivision.ModelLaw (M := M) x r display resolved)
    (V : Meter) {a : A} (ha : M.present x a) :
    V.v (display (M.predicts x a)) = prior r resolved a := by
  have eq := V.invariant _ _ (law a ha)
  rw [eq,lmc]
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  rw [← prior_unique r T resolved a,eval_eq]
  rfl

/-- The original Value.Represents is now an output. We use the observations
    supplied by the decision model, with no assumptions about the initial
    ranking of the goal. Full pair coverage is only used for the full order. -/
theorem own_representation {L : Journal A} {p : AdvancePurpose M} {b : Rat}
    {display : O → T19Closure.Rows}
    (ok : ¬ Der R (fun _ => False))
    (binds : Practical R calls x r L (p.advances x))
    (all : ∀ a c, M.present x a → M.present x c → Answered R calls x r L a c)
    (base : Prefix r (M.present x) b)
    (law : Subdivision.ModelLaw (M := M) x r display resolved) (V : Meter) :
    Value.Represents p x (fun a => V.v (display (M.predicts x a))) := by
  intro a c ha hc
  dsimp only
  rw [presented_amount x r law V ha,presented_amount x r law V hc,amount_order r base ha hc]
  exact comparison R calls x r ok binds (all a c ha hc)

/-- Before selection: the finite record and the goal's strict comparison
    on the agent's predictions. The proof uses the existing rule derivations,
    never the choice of a candidate. Only the adopted purpose is updated. -/
theorem predecision (gs : G → AdvancePurpose M) (read : S → O) (star : G)
    {b : Rat} {display : O → T19Closure.Rows}
    (up : Self.Updated R gs read x star)
    (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (base : Prefix r (M.present x) b) (ms : List A)
    (scope : ∀ m, M.present x m ↔ m ∈ ms)
    (law : Subdivision.ModelLaw (M := M) x r display resolved) :
    ∃ L, Checked R calls x r L ∧
      (∀ a c, M.present x a → M.present x c → Answered R calls x r L a c) ∧
      (∀ V : Meter, Value.Represents (registered x (gs star) L) x
        (fun a => V.v (display (M.predicts x a)))) ∧
      (∀ c, Permits (registered x (gs star) L) x c ↔
        (gs star).purpose.directs x c ∧ GeneralChoice.Top (M.present x) (prior r resolved) c) := by
  obtain ⟨L,h,_,done,order⟩ := finite_round R calls x r up.adopted.1 op ok base ms scope
  have binds : Practical R calls x r L ((registered x (gs star) L).advances x) := by
    rw [registered_here]
    exact replay_practical R calls x r ok h _
  refine ⟨L,h,done,own_representation R calls x r (p := registered x (gs star) L)
      ok binds done base law,?_⟩
  intro c
  unfold Permits
  rw [registered_here]
  constructor
  · rintro ⟨hc,structural,none⟩
    refine ⟨structural,hc,?_⟩
    intro a ha
    have no : ¬ prior r resolved c < prior r resolved a :=
      fun lt => none ⟨a,ha,(order _ a c ha hc).mpr lt⟩
    grind only
  · rintro ⟨structural,hc,best⟩
    refine ⟨hc,structural,?_⟩
    rintro ⟨a,ha,better⟩
    have lt := (order _ a c ha hc).mp better
    have le := best a ha
    grind only
end
end ATI.Reconstruction.HistoricalReversal.Process.Applied
