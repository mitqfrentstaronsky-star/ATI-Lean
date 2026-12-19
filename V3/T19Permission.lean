import V3.T19Verdict

/- Distinguish the least forward relation, possible permission under
   extensions, and historical implementation. No changes to D7. -/
namespace ATI.Reconstruction.HistoricalReversal.Process.Permission
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Joint
noncomputable section
variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)
abbrev Rel (A : Type) := Form A → Form A → Prop

/-- Positive rules only. No comparison of expected values in the premises.
    Scope: steps of the SAME forecast question, on either side. -/
structure Closed (D : Rel Act) : Prop where
  seed : ∀ a b k t, 0 < k → historicalBetter R a b →
    D (.num (k * Ostar R a + t)) (.num (k * Ostar R b + t))
  left : ∀ u v w, Step r u v → D v w → D u w
  right : ∀ u v w, Step r u v → D w v → D w u

def proofRel (u v : Form Act) := ∃ z, Derivation R r u v z ∧ z

theorem closed_proof : Closed R r (proofRel R r) := by
  constructor
  · intro a b k t hk h
    exact ⟨_,.fact a b k t hk,h⟩
  · rintro u v w s ⟨z,d,h⟩
    exact ⟨z,.left s d,h⟩
  · rintro u v w s ⟨z,d,h⟩
    exact ⟨z,.right s d,h⟩

theorem least {D : Rel Act} (c : Closed R r D) {u v : Form Act}
    (p : proofRel R r u v) : D u v := by
  obtain ⟨z,d,h⟩ := p
  induction d with
  | fact a b k t hk => exact c.seed a b k t hk h
  | left s _ ih => exact c.left _ _ _ s (ih h)
  | right s _ ih => exact c.right _ _ _ s (ih h)

def forcedByRules (m n : Act) :=
  ∀ D, Closed R r D → D (.ask m) (.ask n)

theorem intersection (m n : Act) :
    forcedByRules R r m n ↔ warranted R r m n :=
  ⟨fun h => h _ (closed_proof R r),fun p _ c => least R r c p⟩

theorem direction (op : OpenCut R) (m n : Act) :
    forcedByRules R r m n ↔ eventReport r n < eventReport r m := by
  rw [intersection,generated_order R r op,← physical_advance_iff]

def ruleNorm : ForwardNorm S Act := jointV R (forcedByRules R r)
def permitted (c : Act) := LocalCompliance (ruleNorm R r) r.represented c

theorem norm_equivalence (op : OpenCut R) :
    R.N.ought R.x (jointContent R) ∧
    EquivalentOn r.represented (ruleNorm R r) (descentV R r) :=
  ⟨Identity.source R, fun y => joint_zero R y,fun m n _ _ =>
    (intersection R r m n).trans (generated_order R r op m n)⟩

theorem permission_iff (op : OpenCut R) (c : Act) :
    permitted R r c ↔ GeneralChoice.Top r.represented (eventReport r) c := by
  rw [← GeneralChoice.governed_iff_top]
  change (r.represented c ∧ ¬ ∃ m, r.represented m ∧ forcedByRules R r m c) ↔ _
  simp only [direction R r op, GeneralChoice.Governed]

theorem minimum_iff (op : OpenCut R) (c : Act) :
    permitted R r c ↔ r.represented c ∧
      ∀ m, r.represented m → forecastRemaining R r c ≤ forecastRemaining R r m := by
  change (r.represented c ∧ ¬ ∃ m, r.represented m ∧ forcedByRules R r m c) ↔ _
  simp only [intersection,generated_order R r op]
  grind

/- At a fixed decision, keep the prerequisite check explicit. -/
variable (g : D7Action.Goal Out) (d : D7Action.Decision Act Out)
def Supported :=
  ∃ dom : D7Action.PurposeDominance g d, ∃ D, Closed R r D ∧
    ∀ m n, d.represented m → d.represented n →
      (dom.advances m n ↔ D (.ask m) (.ask n))

theorem possible_d7 (sync : ∀ m, d.represented m ↔ r.represented m) :
    Supported R r g d ↔ D7Action.Respects g d ∧ permitted R r d.selected := by
  constructor
  · rintro ⟨dom,D,h,same⟩
    refine ⟨dom.respects_condition,(sync _).mp d.selected_represented,?_⟩
    rintro ⟨m,hm,better⟩
    have md := (sync m).mpr hm
    exact dom.strict_direction m _ md d.selected_represented
      ((same m _ md d.selected_represented).mpr (better D h)) rfl
  · rintro ⟨ok,_,no⟩
    let dom : D7Action.PurposeDominance g d := {
      respects_condition := ok
      advances := warranted R r
      strict_direction := by
        intro a b ha _ more eq
        subst b
        exact no ⟨a,(sync _).mp ha,(intersection R r _ _).mpr more⟩
    }
    exact ⟨dom,proofRel R r,closed_proof R r,fun _ _ _ _ => Iff.rfl⟩

theorem d7_iff (op : OpenCut R) (sync : ∀ m, d.represented m ↔ r.represented m) :
    Supported R r g d ↔ D7Action.Respects g d ∧
      GeneralChoice.Top r.represented (eventReport r) d.selected := by
  rw [possible_d7 R r g d sync,permission_iff R r op]

/-- No command, full-law alignment or behavioral premise. -/
theorem all_options (op : OpenCut R)
    (common : ∀ m, r.represented m →
      mean (records r m) (fun C => Q C r.start) = past R r) (c : Act) :
    permitted R r c ↔ GeneralChoice.Top r.represented (Joint.total r) c := by
  rw [permission_iff R r op]
  constructor
  · rintro ⟨hc,top⟩
    refine ⟨hc,?_⟩
    intro m hm
    rw [total_split R r m (common m hm),total_split R r c (common c hc)]
    have := top m hm
    grind only
  · rintro ⟨hc,top⟩
    refine ⟨hc,?_⟩
    intro m hm
    have h := top m hm
    rw [total_split R r m (common m hm),total_split R r c (common c hc)] at h
    grind only

/-- The entire permitted set reaches zero once one permitted reference
    has aligned full-window law. No distributional identity for other ties. -/
theorem zero_set (op : OpenCut R)
    (common : ∀ m, r.represented m →
      mean (records r m) (fun C => Q C r.start) = past R r)
    (a : Act → T19Closure.Rows)
    (neutral : ∀ m, sameLaw (a m)
      (table (startLaw r) (fun y => rootRemaining R y + rootAccumulated R y)))
    (c : Act) (ok : permitted R r c)
    (coverage : sameLaw (a c) (table (records r c) (endRead r))) :
    ∀ m, r.represented m →
      forecastRemaining R r m = r.meter.v (a m) - Joint.total r m ∧
      0 ≤ forecastRemaining R r m ∧
      (permitted R r m ↔ forecastRemaining R r m = 0) := by
  have link : full R r = Joint.total r c :=
    (query R r a neutral c).symm.trans (r.meter.invariant _ _ coverage)
  have val (m : Act) (hm : r.represented m) :
      forecastRemaining R r m = full R r - Joint.total r m := by
    unfold forecastRemaining balanceAt
    rw [← eventReport_eq_gain, total_split R r m (common m hm)]
    have k := full_split R r
    unfold startLaw at k
    rw [k]
    grind only
  have best := (all_options R r op common c).mp ok
  intro m hm
  rw [query R r a neutral m,val m hm,link,all_options R r op common m]
  have h := best.2 m hm
  refine ⟨rfl,by grind only,?_,?_⟩
  · intro t
    have := t.2 c best.1
    grind only
  · intro e
    refine ⟨hm,?_⟩
    intro n hn
    have := best.2 n hn
    grind only

/-- Definitional audit. An extensional call witness can be rebuilt from
    output equality. Hence it cannot identify the internal causal trace. -/
theorem uses_iff (G : (Act → Rat) → Act) (v : Act → Rat) (c : Act) :
    GeneralChoice.Uses G v c ↔ c = G v := by
  constructor
  · exact GeneralChoice.same_command
  · rintro rfl
    exact .applyScore v rfl

/- Audit whether merely possessing SOME extension adds information.
   Query pairs have no outgoing obligations in the backwards calculus. -/
def ExtendsToRules (A : Act → Act → Prop) :=
  ∃ D, Closed R r D ∧ ∀ m n, r.represented m → r.represented n →
    (A m n ↔ D (.ask m) (.ask n))

def extra (A : Act → Act → Prop) (u v : Form Act) : Prop :=
  ∃ a b, u = .ask a ∧ v = .ask b ∧ A a b

theorem no_target_query {u v : Form Act} (h : Step r u v) (a : Act) :
    v ≠ .ask a := by cases h <;> intro k <;> cases k

theorem extension_cost (A : Act → Act → Prop) :
    ExtendsToRules R r A ↔ ∀ m n, r.represented m → r.represented n →
      warranted R r m n → A m n := by
  constructor
  · rintro ⟨D,h,e⟩ m n hm hn w
    exact (e m n hm hn).mpr (least R r h w)
  · intro h
    let D : Rel Act := fun u v => proofRel R r u v ∨ extra A u v
    have k := closed_proof R r
    have d : Closed R r D := by
      constructor
      · intro a b t u pos better
        exact Or.inl (k.seed a b t u pos better)
      · intro u v w s q
        rcases q with p|⟨a,b,e,_,_⟩
        · exact Or.inl (k.left u v w s p)
        · exact (no_target_query r s a e).elim
      · intro u v w s q
        rcases q with p|⟨a,b,_,e,_⟩
        · exact Or.inl (k.right u v w s p)
        · exact (no_target_query r s b e).elim
    refine ⟨D,d,?_⟩
    intro m n hm hn
    refine ⟨fun q => Or.inr ⟨m,n,rfl,rfl,q⟩,?_⟩
    rintro (p|⟨a,b,e,k',w⟩)
    · exact h m n hm hn p
    · cases e; cases k'; exact w

theorem extension_iff (op : OpenCut R) (A : Act → Act → Prop) :
    ExtendsToRules R r A ↔ ∀ m n, r.represented m → r.represented n →
      eventReport r n < eventReport r m → A m n := by
  rw [extension_cost]
  simp only [generated_order R r op,← physical_advance_iff]

/-- Nonvacuity for finite menus. No default action outside the menu. -/
theorem finite_permission (op : OpenCut R) (ms : List Act) (ne : ms ≠ [])
    (scope : ∀ m, r.represented m ↔ m ∈ ms) : ∃ c, permitted R r c := by
  have pick (a : Act) (xs : List Act) :
      ∃ c, c ∈ a::xs ∧ ∀ m ∈ a::xs, eventReport r m ≤ eventReport r c := by
    induction xs generalizing a with
    | nil => exact ⟨a,by simp,by simp⟩
    | cons b bs ih =>
      obtain ⟨c,hc,best⟩ := ih b
      by_cases better : eventReport r c < eventReport r a
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with e|e
        · subst m; grind only
        · have := best m e
          grind only
      · refine ⟨c,List.mem_cons_of_mem _ hc,?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with e|e
        · subst m; grind only
        · exact best m e
  cases ms with
  | nil => exact (ne rfl).elim
  | cons a xs =>
    obtain ⟨c,hc,best⟩ := pick a xs
    exact ⟨c,(permission_iff R r op c).mpr
      ⟨(scope c).mpr hc,fun m hm => best m ((scope m).mp hm)⟩⟩

/-- Apply the post-update content identity to the least relation. -/
theorem self_rule (op : OpenCut R) (x : S) (star : G)
    (root : R.A.root x star)
    (idn : Normative.Equivalent (tokenDone R star) (jointContent R))
    (covered : ∃ t, R.horizon t ∧ R.stateAt t = x) :
    R.N.ought R.x (afterContent R x (tokenDone R)) ∧
    EquivalentOn r.represented
      (⟨afterContent R x (tokenDone R),forcedByRules R r⟩ : ForwardNorm S Act)
      (descentV R r) := by
  have poss : Facts.Possible R.A star := by
    obtain ⟨t,h,_,e⟩ := (idn _).mpr (factual_finish R)
    exact ⟨t,h,e⟩
  have eq : Normative.Equivalent (afterContent R x (tokenDone R)) (jointContent R) := by
    intro y
    refine ⟨fun h => (idn y).mp (h star root poss),?_⟩
    intro h p hp pp
    obtain ⟨i,hi,he⟩ := covered
    have hr : R.A.root (R.stateAt i) p := he.symm ▸ hp
    have el := HistoricalRoots.held_later_possible_root_is_eligible R.A R.stateAt R.horizon i p hi hr pp
    obtain ⟨t,⟨_,hw⟩,seen,hit⟩ := h p el
    exact ⟨t,(R.context.birth_scope p t).mpr hw.1,seen,hit⟩
  exact ⟨(Normative.ought_equivalent _ _ _ _ eq).mpr (Identity.source R),
    fun y => (eq y).trans (joint_zero R y),(norm_equivalence R r op).2.2⟩

#print axioms least
#print axioms intersection
#print axioms norm_equivalence
#print axioms permission_iff
#print axioms minimum_iff
#print axioms possible_d7
#print axioms d7_iff
#print axioms all_options
#print axioms zero_set
#print axioms uses_iff
#print axioms extension_cost
#print axioms extension_iff
#print axioms finite_permission
#print axioms self_rule
end
end ATI.Reconstruction.HistoricalReversal.Process.Permission
