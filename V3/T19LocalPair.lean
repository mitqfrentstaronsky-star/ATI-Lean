import V3.T19WholeWindow

namespace ATI.Reconstruction.HistoricalReversal.Process.LocalPair
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Realization EstimateFix.Conditional
noncomputable section

/- One operation on a normalized law. The rest is untouched. In particular
   no event is removed from an actual history. A zero-mass pair is allowed. -/
def Merge (d c : Law Rat) : Prop :=
  ∃ x p y q z tail, d.rows = (x,p)::(y,q)::tail ∧
    c.rows = (z,p+q)::tail ∧ (p+q)*z = p*x + q*y

def score (d : Law Rat) := mean d id
theorem physical {d c : Law Rat} (h : Merge d c) : score d = score c := by
  obtain ⟨x,p,y,q,z,t,a,b,k⟩ := h
  unfold score mean
  rw [a,b,Coupling.cons,Coupling.cons,Coupling.cons]
  simp only [id_eq]
  grind only

theorem shorten (d : Law Rat) (h : 1 < d.rows.length) :
    ∃ c, Merge d c ∧ c.rows.length < d.rows.length := by
  obtain ⟨x,p,y,q,t,e⟩ : ∃ x p y q t, d.rows = (x,p)::(y,q)::t := by
    cases k : d.rows with
    | nil => simp [k] at h
    | cons a t =>
      cases t with
      | nil => simp [k] at h
      | cons b t => exact ⟨a.1,a.2,b.1,b.2,t,rfl⟩
  have hp : 0 ≤ p := d.pos (x,p) (by rw [e]; simp)
  have hq : 0 ≤ q := d.pos (y,q) (by rw [e]; simp)
  let z := (p*x + q*y)/(p+q)
  have hz : (p+q)*z = p*x + q*y := by
    by_cases zero : p+q = 0
    · have a : p = 0 := by grind
      have b : q = 0 := by grind
      rw [a,b]; grind
    · rw [Rat.mul_comm]
      exact Rat.div_mul_cancel zero
  have hn := d.norm
  rw [e] at hn
  change p + (q + mass t Prod.snd) = 1 at hn
  let c : Law Rat := {
    rows := (z,p+q)::t
    norm := by change p+q+mass t Prod.snd = 1; grind only
    pos := by
      intro r hr
      rcases List.mem_cons.mp hr with k|k
      · subst r; change 0 ≤ p+q; grind
      · exact d.pos r (by rw [e]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k))
  }
  exact ⟨c,⟨x,p,y,q,z,t,e,rfl,hz⟩,by rw [e]; simp [c]⟩

theorem collapse (P : Law Rat → Prop)
    (step : ∀ d c, Merge d c → P c → P d) (d : Law Rat) :
    P (point (score d)) → P d := by
  suffices ∀ n : Nat, ∀ f : Law Rat, f.rows.length ≤ n → P (point (score f)) → P f from
    this _ d (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro f h
    have bad := f.norm
    have e : f.rows = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e] at bad
    change (0:Rat) = 1 at bad
    contradiction
  | succ n ih =>
    intro f h yes
    by_cases k : 1 < f.rows.length
    · obtain ⟨c,m,l⟩ := shorten f k
      apply step f c m
      apply ih c (by omega)
      rw [← physical m]
      exact yes
    · obtain ⟨w,norm,pos⟩ := f
      change ¬ 1 < w.length at k
      cases w with
      | nil =>
        change (0:Rat) = 1 at norm
        contradiction
      | cons a t =>
        cases t with
        | cons b t => simp at k
        | nil =>
          obtain ⟨x,p⟩ := a
          change p + 0 = 1 at norm
          have pe : p = 1 := by grind
          subst p
          change P (point (mean (point x) id)) at yes
          rw [pointE] at yes
          exact yes

abbrev Judge := Law Rat → Law Rat → Prop
/- Only strict verdicts for the compressed display must survive expansion.
   This is a normative assumption separate from the equality physical. -/
def Keeps (J : Judge) :=
  ∀ d c, Merge d c → ∀ w, (J c w → J d w) ∧ (J w c → J w d)

theorem lift (J : Judge) (k : Keeps J) (d f : Law Rat) :
    J (point (score d)) (point (score f)) → J d f := by
  intro h
  apply collapse (fun u => J u f) (fun a b m => (k a b m f).1) d
  exact collapse (fun u => J (point (score d)) u)
    (fun a b m => (k a b m _).2) f h

def Stable (J : Judge) := Keeps J ∧ Keeps (fun a b => ¬ J a b)
theorem criterion (J : Judge) (cal : ∀ a b, J (point a) (point b) ↔ b < a) :
    Stable J ↔ ∀ d f, J d f ↔ score f < score d := by
  constructor
  · intro s d f
    rw [← cal]
    refine ⟨?_,lift J s.1 d f⟩
    intro h
    exact Classical.byContradiction fun no => lift _ s.2 d f no h
  · intro eq
    constructor <;> intro d c m w <;> simp only [eq,physical m] <;> exact ⟨id,id⟩

theorem crossing_fails : ¬ Keeps WholeWindow.ahead := by
  intro k
  apply WholeWindow.crossing.1
  apply lift _ k
  rw [WholeWindow.at_certainty,score,score,WholeWindow.law_mean,WholeWindow.law_mean]
  decide +kernel

variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)
variable {M : PurposeStructure.Model S Act Out} (goals : G → AdvancePurpose M)
    (read : S → Out) (x : S) (star : G)

def reportLaw (m : Act) := push (records r m) (fun C => due C r.start r.length)
theorem report_score (m : Act) : score (reportLaw r m) = eventReport r m := by
  rw [score,reportLaw,pushE,eventReport_eq_gain]
  unfold gain
  rw [estimate_mean]
  rfl

def Reads (J : Judge) := ∀ m n, M.present x m → M.present x n →
  ((goals star).advances x m n ↔ J (reportLaw r m) (reportLaw r n))

theorem selected_top (J : Judge) (op : OpenCut R)
    (cal : ∀ a b, J (point a) (point b) ↔ Apply R a b)
    (reads : Reads r goals x star J) (k : Keeps J)
    (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) (eventReport r) c ∧
    ∀ m, M.present x m → forecastRemaining R r c ≤ forecastRemaining R r m := by
  obtain ⟨hc,_,no⟩ := dom c sel
  have top (m : Act) (hm : M.present x m) : eventReport r m ≤ eventReport r c := by
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨m,hm,(reads m c hm hc).mpr (lift J k _ _ ?_)⟩
    rw [cal,extension R op,report_score,report_score]
    grind only
  refine ⟨⟨hc,top⟩,?_⟩
  intro m hm
  have h := top m hm
  have e := physical_advance_iff R r m c
  grind only

theorem equivalence (J : Judge) (op : OpenCut R)
    (ad : AdoptedJoint R goals read x star)
    (cal : ∀ a b, J (point a) (point b) ↔ Apply R a b)
    (reads : Reads r goals x star J) (s : Stable J) :
    BoundEquivalenceGoal R r goals read x star := by
  apply (adopted_equivalence_iff R r goals read x star ad).mpr
  intro m n hm hn
  have eq := (criterion J (fun a b => (cal a b).trans (extension R op a b))).mp s
  rw [reads m n hm hn,eq,report_score,report_score]

#print axioms physical
#print axioms collapse
#print axioms criterion
#print axioms crossing_fails
#print axioms selected_top
#print axioms equivalence
end
end ATI.Reconstruction.HistoricalReversal.Process.LocalPair
