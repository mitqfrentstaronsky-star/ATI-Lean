import V3.T19EqualSteps

namespace ATI.Reconstruction.HistoricalReversal.Process.Verdict
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self NoTruncationTrace
noncomputable section

variable {S G I P E B X Act Out : Type}
variable (R : RootReadout S G I P E) (r : PreviewRound S E B X Act)
variable {M : PurposeStructure.Model S Act Out} (goals : G → AdvancePurpose M)
  (read : S → Out) (x : S) (star : G)

/- A completed negative answer needs evidence too. A timeout or a missing
   answer cannot be coerced to a completed negative. -/
def Rejected (m n : Act) :=
  ∃ z : Prop, Derivation R r (.ask m) (.ask n) z ∧ ¬ z

theorem consistent (m n : Act) :
    warranted R r m n → Rejected R r m n → False := by
  rintro ⟨z,d,h⟩ ⟨w,e,k⟩
  exact k ((sound R r e).mpr ((sound R r d).mp h))

theorem total (op : OpenCut R) (m n : Act) :
    warranted R r m n ∨ Rejected R r m n := by
  obtain ⟨z,d⟩ := complete R r op m n
  by_cases h : z
  · exact Or.inl ⟨z,d,h⟩
  · exact Or.inr ⟨z,d,h⟩

def YesOnly (D : Act → Act → Prop) :=
  ∀ m n, M.present x m → M.present x n → D m n → warranted R r m n
def NoOnly (D : Act → Act → Prop) :=
  ∀ m n, M.present x m → M.present x n → ¬ D m n → Rejected R r m n

/- The sole condition on positives allows a completely empty implementation. -/
theorem empty_ok : YesOnly R r (M := M) x (fun _ _ => False) :=
  fun _ _ _ _ h => h.elim

theorem replay (yes : YesOnly R r (M := M) x ((goals star).advances x))
    (no : NoOnly R r (M := M) x ((goals star).advances x))
    (m n : Act) (hm : M.present x m) (hn : M.present x n) :
    (goals star).advances x m n ↔ warranted R r m n := by
  refine ⟨yes m n hm hn,fun h => ?_⟩
  exact Classical.byContradiction fun bad => consistent R r m n h (no m n hm hn bad)

/- Exact strength, including the converse. No inference of causal use. -/
theorem exact_cost (op : OpenCut R) (ad : AdoptedJoint R goals read x star) :
    (YesOnly R r (M := M) x ((goals star).advances x) ∧
     NoOnly R r (M := M) x ((goals star).advances x)) ↔
    BoundEquivalenceGoal R r goals read x star := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨adopted_completion R r goals read x star ad,
      fun m n hm hn => (replay R r goals x star a b m n hm hn).trans
        (generated_order R r op m n)⟩
  · intro eq
    have e (m n : Act) (hm : M.present x m) (hn : M.present x n) :
        (goals star).advances x m n ↔ warranted R r m n :=
      (eq.2 m n hm hn).trans (generated_order R r op m n).symm
    refine ⟨fun m n hm hn => (e m n hm hn).mp,?_⟩
    intro m n hm hn h
    exact (total R r op m n).resolve_left (fun p => h ((e m n hm hn).mpr p))

/- Selection uses only the rejection side. Only comparisons against c matter. -/
theorem local_top (dom : Conforms (goals star) x) (c : Act) (sel : M.selected x c)
    (no : ∀ m, M.present x m → ¬ (goals star).advances x m c → Rejected R r m c) :
    GeneralChoice.Top (M.present x) (eventReport r) c := by
  obtain ⟨hc,_,h⟩ := dom c sel
  refine ⟨hc,?_⟩
  intro m hm
  obtain ⟨z,d,bad⟩ := no m hm (fun a => h ⟨m,hm,a⟩)
  have k : ¬ eventReport r c < eventReport r m := fun lt => bad ((sound R r d).mpr lt)
  grind only

namespace Three
inductive Act3 | sure | lottery | best
  deriving DecidableEq
open Act3
def process3 (m : Act3) (z : Bool) : Chain Event :=
  match m with
  | sure => Example.branch true z
  | lottery => Example.branch false z
  | best => Example.both

def trial (W : Meter) : PreviewRound Nat Event Unit Bool Act3 where
  meter := W
  background := point ()
  base := fun _ => 0
  kernel := fun _ _ => Example.coin
  history := fun m _ z => process3 m z
  start := 0
  length := 1
  represented := fun _ => True

def value (m : Act3) (z : Bool) : Rat :=
  match m with
  | sure => 9
  | lottery => if z then 15 else 6
  | best => 15

theorem end_value (m : Act3) (z : Bool) : Q (process3 m z) 1 = value m z := by
  cases m with
  | sure => exact (Example.single true z).2.1
  | lottery => exact (Example.single false z).2.1
  | best => exact (Example.single false true).2.1

def expected (m : Act3) := mean Example.coin (value m)
def floorValue (m : Act3) := min (value m true) (value m false)
theorem actual_mean (W : Meter) (m : Act3) : eventReport (trial W) m = expected m := by
  rw [eventReport_eq_gain]
  unfold trial gain
  rw [estimate_mean]
  unfold laws
  rw [tower]
  simp only [pushE,pointE]
  change mean Example.coin (fun z => due (process3 m z) 0 1) = expected m
  have h : (fun z => due (process3 m z) 0 1) = value m := by
    funext z
    cases m with
    | sure => exact Example.block true z
    | lottery => exact Example.block false z
    | best => exact Example.block false true
  rw [h]
  rfl

theorem same_winner (m : Act3) :
    (GeneralChoice.Top (fun _ => True) expected m ↔ m = best) ∧
    (GeneralChoice.Top (fun _ => True) floorValue m ↔ m = best) := by
  have h (v : Act3 → Rat) (a : v sure < v best) (b : v lottery < v best) :
      GeneralChoice.Top (fun _ => True) v m ↔ m = best := by
    constructor
    · intro top
      have k := top.2 best True.intro
      cases m <;> grind
    · rintro rfl
      refine ⟨True.intro,?_⟩
      intro n _
      cases n <;> grind
  exact ⟨h expected (by decide +kernel) (by decide +kernel),
    h floorValue (by decide +kernel) (by decide +kernel)⟩

theorem disagreement (W : Meter) :
    floorValue lottery < floorValue sure ∧
    warranted Example.src (trial W) lottery sure ∧
    ¬ warranted Example.src (trial W) sure lottery := by
  rw [generated_order _ _ Example.open_cut,generated_order _ _ Example.open_cut,
    ← physical_advance_iff,← physical_advance_iff,actual_mean,actual_mean]
  decide +kernel
end Three
#print axioms replay
#print axioms exact_cost
#print axioms local_top
#print axioms Three.same_winner
#print axioms Three.disagreement
end
end ATI.Reconstruction.HistoricalReversal.Process.Verdict

namespace ATI.Reconstruction.HistoricalReversal.Process.Verdict
variable {A : Type}
/-- Both means have passed the same prerequisites. This records all
    undominated options on the binary menu, before any tie-breaking. -/
def allowed (D : A → A → Prop) (a b : A) :=
  ¬ ∃ m, (m = a ∨ m = b) ∧ D m b

theorem recover (D : A → A → Prop) (irr : ∀ m, ¬ D m m) (a b : A) :
    allowed D a b ↔ ¬ D a b := by
  constructor
  · exact fun h d => h ⟨a,Or.inl rfl,d⟩
  · rintro h ⟨m,e,d⟩
    rcases e with rfl|rfl
    · exact h d
    · exact irr _ d

theorem all_pairs (D F : A → A → Prop) (i : ∀ m, ¬ D m m) (j : ∀ m, ¬ F m m) :
    (∀ a b, allowed D a b ↔ allowed F a b) ↔ ∀ a b, D a b ↔ F a b := by
  constructor
  · intro h a b
    have k := h a b
    rw [recover D i,recover F j] at k
    grind only
  · intro h a b
    rw [recover D i,recover F j,h]
#print axioms all_pairs
end ATI.Reconstruction.HistoricalReversal.Process.Verdict
