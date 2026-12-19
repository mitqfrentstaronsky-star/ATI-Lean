import ATI.Reconstruction.RootReadout
/-! Keep the original Layer. Distinguish adoption, truth of a forecast,
and the ranking of two forecasts. -/
namespace ATI.Reconstruction.OTransfer
open NoTruncation NormativeDirection Coupling T19Closure
noncomputable section
variable {X Y Z G I T E : Type}

/-- An explicit interpretation of satisfaction on a finite representation.
This is not an additional rule of the deontic calculus. -/
def supported (p : X → Prop) (d : Law X) : Prop :=
  ∀ r ∈ d.rows, 0 < r.2 → p r.1

theorem preserves_RE {p q : X → Prop} (he : Normative.Equivalent p q) (d : Law X) :
    supported p d ↔ supported q d := by
  rw [Normative.equivalent_claims_equal _ _ he]

theorem preserves_and (p q : X → Prop) (d : Law X) :
    supported (fun x => p x ∧ q x) d ↔ supported p d ∧ supported q d := by
  unfold supported
  exact ⟨fun h => ⟨fun r hr hp => (h r hr hp).1, fun r hr hp => (h r hr hp).2⟩,
    fun h r hr hp => ⟨h.1 r hr hp,h.2 r hr hp⟩⟩

theorem point_truth (p : X → Prop) (x : X) : supported p (point x) ↔ p x := by
  constructor
  · intro h
    exact h (x,1) List.mem_cons_self (by change (0:Rat) < 1; decide)
  · intro h r hr _
    change r ∈ [(x,(1:Rat))] at hr
    simp at hr
    rw [hr]
    exact h

def estimate (V : Meter) (u : X → Rat) (d : Law X) :=
  V.v (d.rows.map fun r => (r.2,u r.1))

theorem estimate_mean (V : Meter) (u : X → Rat) (d : Law X) :
    estimate V u d = mean d u := by
  unfold estimate
  rw [lmc]
  rfl

private theorem zero_sum (u : X → Rat) (hn : ∀ x, 0 ≤ u x)
    (xs : Coupling.Rows X) (pos : ∀ r ∈ xs, 0 ≤ r.2) :
    0 ≤ Coupling.E xs u ∧ (Coupling.E xs u = 0 ↔ ∀ r ∈ xs, 0 < r.2 → u r.1 = 0) := by
  induction xs with
  | nil => simp [Coupling.E,avg,weighted] <;> grind
  | cons a xs ih =>
    obtain ⟨x,w⟩ := a
    have hw : 0 ≤ w := pos (x,w) List.mem_cons_self
    have hx := hn x
    have hmul := Rat.mul_nonneg hw hx
    obtain ⟨ht,iffTail⟩ := ih (fun r hr => pos r (List.mem_cons_of_mem _ hr))
    rw [Coupling.cons]
    refine ⟨by grind only,?_,?_⟩
    · intro eq r hr hp
      rcases List.mem_cons.mp hr with rfl|hr
      · have e : w * u x = 0 := by grind only
        change 0 < w at hp
        exact (Rat.mul_eq_zero.mp e).resolve_left (by grind only)
      · exact iffTail.mp (by grind only) r hr hp
    · intro h
      have he := iffTail.mpr (fun r hr => h r (List.mem_cons_of_mem _ hr))
      have hm : w * u x = 0 := by
        by_cases hw0 : w = 0
        · exact Rat.mul_eq_zero.mpr (.inl hw0)
        · exact Rat.mul_eq_zero.mpr (.inr (h (x,w) List.mem_cons_self (by change 0 < w; grind only)))
      rw [hm,he]
      grind only

theorem zero_iff (V : Meter) (u : X → Rat) (hn : ∀ x, 0 ≤ u x) (d : Law X) :
    estimate V u d = 0 ↔ supported (fun x => u x = 0) d := by
  rw [estimate_mean]
  exact (zero_sum u hn d.rows d.pos).2

/-- Exact RE statement with both sides over the same representation domain. -/
theorem represented_ought (N : Normative.Layer Y) (y : Y) (forecast : Y → Law X)
    (V : Meter) (u : X → Rat) (hn : ∀ x, 0 ≤ u x) :
    N.ought y (fun z => supported (fun x => u x = 0) (forecast z)) ↔
    N.ought y (fun z => estimate V u (forecast z) = 0) :=
  Normative.ought_equivalent N y _ _ (fun z => (zero_iff V u hn (forecast z)).symm)

/-- A factual obligation and the exact test for a forecast of that same content.
The second component is an equivalence, not an obligation to guarantee success. -/
theorem root_test (R : RootReadout X G I T E) (V : Meter) :
    R.N.ought R.x (fun x => rootRemaining R x = 0) ∧
    ∀ d : Law X, supported (fun x => rootRemaining R x = 0) d ↔
      estimate V (rootRemaining R) d = 0 := by
  refine ⟨root_norm R,fun d => (zero_iff V _ ?_ d).symm⟩
  intro x
  apply remaining_nonneg
  intro e he
  have := R.numericalPositive e he
  grind only

/-- A precise comparison of automatic uptake and completed recognition. -/
theorem recognized_transfer (R : RootReadout X G I T E)
    (r : ContentReflection.Reflection X G) (p : G) (y : X)
    (same : Normative.Equivalent (r.targetContent p) (fun x => rootRemaining R x = 0))
    (recognized : r.recognizes R.x p)
    (completed : ContentReflection.Completed R.A R.N r R.x y) :
    R.A.operative y p := by
  have target := (Normative.ought_equivalent _ _ _ _ same).mpr (root_norm R)
  exact ContentReflection.completed_adoption_activates_target_purpose
    _ _ _ _ _ _ completed ⟨target,recognized⟩

/-- A deterministic forecast transfers the original O by RE without any uptake premise. -/
theorem point_transfer (R : RootReadout X G I T E) (V : Meter) :
    R.N.ought R.x (fun y => estimate V (rootRemaining R) (point y) = 0) := by
  obtain ⟨ob,test⟩ := root_test R V
  apply (Normative.ought_equivalent R.N R.x _ _ _).mp ob
  intro y
  exact (point_truth _ y).symm.trans (test (point y))

section Ordinal
/-- The three cuts of a single abstract progress sequence. -/
inductive Stage where | start | middle | done
open Stage

def u : Stage → Rat
  | start => 3
  | middle => 2
  | done => 0

/-- Alternative numerical encoding of the SAME zero predicate.
It is not the original physical meter. -/
def alt : Stage → Rat
  | start => 5
  | middle => 2
  | done => 0

def mixed : Law Stage where
  rows := [(start,1/2),(done,1/2)]
  norm := by decide +kernel
  pos := by
    intro r h
    simp at h
    rcases h with rfl|rfl <;> decide +kernel

theorem same_content : (fun x => u x = 0) = (fun x => alt x = 0) := by
  funext x
  apply propext
  cases x <;> decide +kernel

theorem same_direction (x y : Stage) : u x < u y ↔ alt x < alt y := by
  cases x <;> cases y <;> decide +kernel

theorem opposite (V : Meter) :
    estimate V u mixed < estimate V u (point middle) ∧
    estimate V alt (point middle) < estimate V alt mixed := by
  simp only [estimate_mean,pointE]
  decide +kernel

theorem no_claim_only_order (V : Meter) :
    ¬ ∃ order : Normative.Claim Stage → Law Stage → Law Stage → Prop,
      ∀ r : Stage → Rat, (∀ x, 0 ≤ r x) → ∀ a b,
        (order (fun x => r x = 0) a b ↔ estimate V r a < estimate V r b) := by
  rintro ⟨order,h⟩
  have f := (h u (by intro x; cases x <;> decide +kernel) mixed (point middle)).mpr (opposite V).1
  rw [same_content] at f
  have g := (h alt (by intro x; cases x <;> decide +kernel) mixed (point middle)).mp f
  have bad := (opposite V).2
  grind only
end Ordinal
end
end ATI.Reconstruction.OTransfer

namespace ATI.Reconstruction.OTransfer
open NoTruncation NormativeDirection Coupling T19Closure
noncomputable section
variable {X G I T E : Type}

/-- A sufficient, purely informational condition for RE. Uncertainty about
the quantity is allowed. This is not assumed for a general trial. -/
theorem content_preserving (N : Normative.Layer X) (x : X)
    (u : X → Rat) (hn : ∀ y, 0 ≤ u y) (K : X → Law X)
    (correct : ∀ y, ∀ r ∈ (K y).rows, 0 < r.2 → (u r.1 = 0 ↔ u y = 0))
    (V : Meter) :
    N.ought x (fun y => u y = 0) ↔ N.ought x (fun y => estimate V u (K y) = 0) := by
  refine Normative.ought_equivalent N x _ _ ?_
  intro y
  change u y = 0 ↔ estimate V u (K y) = 0
  rw [zero_iff V u hn]
  constructor
  · exact fun h r hr hp => (correct y r hr hp).mpr h
  · intro h
    have one : supported (fun _ => (1:Rat) = 0) (K y) → False := by
      intro bad
      have e := (zero_iff V (fun _ => 1) (fun _ => by decide) (K y)).mpr bad
      rw [estimate_mean,fixed] at e
      exact (by decide : (1:Rat) ≠ 0) e
    apply Classical.byContradiction
    intro ne
    exact one (fun r hr hp => False.elim (ne ((correct y r hr hp).mp (h r hr hp))))

private theorem mean_gap (d : Law X) (V : Meter) (c : Rat) (u g : X → Rat)
    (he : g = fun y => c - u y) :
    estimate V u d = 0 ↔ estimate V g d = c := by
  have sub (a b : X → Rat) : mean d (fun y => a y - b y) = mean d a - mean d b :=
    avg_sub d.rows Prod.snd (fun r => a r.1) (fun r => b r.1)
  have step (x z : Rat) : z = 0 ↔ x - z = x := by grind only
  rw [he,estimate_mean,estimate_mean,sub (fun _ => c) u,fixed]
  exact step _ _

/-- Full expression of the zero test at an arbitrary cut, no claim about
the reality of unissued commands. -/
theorem stage_test (R : RootReadout X G I T E) (V : Meter) (k : Nat) (d : Law X) :
    supported (fun y => rootRemaining R y = 0) d ↔
      estimate V (fun y => rootAccumulated R y - Q (rootChain R) k) d =
        U (rootChain R) k := by
  have eq : (fun y => rootAccumulated R y - Q (rootChain R) k) =
      (fun y => U (rootChain R) k - rootRemaining R y) := by
    funext y
    exact partition_balance R.weight
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) (R.stage k))
      (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context) y) R.events.events
  exact ((root_test R V).2 d).trans (mean_gap d V _ _ _ eq)
end
end ATI.Reconstruction.OTransfer

#print axioms ATI.Reconstruction.OTransfer.preserves_RE
#print axioms ATI.Reconstruction.OTransfer.preserves_and
#print axioms ATI.Reconstruction.OTransfer.point_truth
#print axioms ATI.Reconstruction.OTransfer.estimate_mean
#print axioms ATI.Reconstruction.OTransfer.zero_iff
#print axioms ATI.Reconstruction.OTransfer.represented_ought
#print axioms ATI.Reconstruction.OTransfer.root_test
#print axioms ATI.Reconstruction.OTransfer.recognized_transfer
#print axioms ATI.Reconstruction.OTransfer.point_transfer
#print axioms ATI.Reconstruction.OTransfer.same_content
#print axioms ATI.Reconstruction.OTransfer.same_direction
#print axioms ATI.Reconstruction.OTransfer.opposite
#print axioms ATI.Reconstruction.OTransfer.no_claim_only_order
#print axioms ATI.Reconstruction.OTransfer.content_preserving
#print axioms ATI.Reconstruction.OTransfer.stage_test
