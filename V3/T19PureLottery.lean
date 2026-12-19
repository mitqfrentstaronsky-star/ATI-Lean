import V3.T19AppliedJudgment

/-!
A finite lottery over currently represented actions uses the same conditional
outcome laws as the individual actions. It has no extra observation, resource,
or information channel. A policy that acquires information is a new means.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Applied
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open WindowProof ProjectedSpan
noncomputable section
variable {S E B X A : Type}

/-- Null rows are harmless even if their labels are unavailable. -/
def Supported (menu : A → Prop) (π : Law A) :=
  ∀ z ∈ π.rows, 0 < z.2 → menu z.1

theorem point_supported {menu : A → Prop} {a : A} (ha : menu a) :
    Supported menu (point a) := by
  intro z hz _
  obtain rfl := List.mem_singleton.mp hz
  exact ha

theorem strict_sum (xs : Coupling.Rows A) (f g : A → Rat)
    (nn : ∀ z ∈ xs, 0 ≤ z.2)
    (le : ∀ z ∈ xs, 0 < z.2 → f z.1 ≤ g z.1)
    (lt : ∃ z ∈ xs, 0 < z.2 ∧ f z.1 < g z.1) :
    Coupling.E xs f < Coupling.E xs g := by
  induction xs with
  | nil => obtain ⟨_,h,_⟩ := lt; contradiction
  | cons z xs ih =>
    obtain ⟨a,p⟩ := z
    have tail := fun z (h : z ∈ xs) => nn z (List.mem_cons_of_mem _ h)
    have rest := fun z (h : z ∈ xs) => le z (List.mem_cons_of_mem _ h)
    have hp : 0 ≤ p := nn (a,p) List.mem_cons_self
    rw [Coupling.cons,Coupling.cons]
    obtain ⟨u,hu,pu,better⟩ := lt
    rcases List.mem_cons.mp hu with h|h
    · subst u
      have t := ActionTransfer.monotone_rows xs f g tail rest
      have head : p*f a < p*g a := Rat.mul_lt_mul_of_pos_left better pu
      grind only
    · have t := ih tail rest ⟨u,h,pu,better⟩
      have head : p*f a ≤ p*g a := by
        by_cases zero : p = 0
        · rw [zero,Rat.zero_mul,Rat.zero_mul]; exact Rat.le_refl
        · exact Rat.mul_le_mul_of_nonneg_left (le (a,p) List.mem_cons_self
            (show 0 < p by grind only)) hp
      grind only

theorem lottery_bound {menu : A → Prop} {f : A → Rat} {c : A}
    (top : GeneralChoice.Top menu f c) (π : Law A) (inside : Supported menu π) :
    mean π f ≤ f c := by
  have h := ActionTransfer.monotone_rows π.rows f (fun _ => f c) π.pos
    (fun z hz p => top.2 _ (inside z hz p))
  change mean π f ≤ mean π (fun _ => f c) at h
  rw [fixed] at h
  exact h

theorem strict_iff {menu : A → Prop} {f : A → Rat} {c : A}
    (top : GeneralChoice.Top menu f c) (π : Law A) (inside : Supported menu π) :
    mean π f < f c ↔ ∃ z ∈ π.rows, 0 < z.2 ∧ f z.1 < f c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have reverse := ActionTransfer.monotone_rows π.rows (fun _ => f c) f π.pos
      (by
        intro z hz hp
        have n : ¬ f z.1 < f c := fun e => no ⟨z,hz,hp,e⟩
        grind only)
    change mean π (fun _ => f c) ≤ mean π f at reverse
    rw [fixed] at reverse
    grind only
  · intro some
    have lt := strict_sum π.rows f (fun _ => f c) π.pos
      (fun z hz p => top.2 _ (inside z hz p)) some
    change mean π f < mean π (fun _ => f c) at lt
    rwa [fixed] at lt

theorem lottery_tie {menu : A → Prop} {f : A → Rat} {c : A}
    (top : GeneralChoice.Top menu f c) (π : Law A) (inside : Supported menu π) :
    mean π f = f c ↔ ∀ z ∈ π.rows, 0 < z.2 → GeneralChoice.Top menu f z.1 := by
  have e := strict_iff top π inside
  constructor
  · intro eq z hz hp
    refine ⟨inside z hz hp,?_⟩
    intro b hb
    have bound := top.2 b hb
    have no : ¬ f z.1 < f c := fun h => by
      have t := e.mpr ⟨z,hz,hp,h⟩
      grind only
    grind only
  · intro good
    have upper := lottery_bound top π inside
    have no : ¬ mean π f < f c := by
      intro lt
      obtain ⟨z,hz,hp,d⟩ := e.mp lt
      have low := (good z hz hp).2 c top.1
      grind only
    grind only

variable (r : PreviewRound S E B X A)

/-- Only the action is randomized. The record is then drawn from its
    corresponding conditional forecast. Apply D10 before averaging. -/
def outcomes (flags : Flags E A) (π : Law A) : Law Rat :=
  mix π (fun a => push (records r a) (d10 r flags a))

def returnQ (flags : Flags E A) (π : Law A) := mean (outcomes r flags π) id

theorem total_expectation (flags : Flags E A) (π : Law A) :
    returnQ r flags π = mean π (prior r flags) := by
  unfold returnQ outcomes
  rw [tower]
  apply congrArg (mean π)
  funext a
  rw [pushE]
  let T : Instruments r := fun m => Indicator.standard (records r m).rows
  rw [← prior_unique r T flags a,eval_eq]
  rfl

/-- The estimator may be any additive instrument calibrated on indicators.
    In particular, the maximum is about one physical quantity, not the
    largest number someone could print on an arbitrary score scale. -/
theorem lmc_mixture (flags : Flags E A) (π : Law A)
    (T : Indicator.Rule (outcomes r flags π).rows) :
    T.run (Indicator.sample (outcomes r flags π).rows id) = mean π (prior r flags) :=
  (Indicator.unique _ T id).trans (total_expectation r flags π)

theorem regret_identity (flags : Flags E A) (π : Law A) (c : A) :
    prior r flags c - returnQ r flags π =
      mean π (fun a => prior r flags c - prior r flags a) := by
  rw [total_expectation]
  have eq := T19Closure.avg_sub π.rows Prod.snd (fun _ => prior r flags c)
    (fun z => prior r flags z.1)
  change mean π (fun a => prior r flags c - prior r flags a) =
    mean π (fun _ => prior r flags c) - mean π (prior r flags) at eq
  rw [fixed] at eq
  exact eq.symm

theorem best_against_lotteries (menu : A → Prop) (flags : Flags E A) (c : A) :
    GeneralChoice.Top menu (prior r flags) c ↔
      menu c ∧ ∀ π : Law A, Supported menu π → returnQ r flags π ≤ prior r flags c := by
  constructor
  · intro top
    exact ⟨top.1, fun π h => by rw [total_expectation]; exact lottery_bound top π h⟩
  · rintro ⟨hc,bound⟩
    refine ⟨hc,?_⟩
    intro m hm
    have b := bound (point m) (point_supported hm)
    rwa [total_expectation,pointE] at b

theorem lottery_effect {menu : A → Prop} {flags : Flags E A} {c : A}
    (top : GeneralChoice.Top menu (prior r flags) c) (π : Law A) (inside : Supported menu π) :
    returnQ r flags π ≤ prior r flags c ∧
    (returnQ r flags π < prior r flags c ↔
      ∃ z ∈ π.rows, 0 < z.2 ∧ prior r flags z.1 < prior r flags c) ∧
    (returnQ r flags π = prior r flags c ↔
      ∀ z ∈ π.rows, 0 < z.2 → GeneralChoice.Top menu (prior r flags) z.1) := by
  rw [total_expectation]
  exact ⟨lottery_bound top π inside,strict_iff top π inside,lottery_tie top π inside⟩
end
end ATI.Reconstruction.HistoricalReversal.Process.Applied
