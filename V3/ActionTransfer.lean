import V3.FactualMeans
namespace ATI.Reconstruction.ActionTransfer
open NormativeDirection NoTruncation NormativeAxis FactualMeans T19Closure Coupling GeneralChoice
noncomputable section
variable {X G I T E A : Type}

/-- Replace only the block. The continuation and the criterion keep their
original physical units. No trial changes the factual endpoint. -/
def replaceBlock (R : RootReadout X G I T E) (i n : Nat) (a : Rat) (y : X) :=
  a + (rootAccumulated R y - Q (rootChain R) (i+n)) = U (rootChain R) i

variable (R : RootReadout X G I T E) (i n : Nat)

theorem norm_block :
    R.N.ought R.x (replaceBlock R i n (due (rootChain R) i n)) :=
  (Normative.ought_equivalent _ _ _ _ (endpoint_iff R i n)).mp (root_norm R)

theorem replacement_iff (a : Rat) :
    Normative.Equivalent (fun y => rootRemaining R y = 0) (replaceBlock R i n a) ↔
    a = due (rootChain R) i n := by
  constructor
  · intro h
    have done : rootRemaining R (R.stage R.finish) = 0 := factual_terminal (rootChain R)
    have ha := (h _).mp done
    have hb := (endpoint_iff R i n _).mp done
    unfold replaceBlock at ha
    grind only
  · rintro rfl
    exact endpoint_iff R i n

/-- Equivalent scalar test using just the record's unused suffix. -/
def joins (C : Chain E) (i n : Nat) (a : Rat) :=
  a + U C (i+n) = U C i

theorem joins_iff (C : Chain E) (a : Rat) :
    joins C i n a ↔ a = due C i n := by
  rw [suffix]; unfold joins; grind only

theorem same_test (a : Rat) :
    Normative.Equivalent (fun y => rootRemaining R y = 0) (replaceBlock R i n a) ↔
    joins (rootChain R) i n a := by
  rw [replacement_iff,joins_iff]

variable (L : A → Law (Chain E)) (V : Meter)
  (f : Chain E → Rat)

/-- Generic program readout. The very same f is used on every model record. -/
def report (m : A) := V.v ((L m).rows.map fun r => (r.2,f r.1))

theorem report_mean (m : A) : report L V f m = mean (L m) f := by
  unfold report
  rw [lmc]
  rfl

/-- It suffices to test records of nonzero probability. -/
def audited (m : A) (j k : Nat) :=
  ∀ r ∈ (L m).rows, r.2 ≠ 0 → joins r.1 j k (f r.1)

theorem identified (m : A) (ok : audited L f m i n) :
    report L V f m = mean (L m) (fun C => due C i n) := by
  rw [report_mean]
  unfold mean Coupling.E avg weighted
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply]
  by_cases hp : r.2 = 0
  · rw [hp]; grind
  · rw [(joins_iff i n _ _).mp (ok r hr hp)]

/-- Necessity disjunction. No condition on readings in unissued trials.
The chosen reading is checked locally. A strict miss locates a failed
test at a positive probability outcome of the competing plan. -/
theorem witness (Γ : A → Prop) (c m : A) (hm : Γ m)
    (common : mean (L m) (fun C => Q C i) = mean (L c) (fun C => Q C i))
    (higher : mean (L c) (fun C => Q C (i+n)) < mean (L m) (fun C => Q C (i+n)))
    (hc : audited L f c i n)
    (gov : Governed Γ (report L V f) c) :
    ∃ r ∈ (L m).rows, 0 < r.2 ∧ ¬ joins r.1 i n (f r.1) := by
  apply Classical.byContradiction
  intro no
  have ok : audited L f m i n := by
    intro r hr hp
    have pos := (L m).pos r hr
    exact Classical.byContradiction (fun h => no ⟨r,hr,by grind only,h⟩)
  apply gov.2
  refine ⟨m,hm,?_⟩
  rw [identified i n L V f c hc,identified i n L V f m ok]
  have := two_forecasts (L m) (L c) i n common
  grind only

theorem conditional_exclusion (Γ : A → Prop) (c m : A) (hm : Γ m)
    (common : mean (L m) (fun C => Q C i) = mean (L c) (fun C => Q C i))
    (higher : mean (L c) (fun C => Q C (i+n)) < mean (L m) (fun C => Q C (i+n)))
    (hc : audited L f c i n) (hmeter : audited L f m i n) :
    ¬ Governed Γ (report L V f) c := by
  intro gov
  obtain ⟨r,hr,hp,bad⟩ := witness i n L V f Γ c m hm common higher hc gov
  exact bad (hmeter r hr (by grind only))

open NoTruncationTrace
theorem monotone_rows {Y : Type} (rows : List (Y × Rat)) (u v : Y → Rat)
    (p : ∀ r ∈ rows, 0 ≤ r.2)
    (le : ∀ r ∈ rows, 0 < r.2 → u r.1 ≤ v r.1) :
    Coupling.E rows u ≤ Coupling.E rows v := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r xs ih =>
    have ht := ih (fun a h => p a (List.mem_cons_of_mem _ h)) (fun a h => le a (List.mem_cons_of_mem _ h))
    have hp := p r List.mem_cons_self
    have hprod : r.2 * u r.1 ≤ r.2 * v r.1 := by
      by_cases h : r.2 = 0
      · rw [h]; grind
      · exact Rat.mul_le_mul_of_nonneg_left (le r List.mem_cons_self (by grind only)) hp
    change r.2 * u r.1 + Coupling.E xs u ≤ r.2 * v r.1 + Coupling.E xs v
    grind only

theorem directional_fault (Γ : A → Prop) (c m : A) (hm : Γ m)
    (common : mean (L m) (fun C => Q C i) = mean (L c) (fun C => Q C i))
    (higher : mean (L c) (fun C => Q C (i+n)) < mean (L m) (fun C => Q C (i+n)))
    (gov : Governed Γ (report L V f) c) :
    (∃ r ∈ (L c).rows, 0 < r.2 ∧ U r.1 i < f r.1 + U r.1 (i+n)) ∨
    (∃ r ∈ (L m).rows, 0 < r.2 ∧ f r.1 + U r.1 (i+n) < U r.1 i) := by
  apply Classical.byContradiction
  intro no
  have hc : mean (L c) f ≤ mean (L c) (fun C => due C i n) := by
    apply monotone_rows _ _ _ (L c).pos
    intro r hr hp
    have h : ¬ U r.1 i < f r.1 + U r.1 (i+n) := fun z => no (.inl ⟨r,hr,hp,z⟩)
    rw [suffix]; grind only
  have hl : mean (L m) (fun C => due C i n) ≤ mean (L m) f := by
    apply monotone_rows _ _ _ (L m).pos
    intro r hr hp
    have h : ¬ f r.1 + U r.1 (i+n) < U r.1 i := fun z => no (.inr ⟨r,hr,hp,z⟩)
    rw [suffix]; grind only
  apply gov.2
  refine ⟨m,hm,?_⟩
  rw [report_mean,report_mean]
  have := two_forecasts (L m) (L c) i n common
  grind only

theorem margin (Γ : A → Prop) (c m : A) (hm : Γ m) (s : A → Rat)
    (common : mean (L m) (fun C => Q C i) = mean (L c) (fun C => Q C i))
    (gov : Governed Γ s c) :
    mean (L m) (fun C => Q C (i+n)) - mean (L c) (fun C => Q C (i+n)) ≤
    (s c - mean (L c) (fun C => due C i n)) + (mean (L m) (fun C => due C i n) - s m) := by
  have h : ¬ s c < s m := fun z => gov.2 ⟨m,hm,z⟩
  have := two_forecasts (L m) (L c) i n common
  grind only


def issue (s : Bool → Rat) := decide (s false < s true)

def models (b : Bool) := point (record b)
def clip (C : Chain Event) : Rat := min (due C 0 1) 6

theorem exact_gain (b : Bool) : due (record b) 0 1 = weight ((),b) := by
  rw [suffix,initial_left,finished b 1 (by decide)]
  grind only

theorem actual_only :
    (∀ i n, Normative.Equivalent (fun y => rootRemaining (readout false) y = 0)
      (replaceBlock (readout false) i n (min (due (record false) i n) 6))) := by
  intro j k
  rw [replacement_iff]
  change min (due (record false) j k) 6 = due (record false) j k
  rw [suffix]
  have nn : 0 ≤ U (record false) (j+k) := remaining_nonneg _ _ _
    (fun e he => by have := (record false).positive e he; grind only)
  have h := (factual_direction (record false) (Nat.zero_le j)).2
  have e := (factual_direction (record false) (Nat.zero_le j)).1
  have a : U (record false) 0 = 6 := initial_left false
  have bound : U (record false) j - U (record false) (j+k) ≤ 6 := by grind only
  simp [Rat.min_def, bound]

theorem clip_read (b : Bool) : report models V clip b = 6 := by
  rw [report_mean,models,pointE,clip,exact_gain]
  cases b <;> decide +kernel

theorem trial_failure :
    ¬ Normative.Equivalent (fun y => rootRemaining (readout true) y = 0)
      (replaceBlock (readout true) 0 1 (clip (record true))) := by
  rw [replacement_iff]
  change clip (record true) ≠ due (record true) 0 1
  rw [clip,exact_gain]
  decide +kernel

theorem six_test :
    (∀ j k, (readout false).N.ought 0
      (replaceBlock (readout false) j k (min (due (record false) j k) 6))) ∧
    (∀ b, mean (models b) (fun C => due C 0 1) = weight ((),b)) ∧
    Uses issue (report models V clip) false ∧
    Governed (fun _ => True) (report models V clip) false ∧
    ¬ audited models clip true 0 1 := by
  refine ⟨fun j k => (Normative.ought_equivalent _ _ _ _ (actual_only j k)).mp
    (root_norm (readout false)),?_,?_,⟨trivial,?_⟩,?_⟩
  · intro b
    rw [models,pointE,exact_gain]
  · have h := Uses.applyScore (G := issue) (report models V clip) rfl
    have eq : issue (report models V clip) = false := by unfold issue; rw [clip_read,clip_read]; decide
    rwa [eq] at h
  · rintro ⟨b,_,better⟩
    rw [clip_read,clip_read] at better
    grind only
  · intro h
    exact trial_failure ((same_test (readout true) 0 1 _).mpr
      (h (record true,1) List.mem_cons_self (by change (1:Rat) ≠ 0; decide)))
end
end ATI.Reconstruction.ActionTransfer
#print axioms ATI.Reconstruction.ActionTransfer.norm_block
#print axioms ATI.Reconstruction.ActionTransfer.replacement_iff
#print axioms ATI.Reconstruction.ActionTransfer.joins_iff
#print axioms ATI.Reconstruction.ActionTransfer.same_test
#print axioms ATI.Reconstruction.ActionTransfer.report_mean
#print axioms ATI.Reconstruction.ActionTransfer.identified
#print axioms ATI.Reconstruction.ActionTransfer.witness
#print axioms ATI.Reconstruction.ActionTransfer.conditional_exclusion
#print axioms ATI.Reconstruction.ActionTransfer.monotone_rows
#print axioms ATI.Reconstruction.ActionTransfer.directional_fault
#print axioms ATI.Reconstruction.ActionTransfer.margin
#print axioms ATI.Reconstruction.ActionTransfer.exact_gain
#print axioms ATI.Reconstruction.ActionTransfer.actual_only
#print axioms ATI.Reconstruction.ActionTransfer.clip_read
#print axioms ATI.Reconstruction.ActionTransfer.trial_failure
#print axioms ATI.Reconstruction.ActionTransfer.six_test
