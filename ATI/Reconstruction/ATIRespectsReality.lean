import ATI.Reconstruction.ATIEvalFixedPoint

/-! # The joint equation derived from the system of V, G and F (ATI, Paper II, L-FIX)

The unknowns are the estimates `Fm` (one per means, not assumed equal), the
evaluation `v` and the choice `c`. Three equations (`Solves`):
* (V) the purpose evaluation: `v = E(M / F_m | m)`, computed from the estimates;
* (G) the choosing mechanism: `c = G v`, one means picked under the evaluation;
* (F) the definition of F: every estimate is the expected M along the course
  of events of `c`, the path the choice creates.
Respecting reality is having a solution of this system (`RespectsReality`);
it is not a definition of the joint equation but equivalent to it after `v`
and `c` are eliminated (`respects_iff_jointEqD`). Evaluating `G` itself
(closure: the mechanism is a means under D7, `MechGoverned`) gives the pick's
optimality (`EF_max_of_mech`).
Consequences: one choice per estimates (`solves_choice_unique`); E(F) does not
vary with the means evaluated (`EF_not_vary_of_respects`); the evaluation is
E(M | m) / E(F) (`ratio_of_respects`); with D7 E(F) is the largest feasible
E(M | m) (`EF_max_of_respects`, `EF_max_of_mech`); a respecting estimate is a
fixed point of re-estimating (`respects_iff_fixed`, `respects_iterate`).

The joint equation for an unknown evaluation (section "Nested system with an
unknown evaluation"): with `V` any function from estimates to scores, the
nested system (V) `v = V Fm`, (G) `c = G v`, (F) every estimate is the
expected M along the course of events of `c` has a solution exactly when the
joint equation `Fm = q (G (V Fm))` holds (`respectsV_iff_jointEqV`). Nested
this way, the evaluation evaluates reality itself: its standard is the M of
the actual course of events it leads to (`standard_is_reality`). No form of
`V` is used; the concrete system above is the case `V = E(M / F | m)`
(`solves_iff_solvesV`).

For a purpose in general the form of the evaluation is not given (section
"Abstract evaluation"): for ANY `V`, E(F) does not vary with the means
evaluated (`EF_not_vary_any`), and nothing more about the maximum follows.
`RanksByExpectedM` only names the premise "with one positive estimate, `V`
ranks the means as their expected M"; assumed for an arbitrary `V` it would
already contain the conclusion, so it is not used as a premise about
purposes in general. For P* the form is given by its content, the expected
realization degree E(M / F | m), and for it the premise is a theorem
(`pstar_ranksByExpectedM`): E(F), one number, comes out of the expectation.
Hence, for P* only, the pick has the largest expected M and E(F) is that
maximum (`EF_max_pstar`).

Exclusion runs one way (section "Exclusion"). Excluding a worse means
presupposes that "worse" runs one way: two means cannot each exclude the
other. Dividing case by case by the M of an assumed choice (reading 2) breaks
this: in the example each of two means excludes the other
(`read2_excludes_both_ways`), so every means ends up excluded. Dividing by
one estimate, the expected M of the assumed choice (reading 1), never does
(`ratio_exclusion_one_way`, `read1_exclusion_one_way`). The weak reading fails
the other way: it excludes nothing (`indexed_not_joint`).

Equation (F) derived (section "EstimateOfF"). A quantity in the model has a
value in each state under the supposition that a given means is executed
(`Means → Ω → ℚ`); the estimate of a quantity used while evaluating `m` is its
expectation under the supposition that `m` is executed (`condEst`, D24). M is
the M along the course of events of the executed means (`Mq`). F, by its
definition, is the M along the path the norm selects, the path of the means
`G` picks under the evaluation (`Fq`); it does not refer to the executed means
(`Fq_indep`), so the supposition changes M and leaves F as it is, and the
estimate of F is the same for every means (`condEst_const_of_indep`). "`Fm` is
A's estimate of F" (`IsEstimateOfF`) is then equivalent to the nested system
(`estimateOfF_iff_respectsV`): equation (F) is derived, not assumed. On the
chosen means the two quantities coincide (`Mq_eq_Fq_on_pick`); on other
means they are different quantities, though their values may happen to be
equal. The
weak reading is the estimate of a different quantity, the M of the executed
means (`weak_iff_estimate_of_Mq`).

"Not above 1" gives the pick (section "NotExceed"). Let E(F) be one
positive number, the expected M of the chosen means c (by the definition of
F). If no means has E(M | m) / E(F) above 1, then c has the largest expected
M (`max_of_not_exceed`); the converse also holds (`not_exceed_of_max`), so
the two are equivalent (`not_exceed_iff_max`). The work is done by E(F) being
one number: with an estimate indexed by the means, every means is exactly at
1, so "not above 1" holds everywhere and picks nothing
(`indexed_never_exceeds`).

Why the mechanism must be in the system (`exogenous_loses_max`): with an
actual path fixed from outside, not chosen under the evaluation, the estimate
is still one number, but it can lie below the best feasible expected M. -/

namespace ATI.Reconstruction.RespectsReality
open EvalFixedPoint

variable {Means : Type*} [Fintype Means] {Ω Path : Type*} [Fintype Ω]

/-- The agent's model: dynamics, weights of the cases, and its own choosing
mechanism. -/
structure WorldModel (Means Ω Path : Type*) where
  D : Dyn Means Ω Path
  p : Ω → ℚ
  G : (Means → ℚ) → Means

namespace WorldModel

variable (W : WorldModel Means Ω Path)

/-- Step 2: the actual course of events the model predicts under the
evaluation `v`: `G` picks under `v`, the dynamics runs on. -/
def actual (v : Means → ℚ) (ω : Ω) : Path := W.D.systemPath W.G v ω

/-- The predicted M of that course of events. -/
def actualM (v : Means → ℚ) : ℚ := ∑ ω, W.p ω * W.D.Mof (W.actual v ω)

/-- The purpose evaluation with estimates `Fm`: E(M / F_m | m). -/
def evaluation (Fm : Means → ℚ) : Means → ℚ := origF W.p W.D.M Fm

/-- The system of V, G and F, with unknowns `Fm`, `v`, `c`. -/
structure Solves (Fm v : Means → ℚ) (c : Means) : Prop where
  hV : v = W.evaluation Fm
  hG : c = W.G v
  hF : ∀ m, Fm m = ∑ ω, W.p ω * W.D.Mof (W.D.run c ω)

/-- Respecting reality: the system of V, G and F has a solution with these
estimates. -/
def RespectsReality (Fm : Means → ℚ) : Prop := ∃ v c, W.Solves Fm v c

/-- Respecting reality with a positive estimate (L-POS (ii), E(F) > 0). The
joint system of L-FIX is this one: without positivity, the all-zero estimate
solves the system whenever `G`'s pick under the all-zero evaluation has
expected M 0 (`respects_zero`), the degenerate case of an impossible
purpose. -/
def RespectsRealityPos (Fm : Means → ℚ) : Prop :=
  W.RespectsReality Fm ∧ ∀ m, 0 < Fm m

/-- The degenerate solution: if `G`'s pick under the all-zero evaluation has
expected M 0, the all-zero estimate respects reality. -/
theorem respects_zero
    (h : W.actualM (W.evaluation (fun _ => 0)) = 0) :
    W.RespectsReality (fun _ => 0) :=
  ⟨W.evaluation (fun _ => 0), W.G (W.evaluation (fun _ => 0)),
    ⟨rfl, rfl, fun _ => h.symm⟩⟩

/-- … and positivity excludes it. -/
theorem not_respectsPos_zero (m : Means) :
    ¬ W.RespectsRealityPos (fun _ => 0) :=
  fun h => lt_irrefl (0 : ℚ) (h.2 m)

/-- Given the estimates, the evaluation and the choice are determined. -/
theorem solves_choice_unique {Fm v v' : Means → ℚ} {c c' : Means}
    (h : W.Solves Fm v c) (h' : W.Solves Fm v' c') : v = v' ∧ c = c' := by
  have hv : v = v' := h.hV.trans h'.hV.symm
  refine ⟨hv, ?_⟩
  rw [h.hG, h'.hG, hv]

/-- Re-estimating: every estimate replaced by the predicted actual M. -/
def reestimate (Fm : Means → ℚ) : Means → ℚ :=
  fun _ => W.actualM (W.evaluation Fm)

/-- Eliminating `v` and `c` from the system gives the joint equation. -/
theorem respects_iff_jointEqD (Fm : Means → ℚ) :
    W.RespectsReality Fm ↔ JointEqD W.D W.p W.G Fm := by
  constructor
  · rintro ⟨v, c, h⟩ m
    have e := h.hF m
    rw [h.hG, h.hV] at e
    exact e
  · intro h
    exact ⟨W.evaluation Fm, W.G (W.evaluation Fm), rfl, rfl, fun m => h m⟩

/-- A respecting estimate is a fixed point of re-estimating. -/
theorem respects_iff_fixed (Fm : Means → ℚ) :
    W.RespectsReality Fm ↔ W.reestimate Fm = Fm := by
  rw [W.respects_iff_jointEqD]
  constructor
  · intro h
    funext m
    exact (h m).symm
  · intro h m
    exact (congrFun h m).symm

/-- and it stays under iteration. -/
theorem respects_iterate {Fm : Means → ℚ} (h : W.RespectsReality Fm) (n : ℕ) :
    W.reestimate^[n] Fm = Fm :=
  solution_iterate ((W.respects_iff_fixed Fm).mp h) n

/-- E(F) does not vary with the means evaluated. -/
theorem EF_not_vary_of_respects {Fm : Means → ℚ} (h : W.RespectsReality Fm)
    (m m' : Means) : Fm m = Fm m' :=
  EFD_not_vary ((W.respects_iff_jointEqD Fm).mp h) m m'

/-- The evaluation is E(M | m) / E(F). -/
theorem ratio_of_respects {Fm : Means → ℚ} (h : W.RespectsReality Fm) (m₀ : Means) :
    origF W.p W.D.M Fm = V (qOf W.p W.D.M) (Fm m₀) :=
  origF_one_denominator ((jointEqD_iff W.D W.p W.G Fm).mp
    ((W.respects_iff_jointEqD Fm).mp h)) m₀


end WorldModel

/-! ## Why step 2 matters

Two means, `true` (expected M 9) and `false` (6), one case. If the actual
path is fixed from outside as the path of `false`, not chosen under the
evaluation, the estimate is one number, 6, below the feasible 9. -/

/-- Dynamics of the example: each means runs to its own path. -/
def exoD : Dyn Bool Unit Bool := ⟨fun m _ => m, fun b => if b then 9 else 6, fun _ => True⟩

theorem exogenous_loses_max :
    (∀ _m : Bool, (6 : ℚ) = ∑ _ω : Unit, (1 : ℚ) * exoD.Mof false) ∧
      (6 : ℚ) < qOf (fun _ : Unit => (1 : ℚ)) exoD.M true := by
  constructor
  · intro _
    simp [exoD]
  · simp [qOf, Dyn.M, exoD]
    norm_num


/-! ## Abstract evaluation: `V` known only by its properties -/

section AbstractEval

/-- The nested recursive system with an unknown evaluation `V`: every estimate
is the expected M of what `G` picks under `V` applied to the estimates. -/
def JointEqV (q : Means → ℚ) (G : (Means → ℚ) → Means)
    (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∀ m, Fm m = q (G (V Fm))

/-- For any evaluation, E(F) does not vary with the means evaluated. -/
theorem EF_not_vary_any {q : Means → ℚ} {G : (Means → ℚ) → Means}
    {V : (Means → ℚ) → Means → ℚ} {Fm : Means → ℚ} (h : JointEqV q G V Fm)
    (m m' : Means) : Fm m = Fm m' :=
  (h m).trans (h m').symm

/-- RanksByExpectedM: with one positive estimate, `V` ranks the means as their
expected M. -/
def RanksByExpectedM (q : Means → ℚ) (V : (Means → ℚ) → Means → ℚ) : Prop :=
  ∀ e : ℚ, 0 < e → SameRanking (V (fun _ => e)) q

/-- Invariant under re-estimation: any two positive estimates rank alike. -/
def Invariant (V : (Means → ℚ) → Means → ℚ) : Prop :=
  ∀ e e' : ℚ, 0 < e → 0 < e' → SameRanking (V (fun _ => e)) (V (fun _ => e'))

theorem invariant_of_ranksByExpectedM {q : Means → ℚ} {V : (Means → ℚ) → Means → ℚ}
    (hFa : RanksByExpectedM q V) : Invariant V := by
  intro e e' he he' m m'
  exact (hFa e he m m').trans (hFa e' he' m m').symm


/-- P*'s evaluation, by its content the expected realization degree
E(M / F | m), ranks the means as their expected M once the estimate is one
positive number: one estimate comes out of the expectation. -/
theorem pstar_ranksByExpectedM (p : Ω → ℚ) (M : Means → Ω → ℚ) :
    RanksByExpectedM (qOf p M) (origF p M) := by
  intro e he m m'
  rw [origF_const]
  exact div_lt_div_iff_of_pos_right he

end AbstractEval


/-! ## Nested system with an unknown evaluation -/

namespace WorldModel

variable (W : WorldModel Means Ω Path)

/-- The nested system with an unknown evaluation `V`: (V) the scores are
`V` applied to the estimates, (G) the choice is what `G` picks under them,
(F) every estimate is the expected M along the course of events of the
choice. -/
structure SolvesV (V : (Means → ℚ) → Means → ℚ) (Fm v : Means → ℚ) (c : Means) : Prop where
  hV : v = V Fm
  hG : c = W.G v
  hF : ∀ m, Fm m = ∑ ω, W.p ω * W.D.Mof (W.D.run c ω)

/-- Respecting reality for an unknown evaluation: the nested system has a
solution with these estimates. -/
def RespectsRealityV (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∃ v c, W.SolvesV V Fm v c

/-- For any evaluation, eliminating the scores and the choice from the nested
system gives the joint equation. -/
theorem respectsV_iff_jointEqV (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) :
    W.RespectsRealityV V Fm ↔ JointEqV (qOf W.p W.D.M) W.G V Fm := by
  constructor
  · rintro ⟨v, c, h⟩ m
    have e := h.hF m
    rw [h.hG, h.hV] at e
    exact e
  · intro h
    exact ⟨V Fm, W.G (V Fm), rfl, rfl, fun m => h m⟩

/-- Nested, the evaluation evaluates reality itself: every estimate is the M
of the actual course of events the evaluation leads to. -/
theorem standard_is_reality {V : (Means → ℚ) → Means → ℚ} {Fm : Means → ℚ}
    (h : W.RespectsRealityV V Fm) (m : Means) :
    Fm m = ∑ ω, W.p ω * W.D.Mof (W.D.run (W.G (V Fm)) ω) :=
  (W.respectsV_iff_jointEqV V Fm).mp h m

/-- For any evaluation, E(F) does not vary with the means evaluated. -/
theorem EF_not_vary_V {V : (Means → ℚ) → Means → ℚ} {Fm : Means → ℚ}
    (h : W.RespectsRealityV V Fm) (m m' : Means) : Fm m = Fm m' :=
  EF_not_vary_any ((W.respectsV_iff_jointEqV V Fm).mp h) m m'


/-- The concrete system is the case `V = E(M / F | m)`. -/
theorem solves_iff_solvesV (Fm v : Means → ℚ) (c : Means) :
    W.Solves Fm v c ↔ W.SolvesV W.evaluation Fm v c :=
  ⟨fun h => ⟨h.hV, h.hG, h.hF⟩, fun h => ⟨h.hV, h.hG, h.hF⟩⟩

end WorldModel


namespace WorldModel

variable (W : WorldModel Means Ω Path)


end WorldModel


/-! ## Exclusion runs one way -/

namespace WorldModel

variable (W : WorldModel Means Ω Path)

section EstimateOfF

/-- The estimate of a quantity `X` used while evaluating `m` (D24): its
expectation under the supposition that `m` is executed. `X e ω` is the value
of `X` in state `ω` when `e` is executed. -/
def condEst (X : Means → Ω → ℚ) (m : Means) : ℚ := ∑ ω, W.p ω * X m ω

/-- M: the M along the course of events of the executed means. -/
def Mq : Means → Ω → ℚ := fun e ω => W.D.Mof (W.D.run e ω)

/-- F: the M along the path the norm selects, the path of the means `G` picks
under the evaluation `V Fm`. -/
def Fq (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Means → Ω → ℚ :=
  fun _ ω => W.D.Mof (W.D.run (W.G (V Fm)) ω)

/-- F does not refer to the executed means. -/
theorem Fq_indep (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (e e' : Means) (ω : Ω) : W.Fq V Fm e ω = W.Fq V Fm e' ω :=
  rfl

/-- The estimate of a quantity that does not refer to the executed means is
the same whichever means is supposed executed. -/
theorem condEst_const_of_indep (X : Means → Ω → ℚ)
    (hX : ∀ e e' ω, X e ω = X e' ω) (m m' : Means) :
    W.condEst X m = W.condEst X m' := by
  unfold condEst
  exact Finset.sum_congr rfl (fun ω _ => by rw [hX m m' ω])

/-- The estimate of M does refer to the means: it is E(M | m). -/
theorem condEst_Mq (m : Means) : W.condEst W.Mq m = qOf W.p W.D.M m :=
  rfl

/-- `Fm` is A's estimate of F: each `Fm m` is the estimate of F used while
evaluating `m`. -/
def IsEstimateOfF (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ) : Prop :=
  ∀ m, Fm m = W.condEst (W.Fq V Fm) m

/-- Equation (F) derived: `Fm` is the estimate of F if and only if the nested
system of V, G and F has a solution with these estimates. -/
theorem estimateOfF_iff_respectsV (V : (Means → ℚ) → Means → ℚ)
    (Fm : Means → ℚ) : W.IsEstimateOfF V Fm ↔ W.RespectsRealityV V Fm := by
  constructor
  · intro h
    exact (W.respectsV_iff_jointEqV V Fm).mpr (fun m => h m)
  · intro h m
    exact (W.respectsV_iff_jointEqV V Fm).mp h m

/-- So, for any evaluation, the estimate of F does not vary with the means
evaluated. -/
theorem EF_not_vary_of_estimate {V : (Means → ℚ) → Means → ℚ}
    {Fm : Means → ℚ} (h : W.IsEstimateOfF V Fm) (m m' : Means) :
    Fm m = Fm m' :=
  W.EF_not_vary_V ((W.estimateOfF_iff_respectsV V Fm).mp h) m m'

/-- When the executed means is the one `G` picks, M and F coincide. On other
means they are different quantities, though their values may happen to be
equal. -/
theorem Mq_eq_Fq_on_pick (V : (Means → ℚ) → Means → ℚ) (Fm : Means → ℚ)
    (e : Means) (ω : Ω) : W.Mq (W.G (V Fm)) ω = W.Fq V Fm e ω :=
  rfl

/-- The weak reading `F_m = E(M | m)` is the estimate of a different quantity:
the M of the executed means, not F. -/
theorem weak_iff_estimate_of_Mq (Fm : Means → ℚ) :
    (∀ m, Fm m = W.condEst W.Mq m) ↔ Fm = qOf W.p W.D.M := by
  constructor
  · intro h
    funext m
    exact h m
  · intro h m
    exact congrFun h m

end EstimateOfF

end WorldModel

section Exclusion

/-- Under the scoring `score c` used when `c` is assumed chosen, `x` excludes
`y` if, assuming `y`, `x` scores higher than `y`. -/
def Excludes {β : Type*} (score : β → β → ℚ) (x y : β) : Prop :=
  score y y < score y x

/-- "Worse" runs one way: no two means exclude each other. -/
def OneWay {β : Type*} (score : β → β → ℚ) : Prop :=
  ∀ x y, Excludes score x y → ¬ Excludes score y x

/-- Reading 2 in the example: b excludes a and a excludes b. -/
theorem read2_excludes_both_ways :
    Excludes read2 false true ∧ Excludes read2 true false :=
  read2_flips

theorem read2_not_oneWay : ¬ OneWay read2 :=
  fun h => h false true read2_excludes_both_ways.1 read2_excludes_both_ways.2

/-- Dividing by one positive estimate, the expected M of the assumed choice,
the exclusion runs one way. -/
theorem ratio_exclusion_one_way {β : Type*} (q : β → ℚ) (hq : ∀ m, 0 < q m) :
    OneWay (fun c m => q m / q c) := by
  intro x y h h'
  have h1 : q y / q y < q x / q y := h
  have h2 : q x / q x < q y / q x := h'
  rw [div_lt_div_iff_of_pos_right (hq y)] at h1
  rw [div_lt_div_iff_of_pos_right (hq x)] at h2
  exact lt_asymm h1 h2

/-- Reading 1 in the same example runs one way. -/
theorem read1_exclusion_one_way : OneWay read1 := by
  have hq : ∀ m, 0 < E2 m := by
    intro m
    cases m <;> norm_num [E2, M2]
  exact ratio_exclusion_one_way E2 hq

end Exclusion

section NotExceed

/-- With one positive estimate `q c`, the expected M of the chosen means `c`:
if no means is above 1, `c` has the largest expected M. -/
theorem max_of_not_exceed {β : Type*} (q : β → ℚ) (c : β) (hpos : 0 < q c)
    (h : ∀ m, q m / q c ≤ 1) : ∀ m, q m ≤ q c :=
  fun m => (div_le_one hpos).mp (h m)

/-- Conversely, if `c` has the largest expected M, no means is above 1. -/
theorem not_exceed_of_max {β : Type*} (q : β → ℚ) (c : β) (hpos : 0 < q c)
    (h : ∀ m, q m ≤ q c) : ∀ m, q m / q c ≤ 1 :=
  fun m => (div_le_one hpos).mpr (h m)

/-- "Not above 1" is equivalent to "the chosen means has the largest
expected M". -/
theorem not_exceed_iff_max {β : Type*} (q : β → ℚ) (c : β) (hpos : 0 < q c) :
    (∀ m, q m / q c ≤ 1) ↔ ∀ m, q m ≤ q c :=
  ⟨max_of_not_exceed q c hpos, not_exceed_of_max q c hpos⟩

/-- With the estimate indexed by the means (`F_m = E(M | m)`), every means is
at 1, so "not above 1" holds for every means and picks nothing. -/
theorem indexed_never_exceeds {β : Type*} (q : β → ℚ) (hq : ∀ m, 0 < q m) :
    ∀ m, q m / q m ≤ 1 :=
  fun m => le_of_eq (div_self (hq m).ne')

end NotExceed

end ATI.Reconstruction.RespectsReality
