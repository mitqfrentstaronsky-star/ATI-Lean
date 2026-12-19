import ATI.Reconstruction.T19Chain

/-!
# P* with fixed content over varying represented processes

`T19Chain.pstar_d24_eq_expected_M` lets every branch carry its own
`FiniteClosureWitness`, and each witness carries its own purpose model `M`,
magnitude carrier `C` and weights. So, taken alone, it shows that each branch's
*own* P* has indicator 1, not that one P*, fixed before the comparison, is
achieved on every branch.

Here the content of P* is fixed once (`FixedContent`: the purpose model, the
carrier and the weights of interactions), and only the represented process
varies (`Development`: the history, its closure context, its roots and their
endpoints, its events). Every branch of a comparison is a development *for the
same* fixed content. The target criterion is one function of the development
(`fixedTarget`), and the indicator of that one criterion is 1 on every closed
development. No choosing mechanism, optimality condition or common estimate
appears among the parameters.
-/

namespace ATI.Reconstruction.PStarFixedContent

open ATI.Reconstruction

universe u

/-- The fixed part of P*: the purpose model, the magnitude carrier, and the
weight of each interaction (its magnitude), with every magnitude positive. -/
structure FixedContent (St Tok Ev Val : Type u) where
  M : PurposeStructure.Model St Tok St
  C : Magnitude.Carrier Val
  weight : Ev → Val
  positive : ∀ e, C.lt C.zero (weight e)

/-- The varying part: one represented development (a finite history that closes),
read with the fixed content `P`. -/
structure Development {St Tok Ev Val : Type u} (Rt Pt : Type u)
    (P : FixedContent St Tok Ev Val) where
  A : Facts.Frame St Rt Nat Pt
  stateAt : Nat → St
  horizon : Nat → Prop
  K : HistoricalClosure.Context A stateAt horizon Ev
  R : PurposeT19.RootMeaning K P.M
  events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K))
  generated : Nat
  roots : List (HistoricalClosure.Selected A stateAt horizon)
  nonempty : roots ≠ []
  complete : ∀ r, r ∈ roots
  time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b
  position_actual : ∀ t, K.position (stateAt t) = t

variable {St Tok Ev Val Rt Pt : Type u} {P : FixedContent St Tok Ev Val}

/-- The one target criterion of P*, as a function of the represented development:
the meaning on the closure of that development has reached its full amount,
counted with the fixed carrier and weights. -/
def fixedTarget (P : FixedContent St Tok Ev Val) (d : Development Rt Pt P) : St → Prop :=
  FiniteClosureContent.FullAmountReached (HistoricalClosure.closureFrame d.K) P.C P.weight
    d.events

/-- The witness of a development: its purpose model, carrier and weights are the
fixed ones, by construction. -/
def Development.toWitness (d : Development Rt Pt P) :
    T19Chain.FiniteClosureWitness St Rt Pt Ev Val Tok where
  A := d.A
  stateAt := d.stateAt
  horizon := d.horizon
  K := d.K
  M := P.M
  R := d.R
  C := P.C
  weight := P.weight
  events := d.events
  positive := fun e _ => P.positive e
  generated := d.generated
  roots := d.roots
  nonempty := d.nonempty
  complete := d.complete
  time_order := d.time_order
  position_actual := d.position_actual

/-- The witness carries the fixed content, not a content of its own. -/
theorem toWitness_content (d : Development Rt Pt P) :
    d.toWitness.M = P.M ∧ d.toWitness.C = P.C ∧ d.toWitness.weight = P.weight :=
  ⟨rfl, rfl, rfl⟩

/-- The P* that the witness interprets has as target exactly the one fixed
criterion applied to that development. -/
theorem witness_target_eq_fixed (d : Development Rt Pt P) :
    (GeneratedPStarClosure.pStarPurpose d.K P.M d.R P.C P.weight d.events
      (fun e _ => P.positive e)).target = fixedTarget P d := rfl

/-- The fixed criterion is achieved on every closed development: the indicator of
the one P* is 1 on each, whichever development it is. -/
theorem fixed_chi_eq_one (d : Development Rt Pt P) : d.toWitness.chi = 1 :=
  T19Chain.FiniteClosureWitness.chi_eq_one d.toWitness

/-- D24 for the one fixed P*: on branches that are developments for the same fixed
content, E[χ M] = E[M]. -/
theorem fixed_pstar_d24_eq_expected_M (l : List (ℚ × Development Rt Pt P × ℚ))
    (hp : ∀ b ∈ l, 0 ≤ b.1) (hM : ∀ b ∈ l, 0 ≤ b.2.2) :
    FullAmountChain.expectedChiM
        (T19Chain.branchesWithChi (l.map (fun b => (b.1, b.2.1.toWitness, b.2.2)))) =
      FullAmountChain.expectedM
        (T19Chain.branchesWithChi (l.map (fun b => (b.1, b.2.1.toWitness, b.2.2)))) := by
  apply T19Chain.pstar_d24_eq_expected_M
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact hp c hc
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact hM c hc

/-- Every branch of the list is evaluated with the same content. -/
theorem branches_share_content (l : List (ℚ × Development Rt Pt P × ℚ)) :
    ∀ b ∈ l.map (fun b => (b.1, b.2.1.toWitness, b.2.2)),
      b.2.1.M = P.M ∧ b.2.1.C = P.C ∧ b.2.1.weight = P.weight := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact toWitness_content c.2.1

/-! ## Link to SameRule (the premise of `ATIT19Main.t19_end_to_end`)

`SameRuleChi` values each branch by χ · (window M), with χ the indicator of P* on
that branch. When the indicator is the one of the fixed P* on the branch's
development, it is 1 on every branch (`fixed_chi_eq_one`), so the χ-valuation is
the plain window-M valuation, which is exactly `SameRule`. The window predicate
and the weights of `contentRule` are the same on every branch: they are
parameters of the rule, not of the branch. -/

section SameRuleLink

variable {Means Ev' : Type*} [Fintype Means] [DecidableEq Means]

/-- The branch lists with the fixed P*'s indicator as flag. -/
noncomputable def chiRep (rep : Means → List (ℚ × Development Rt Pt P × List Ev')) :
    Means → List (ℚ × Bool × List Ev') :=
  fun m => (rep m).map (fun b => (b.1, decide (b.2.1.toWitness.chi = 1), b.2.2))

/-- The represented event lists, without the developments. -/
def plainRep (rep : Means → List (ℚ × Development Rt Pt P × List Ev')) :
    Means → List (ℚ × List Ev') :=
  fun m => (rep m).map (fun b => (b.1, b.2.2))

omit [Fintype Means] [DecidableEq Means] in
/-- If every branch is valued by the fixed P*'s indicator times its window M
(`SameRuleChi` with the fixed P*'s flags), then every branch is valued by its
window M (`SameRule`), the premise `ATIT19Main.t19_end_to_end` uses. -/
theorem sameRule_of_fixed (B : FirstOrderPolicy.OutcomeModel Means)
    (rep : Means → List (ℚ × Development Rt Pt P × List Ev'))
    (inWindow : Ev' → Prop) [DecidablePred inWindow] (w : Ev' → ℚ)
    (h : T19Chain.SameRuleChi B (chiRep rep) inWindow w) :
    FullAmountChain.SameRule B (plainRep rep) (FullAmountChain.contentRule inWindow w) := by
  intro m
  rw [h m]
  simp only [chiRep, plainRep, List.map_map]
  apply List.map_congr_left
  intro b _
  simp [fixed_chi_eq_one]

/-- Hence, for the fixed P*, D24's value of every means is its expected window M. -/
theorem fixed_qhat_eq_expected_window_M (V : FirstOrderPolicy.PureQEvaluator)
    (B : FirstOrderPolicy.OutcomeModel Means)
    (rep : Means → List (ℚ × Development Rt Pt P × List Ev'))
    (inWindow : Ev' → Prop) [DecidablePred inWindow] (w : Ev' → ℚ)
    (h : T19Chain.SameRuleChi B (chiRep rep) inWindow w) (m : Means) :
    FirstOrderPolicy.qhat V B m =
      ((plainRep rep m).map (fun b => b.1 * FullAmountChain.contentRule inWindow w b.2)).sum :=
  FullAmountChain.pstar_qhat_eq_expected_window_M V B (plainRep rep) inWindow w
    (sameRule_of_fixed B rep inWindow w h) m

end SameRuleLink

end ATI.Reconstruction.PStarFixedContent
