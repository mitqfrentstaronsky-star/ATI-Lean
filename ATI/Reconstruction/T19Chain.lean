import ATI.Reconstruction.T19
import ATI.Reconstruction.D16
import ATI.Reconstruction.PStarRealizationDegree
import ATI.Reconstruction.GeneratedPStarClosure
import ATI.Reconstruction.DirectGeneration
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The T19 chain, minimal version.

The current main theorem is in ATIT19Main.

| Premise | Source in the papers | Status |
|---|---|---|
| `rules : T19.SourceRules` | T19 steps 2–3 | Paper II's own |
| `highest : D16.RootPossibilityNorm` | D16(iv) | Paper II's own |
| `positive` | Lemma 1.1 | Paper I's own (an interface in this repository) |
| (window nonempty) | — | DERIVED from `roots ≠ []` (`window_nonempty_of_roots`) |
| (T19 span vs P* window) | T19 steps 4–5, L-PCO | DERIVED (§2c): F_S = C + F_W by additivity given W ⊆ S (`span_decomposition`); the past prefix C and either normalization leave the ranking unchanged |
| (relevant window) | T19 step 4 "relevant window", L-DET (it ends at tend(P*)) | DERIVED: union = after-tend(P*) part + relevant window (`union_eq_beyond_plus_relevant`); relevant window = past prefix before tgen(P*) + P*'s window (`relevant_eq_prefix_plus_pstar`). No troot, no horizon premise |
| (one F across layers) | L-FFA, Paper I finite measure | DERIVED (§2b): T19's full amount = `factualFull` of the history built from Paper I's event measure = layer-8 content rule on the actual window; inputs: an advancing stage sequence and a freeze stage where all roots are achieved |
| finite `roots`, `events`, `Means` | none | Lean implementation restriction |
| `V : PureQEvaluator` | L-MC | Additive expectation representation in ATILMCAdditive |
| `SameRule` | Shared window measurement | Existing representation rule transports branch weights |
| `IsEstimateOfF` | L-FIX | Joint estimate equation |
| `D10Remainder` | Paper II, L-FIX (iii) | Definition of the P* full amount, formalized as a named condition |
| Coverage | L-PCO, L-QMI | Proved by ATIT19Bridge.coverage |
| Selected means is feasible | D24 | Guaranteed by the choosing mechanism's output type |
| P* enters P(A) as a root | Cor 19.4 via D16(ii); SE-open-prob ⊆ SE-open ⊆ SE (D26, D20) | DERIVED (`T19Setup.pstar_root`) from the D16(ii) source rule `DirectGeneration.Rule`; root = operative ∧ independent, so not a sub-purpose (D17) |
| P* selected (for §2c's window) | Eligible = RootsOn ∧ Possible | DERIVED (`T19Setup.pstar_is_selected`): root by D16(ii), held on the horizon, possible by the common-endpoint argument in T19's own closure (`T19Setup.pstar_possible`); inputs `contentIsTarget` (the generated purpose's target is its content) and `position_actual` (clock identification) |

-/
namespace ATI.Reconstruction.T19Chain
open FirstOrderPolicy PStarRealizationDegree

universe u v i j e

variable {State : Type u} {Goal : Type v} {Index : Type i}
variable {Point : Type j} {Event : Type e}

/-- ℚ as a D5 magnitude carrier: the numerical representation used by the
prospective layer (L-NAS embeddability). -/
def ratCarrier : Magnitude.Carrier ℚ where
  zero := 0
  add := fun a b => a + b
  lt := fun a b => a < b
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  lt_irrefl := fun a => lt_irrefl a
  lt_trans := fun _ _ _ hab hbc => lt_trans hab hbc
  add_lt_add_right := fun _ _ _ h => by simpa using h

/-- Notation: T19's universe window. -/
abbrev Win {A : Facts.Frame State Goal Index Point} {stateAt : Index → State}
    {horizon : Index → Prop} (K : HistoricalClosure.Context A stateAt horizon Event) :
    PaperI.History.Record Event :=
  FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K)

/-! ## 1. T19's normative conclusion -/

theorem t19_ought_full_amount
    (A : Facts.Frame State Goal Index Point) (N : Normative.Layer State)
    (stateAt : Index → State) (horizon : Index → Prop)
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon)
    (x : State) (highest : D16.RootPossibilityNorm A N x)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) (complete : ∀ r, r ∈ roots)
    (weight : Event → ℚ) (events : PaperI.FiniteMeasure.Enumeration (Win K))
    (positive : ∀ ev, Win K ev → 0 < weight ev) :
    N.ought x (FiniteClosureContent.FullAmountReached
      (HistoricalClosure.closureFrame K) ratCarrier weight events) :=
  T19.derivation_sound A N (HistoricalClosure.achievementSpan K) stateAt horizon
    rules x highest _
    (T19.derive_universe_closure A stateAt horizon K x roots nonempty complete
      ratCarrier weight events positive)

/-! ## 2. The full amount F -/

/-- Notation: the full amount named by the ought of stage 1. -/
def t19FullAmount {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (weight : Event → ℚ) (events : PaperI.FiniteMeasure.Enumeration (Win K)) : ℚ :=
  PaperI.FiniteMeasure.amount ratCarrier weight events

/-- Every root's achievement endpoint event lies in the universe window. -/
theorem endpoint_in_window {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (r : Root) :
    FiniteClosureContent.UniverseWindow F (F.endpointEvent r) := by
  refine ⟨F.endpoint_actual r, r, ?_⟩
  rw [F.endpoint_position]
  exact ⟨(F.resolved r).after_generation, F.timeline.refl _⟩

/-- The window is nonempty as soon as some root is selected: no separate
nonemptiness premise is needed. -/
theorem window_nonempty_of_roots {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (events : PaperI.FiniteMeasure.Enumeration (Win K))
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) : events.events ≠ [] := by
  intro hnil
  obtain ⟨r, _⟩ := List.exists_mem_of_ne_nil roots nonempty
  have hmem := (events.represents
    ((HistoricalClosure.closureFrame K).endpointEvent r)).mpr
    (endpoint_in_window (HistoricalClosure.closureFrame K) r)
  rw [hnil] at hmem
  simp at hmem

theorem t19_amount_positive {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (weight : Event → ℚ) (events : PaperI.FiniteMeasure.Enumeration (Win K))
    (positive : ∀ ev, Win K ev → 0 < weight ev)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ []) : 0 < t19FullAmount K weight events :=
  PaperI.FiniteMeasure.positive_total_of_nonempty ratCarrier weight events.events
    (fun ev hev => positive ev ((events.represents ev).mp hev))
    (window_nonempty_of_roots K events roots nonempty)

/-! ## 2b. One F across the layers

Paper I's finite event measure builds Paper II's actual history. The factual
full amount of FullAmountChain layer 6, the layer-8 content rule applied to
the actual window, and T19's full amount are then one number, proved rather
than named alike.

Inputs: a sequence of actual states whose positions advance along the
timeline, and a freeze stage at which every selected root is achieved. For
possible roots the latter is factual (D8); it is a premise here, not a norm. -/

theorem total_rat_eq_sum (w : Event → ℚ) (l : List Event) :
    Magnitude.total ratCarrier w l = (l.map w).sum := by
  induction l with
  | nil => simp [Magnitude.total, ratCarrier]
  | cons ev es ih =>
      show w ev + Magnitude.total ratCarrier w es = _
      rw [ih]
      simp

theorem filter_sum_mono (w : Event → ℚ) (l : List Event) (k₁ k₂ : Event → Bool)
    (hk : ∀ ev ∈ l, k₁ ev = true → k₂ ev = true) (hw : ∀ ev ∈ l, 0 ≤ w ev) :
    ((l.filter k₁).map w).sum ≤ ((l.filter k₂).map w).sum := by
  induction l with
  | nil => simp
  | cons ev es ih =>
      have ih' := ih (fun x hx => hk x (List.mem_cons_of_mem ev hx))
        (fun x hx => hw x (List.mem_cons_of_mem ev hx))
      have hev := hw ev List.mem_cons_self
      by_cases h1 : k₁ ev = true
      · have h2 := hk ev List.mem_cons_self h1
        simp [List.filter_cons, h1, h2]
        all_goals linarith
      · by_cases h2 : k₂ ev = true
        · simp [List.filter_cons, h1, h2]
          all_goals linarith
        · simp [List.filter_cons, h1, h2]
          all_goals linarith

theorem stage_le {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    (stage : ℕ → State)
    (advance : ∀ n, F.timeline.le (F.position (stage n)) (F.position (stage (n + 1))))
    {a b : ℕ} (h : a ≤ b) :
    F.timeline.le (F.position (stage a)) (F.position (stage b)) := by
  induction h with
  | refl => exact F.timeline.refl _
  | step _ ih => exact F.timeline.trans ih (advance _)

/-- Paper II's actual history, built from Paper I's finite event measure:
the accumulated M at stage n is the M of the window events present there. -/
noncomputable def historyOfStages {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    (w : Event → ℚ)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    (nonneg : ∀ ev, FiniteClosureContent.UniverseWindow F ev → 0 ≤ w ev)
    (stage : ℕ → State)
    (advance : ∀ n, F.timeline.le (F.position (stage n)) (F.position (stage (n + 1))))
    (freeze : ℕ) : FullAmountChain.ActualHistory where
  accumulated n := Magnitude.total ratCarrier w
    (events.events.filter (FiniteClosureContent.present F (stage n)))
  freeze := freeze
  monotone := by
    intro a b hab
    show Magnitude.total ratCarrier w
        (events.events.filter (FiniteClosureContent.present F (stage a))) ≤
      Magnitude.total ratCarrier w
        (events.events.filter (FiniteClosureContent.present F (stage b)))
    rw [total_rat_eq_sum, total_rat_eq_sum]
    apply filter_sum_mono
    · intro ev _ hp
      exact (FiniteClosureContent.present_iff F _ ev).mpr
        (F.timeline.trans ((FiniteClosureContent.present_iff F _ ev).mp hp)
          (stage_le F stage advance hab))
    · intro ev hev
      exact nonneg ev ((events.represents ev).mp hev)

theorem factualFull_of_stages {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    (w : Event → ℚ)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    (nonneg : ∀ ev, FiniteClosureContent.UniverseWindow F ev → 0 ≤ w ev)
    (stage : ℕ → State)
    (advance : ∀ n, F.timeline.le (F.position (stage n)) (F.position (stage (n + 1))))
    (freeze : ℕ)
    (reach : FiniteClosureContent.FullAmountReached F ratCarrier w events (stage freeze)) :
    FullAmountChain.factualFull (historyOfStages F w events nonneg stage advance freeze) =
      PaperI.FiniteMeasure.amount ratCarrier w events :=
  reach

theorem factualFull_of_achieved {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    (w : Event → ℚ)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    (positive : ∀ ev, FiniteClosureContent.UniverseWindow F ev → 0 < w ev)
    (stage : ℕ → State)
    (advance : ∀ n, F.timeline.le (F.position (stage n)) (F.position (stage (n + 1))))
    (freeze : ℕ) (achieved : FiniteClosureContent.AllAchieved F (stage freeze)) :
    FullAmountChain.factualFull
        (historyOfStages F w events (fun ev h => (positive ev h).le) stage advance freeze) =
      PaperI.FiniteMeasure.amount ratCarrier w events :=
  factualFull_of_stages F w events _ stage advance freeze
    ((FiniteClosureContent.all_achieved_iff_full_amount F ratCarrier w events positive
      (stage freeze)).mp achieved)

/-- T19's full amount is the factual full amount of the actual history. -/
theorem t19_factualFull_eq {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (weight : Event → ℚ) (events : PaperI.FiniteMeasure.Enumeration (Win K))
    (positive : ∀ ev, Win K ev → 0 < weight ev)
    (stage : ℕ → State)
    (advance : ∀ n, (HistoricalClosure.closureFrame K).timeline.le
      ((HistoricalClosure.closureFrame K).position (stage n))
      ((HistoricalClosure.closureFrame K).position (stage (n + 1))))
    (freeze : ℕ)
    (achieved : FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame K)
      (stage freeze)) :
    FullAmountChain.factualFull
        (historyOfStages (HistoricalClosure.closureFrame K) weight events
          (fun ev h => (positive ev h).le) stage advance freeze) =
      t19FullAmount K weight events :=
  factualFull_of_achieved _ weight events positive stage advance freeze achieved

/-- Layer 6 on T19's history: progress reaches 1 at the freeze stage. -/
theorem t19_progress_end {A : Facts.Frame State Goal Index Point}
    {stateAt : Index → State} {horizon : Index → Prop}
    (K : HistoricalClosure.Context A stateAt horizon Event)
    (weight : Event → ℚ) (events : PaperI.FiniteMeasure.Enumeration (Win K))
    (positive : ∀ ev, Win K ev → 0 < weight ev)
    (roots : List (HistoricalClosure.Selected A stateAt horizon))
    (nonempty : roots ≠ [])
    (stage : ℕ → State)
    (advance : ∀ n, (HistoricalClosure.closureFrame K).timeline.le
      ((HistoricalClosure.closureFrame K).position (stage n))
      ((HistoricalClosure.closureFrame K).position (stage (n + 1))))
    (freeze : ℕ)
    (achieved : FiniteClosureContent.AllAchieved (HistoricalClosure.closureFrame K)
      (stage freeze)) :
    FullAmountChain.progress
        (historyOfStages (HistoricalClosure.closureFrame K) weight events
          (fun ev h => (positive ev h).le) stage advance freeze) freeze = 1 := by
  apply FullAmountChain.progress_end
  rw [t19_factualFull_eq K weight events positive stage advance freeze achieved]
  exact t19_amount_positive K weight events positive roots nonempty

/-- Layer 8's content rule, applied to the actual window, gives the same F. -/
theorem actual_contentRule_eq_amount {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event)
    [DecidablePred (FiniteClosureContent.UniverseWindow F)]
    (w : Event → ℚ)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F)) :
    FullAmountChain.contentRule (FiniteClosureContent.UniverseWindow F) w events.events =
      PaperI.FiniteMeasure.amount ratCarrier w events := by
  unfold FullAmountChain.contentRule
  rw [FullAmountChain.window_amount_eq_total _ w events.events
    (fun ev hev => (events.represents ev).mp hev)]
  show _ = Magnitude.total ratCarrier w events.events
  rw [total_rat_eq_sum]

/-! ## 2c. T19's span and P*'s window: additive decomposition

T19's span S may begin before P* is generated; P*'s window W (L-PCO) need
not equal it. Two full amounts are then connected by additivity, not
equality: F_S = C + F_W, C the amount of S outside W. `sub` (W ⊆ S) is the
condition that event attribution and causal scope agree; without it there is
no decomposition (an event of W outside S is not counted by F_S). A common
past prefix C and normalization by either positive full amount leave the
ranking of means after P*'s generation unchanged. -/

theorem sum_filter_split (w : Event → ℚ) (p : Event → Prop) [DecidablePred p]
    (l : List Event) :
    (l.map w).sum = ((l.filter (fun e => decide (p e))).map w).sum +
      ((l.filter (fun e => !decide (p e))).map w).sum := by
  induction l with
  | nil => simp
  | cons ev es ih =>
      by_cases hp : p ev
      · simp [List.filter_cons, hp, ih]
        all_goals ring
      · simp [List.filter_cons, hp, ih]
        all_goals ring

/-- Paper I enumeration of a sub-record, by filtering. -/
def subEnumeration {S W : PaperI.History.Record Event}
    (a : PaperI.FiniteMeasure.Enumeration S) (sub : ∀ e, W e → S e)
    [DecidablePred W] : PaperI.FiniteMeasure.Enumeration W where
  events := a.events.filter (fun e => decide (W e))
  nodup := List.Nodup.filter _ a.nodup
  represents := by
    intro e
    simp only [List.mem_filter, decide_eq_true_eq, a.represents]
    exact ⟨fun h => h.2, fun h => ⟨sub e h, h⟩⟩

/-- F_S = C + F_W. -/
theorem span_decomposition {S W : PaperI.History.Record Event} (w : Event → ℚ)
    (a : PaperI.FiniteMeasure.Enumeration S) (sub : ∀ e, W e → S e)
    [DecidablePred W] (b : PaperI.FiniteMeasure.Enumeration W) :
    PaperI.FiniteMeasure.amount ratCarrier w a =
      ((a.events.filter (fun e => !decide (W e))).map w).sum +
        PaperI.FiniteMeasure.amount ratCarrier w b := by
  rw [PaperI.FiniteMeasure.amount_independent_of_enumeration ratCarrier w b
    (subEnumeration a sub)]
  show Magnitude.total ratCarrier w a.events =
    _ + Magnitude.total ratCarrier w (a.events.filter (fun e => decide (W e)))
  rw [total_rat_eq_sum, total_rat_eq_sum, sum_filter_split w W a.events]
  ring

theorem prefix_shift_ranking (C a b : ℚ) : C + a < C + b ↔ a < b :=
  add_lt_add_iff_left C

/-- The past prefix is a constant under every means: E^m[C + M] = C + E^m[M]. -/
theorem expected_prefix_shift (C : ℚ) (ps : List (ℚ × ℚ))
    (hsum : (ps.map Prod.fst).sum = 1) :
    (ps.map (fun b => b.1 * (C + b.2))).sum =
      C + (ps.map (fun b => b.1 * b.2)).sum := by
  have key : ∀ qs : List (ℚ × ℚ), (qs.map (fun b => b.1 * (C + b.2))).sum =
      C * (qs.map Prod.fst).sum + (qs.map (fun b => b.1 * b.2)).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
  rw [key, hsum, mul_one]

theorem qhat_prefix_shift (V : PureQEvaluator) {Means : Type*}
    (B : OutcomeModel Means) (C : ℚ) (m : Means) :
    V.value ((B.branches m).map (fun b => (b.1, C + b.2))) = C + qhat V B m := by
  unfold qhat
  simp only [pureQEvaluator_eq_expectation, List.map_map]
  exact expected_prefix_shift C _ (B.normalized m)

/-- Normalizing by F_S = C + F_W or by F_W gives the same ranking. -/
theorem normalized_prefix_ranking (C F a b : ℚ) (hT : 0 < C + F) (hF : 0 < F) :
    (C + a) / (C + F) < (C + b) / (C + F) ↔ a / F < b / F := by
  rw [div_lt_div_iff_of_pos_right hT, div_lt_div_iff_of_pos_right hF,
    add_lt_add_iff_left]

/-! ### T19's relevant window ends at P*'s evaluation point

T19's "relevant window" (step 4) ends at tend(P*) = τ, the
determinate evaluation point of P* (L-DET). Events after τ lie outside every
represented development, so they are not compared by any choice. Hence:
* the full union of root windows = events after tend(P*) + the relevant window
  (`union_eq_beyond_plus_relevant`);
* the relevant window = events before tgen(P*) (a past prefix C) + P*'s window
  (`relevant_eq_prefix_plus_pstar`), with no premise about other purposes'
  endpoints. No troot, no horizon inclusion, no modelling premise for
  ordinary purposes. -/

/-- The actual events of P*'s window. -/
def PStarWindowEvents {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root) :
    PaperI.History.Record Event :=
  fun ev => F.actualUniverseEvent ev ∧
    Lifecycle.Window (F.resolved pstar) (F.eventPosition ev)

/-- T19's relevant window: root-window events up to P*'s evaluation point. -/
def RelevantWindow {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root) :
    PaperI.History.Record Event :=
  fun ev => FiniteClosureContent.UniverseWindow F ev ∧
    F.timeline.le (F.eventPosition ev) (F.resolved pstar).endpoint

theorem union_eq_beyond_plus_relevant {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root)
    (w : Event → ℚ)
    (events : PaperI.FiniteMeasure.Enumeration (FiniteClosureContent.UniverseWindow F))
    [DecidablePred (RelevantWindow F pstar)]
    (rel : PaperI.FiniteMeasure.Enumeration (RelevantWindow F pstar)) :
    PaperI.FiniteMeasure.amount ratCarrier w events =
        ((events.events.filter
          (fun e => !decide (RelevantWindow F pstar e))).map w).sum +
          PaperI.FiniteMeasure.amount ratCarrier w rel ∧
      ∀ ev ∈ events.events.filter (fun e => !decide (RelevantWindow F pstar e)),
        ¬ F.timeline.le (F.eventPosition ev) (F.resolved pstar).endpoint := by
  refine ⟨span_decomposition w events (fun ev h => h.1) rel, ?_⟩
  intro ev hev hle
  rw [List.mem_filter] at hev
  obtain ⟨hmem, hnot⟩ := hev
  have hout : ¬ RelevantWindow F pstar ev := by simpa using hnot
  exact hout ⟨(events.represents ev).mp hmem, hle⟩

theorem relevant_eq_prefix_plus_pstar {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root)
    (w : Event → ℚ)
    (rel : PaperI.FiniteMeasure.Enumeration (RelevantWindow F pstar))
    [DecidablePred (PStarWindowEvents F pstar)]
    (b : PaperI.FiniteMeasure.Enumeration (PStarWindowEvents F pstar)) :
    PaperI.FiniteMeasure.amount ratCarrier w rel =
        ((rel.events.filter
          (fun e => !decide (PStarWindowEvents F pstar e))).map w).sum +
          PaperI.FiniteMeasure.amount ratCarrier w b ∧
      ∀ ev ∈ rel.events.filter (fun e => !decide (PStarWindowEvents F pstar e)),
        ¬ F.timeline.le (F.generated pstar) (F.eventPosition ev) := by
  refine ⟨span_decomposition w rel (fun ev h => ⟨⟨h.1, pstar, h.2⟩, h.2.2⟩) b, ?_⟩
  intro ev hev hge
  rw [List.mem_filter] at hev
  obtain ⟨hmem, hnot⟩ := hev
  have hout : ¬ PStarWindowEvents F pstar ev := by simpa using hnot
  have hrel := (rel.represents ev).mp hmem
  exact hout ⟨hrel.1.1, hge, hrel.2⟩

/-- Why the relevant window must end at τ: a part after the evaluation point
need not be a common constant (9 + 0 versus 6 + 5 reverses the ranking). -/
theorem post_horizon_part_can_reverse_ranking :
    ∃ a₁ a₂ o₁ o₂ : ℚ, a₂ < a₁ ∧ a₁ + o₁ < a₂ + o₂ :=
  ⟨9, 6, 0, 5, by norm_num, by norm_num⟩

/-! ## 3. F3 from the D7 definition of advancement -/

variable {Means : Type*} [Fintype Means] [DecidableEq Means]

/-- P*'s realization degree of a represented means, relative to the one F. -/
def pstarDegreeOf (V : PureQEvaluator) (B : OutcomeModel Means) (F : ℚ)
    (m : Means) : ℚ :=
  realizationDegree pstarStructure F (qhat V B m) true

theorem pstarDegreeOf_eq (V : PureQEvaluator) (B : OutcomeModel Means) (F : ℚ) :
    pstarDegreeOf V B F = fun m => qhat V B m / F := by
  funext m
  simp [pstarDegreeOf, realizationDegree, pstarStructure]


/-! ## 4. End to end -/


/-! ## 4. D7 with "advancement" defined

Advancement is the increase of the degree of target realization. So
P*'s dominance is BUILT from the degree instead of being an arbitrary
relation, and `DegreeAdvancement` becomes a theorem. What remains is D7's own
dominance clause for the final policy (`hdom`): no accessible policy realizes
more. -/


/-! ## 5. Short form

The same main theorem with its inputs bundled. `T19Setup`: the factual and
normative data of T19 (the paper's own conditions). `PStarChoice`: the
prospective data and D7's dominance clause. No new content: `T19Setup.main`
only calls `t19_end_to_end_d7`. -/

structure T19Setup (State : Type u) (Goal : Type v) (Index : Type i)
    (Point : Type j) (Event : Type e) where
  A : Facts.Frame State Goal Index Point
  N : Normative.Layer State
  stateAt : Index → State
  horizon : Index → Prop
  K : HistoricalClosure.Context A stateAt horizon Event
  rules : T19.SourceRules A N (HistoricalClosure.achievementSpan K) stateAt horizon
  x : State
  highest : D16.RootPossibilityNorm A N x
  roots : List (HistoricalClosure.Selected A stateAt horizon)
  nonempty : roots ≠ []
  complete : ∀ r, r ∈ roots
  weight : Event → ℚ
  events : PaperI.FiniteMeasure.Enumeration (Win K)
  positive : ∀ ev, Win K ev → 0 < weight ev

/-- T19's full amount F. -/
def T19Setup.F (S : T19Setup State Goal Index Point Event) : ℚ :=
  t19FullAmount S.K S.weight S.events

/-- T19's factual full amount is positive (L-POS (i), F > 0): the window
contains the endpoint event of a selected root, and every window event has
positive weight. -/
theorem T19Setup.F_pos (S : T19Setup State Goal Index Point Event) : 0 < S.F :=
  t19_amount_positive S.K S.weight S.events S.positive S.roots S.nonempty


/-! ## 6. hall: χ(P*) = 1 carried to the represented branches

A represented development is taken as input to the same D9 rule (`SameRule`).
If it is a finite history whose possible old roots resolve on a clock
(`FiniteClosureWitness`), the common-endpoint argument gives χ(P*) = 1 on it
(`GeneratedPStarClosure.finite_old_closure_implies_pstar_indicator_one`),
whichever development it is. So the Bool of every branch, computed by D9 on
that branch's development, is true, and D24's E[χM] is E[M]. No cognitive
condition: A need not know the theorem. The input is structural: each
represented development is such a finite witness. -/

structure FiniteClosureWitness (St Rt Pt Ev Val Tok : Type*) where
  A : Facts.Frame St Rt Nat Pt
  stateAt : Nat → St
  horizon : Nat → Prop
  K : HistoricalClosure.Context A stateAt horizon Ev
  M : PurposeStructure.Model St Tok St
  R : PurposeT19.RootMeaning K M
  C : Magnitude.Carrier Val
  weight : Ev → Val
  events : PaperI.FiniteMeasure.Enumeration
    (FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K))
  positive : ∀ event,
    FiniteClosureContent.UniverseWindow (HistoricalClosure.closureFrame K) event →
      C.lt C.zero (weight event)
  generated : Nat
  roots : List (HistoricalClosure.Selected A stateAt horizon)
  nonempty : roots ≠ []
  complete : ∀ r, r ∈ roots
  time_order : ∀ a b : Nat, K.timeline.le a b ↔ a ≤ b
  position_actual : ∀ t, K.position (stateAt t) = t

/-- D9 applied to the development: P*'s posterior indicator there. -/
noncomputable def FiniteClosureWitness.chi {St Rt Pt Ev Val Tok : Type*}
    (W : FiniteClosureWitness St Rt Pt Ev Val Tok) : Nat :=
  FactualPurposeQuantity.x
    (GeneratedPStarClosure.pStarEpisode W.K W.M W.R W.C W.weight W.events W.positive
      W.stateAt W.generated)

theorem FiniteClosureWitness.chi_eq_one {St Rt Pt Ev Val Tok : Type*}
    (W : FiniteClosureWitness St Rt Pt Ev Val Tok) : W.chi = 1 :=
  GeneratedPStarClosure.finite_old_closure_implies_pstar_indicator_one
    W.K W.M W.R W.C W.weight W.events W.positive W.generated W.roots W.nonempty
    W.complete W.time_order W.position_actual

/-- Branches (probability, represented development, represented window M),
with each Bool computed by D9 on its own development. -/
noncomputable def branchesWithChi {St Rt Pt Ev Val Tok : Type*}
    (l : List (ℚ × FiniteClosureWitness St Rt Pt Ev Val Tok × ℚ)) :
    List (ℚ × Bool × ℚ) :=
  l.map (fun b => (b.1, decide (b.2.1.chi = 1), b.2.2))

theorem hall_of_witnesses {St Rt Pt Ev Val Tok : Type*}
    (l : List (ℚ × FiniteClosureWitness St Rt Pt Ev Val Tok × ℚ)) :
    ∀ b ∈ branchesWithChi l, b.2.1 = true := by
  intro b hb
  unfold branchesWithChi at hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  simp [FiniteClosureWitness.chi_eq_one]

/-- D24 for P* is E[M] on witnessed branches: `hall` is now a theorem. -/
theorem pstar_d24_eq_expected_M {St Rt Pt Ev Val Tok : Type*}
    (l : List (ℚ × FiniteClosureWitness St Rt Pt Ev Val Tok × ℚ))
    (hp : ∀ b ∈ l, 0 ≤ b.1) (hM : ∀ b ∈ l, 0 ≤ b.2.2) :
    FullAmountChain.expectedChiM (branchesWithChi l) =
      FullAmountChain.expectedM (branchesWithChi l) :=
  FullAmountChain.expectedChiM_eq_of_certain_success _
    (by
      intro b hb
      unfold branchesWithChi at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact hp c hc)
    (by
      intro b hb
      unfold branchesWithChi at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      exact hM c hc)
    (hall_of_witnesses l)

/-! ## 7. P* enters P(A) as a root: Corollary 19.4 through D16(ii)

Cor 19.4 commentary: P* enters P(A) "through D16(ii) alone"; D16(ii) treats
the conversion of a valid conclusion into a purpose as definitional. The
repository's form is `DirectGeneration.Rule`: a valid
independent normative conclusion enters directly as a ROOT, its independent
authority inherited from the highest source (D16), not from serving another
purpose. Root = operative ∧ independent (`Facts.root_iff`), so P* is not a
sub-purpose (D17: P' is a sub-purpose of P if reaching P's target requires
passing through P''s target; D27) of any other purpose. SE-open-prob ⊆ SE-open
⊆ SE (D26, D20), and D16(ii) holds for all of SE-open. Input: `generate`, the D16(ii)
source rule for this agent. -/

theorem T19Setup.pstar_root (S : T19Setup State Goal Index Point Event)
    (content : Goal → Normative.Claim State)
    (generate : DirectGeneration.Rule S.A content
      (T19.Derives S.A (HistoricalClosure.achievementSpan S.K) S.stateAt S.horizon) S.x) :
    ∃ p, S.A.root S.x p ∧ Normative.Equivalent (content p)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events) :=
  DirectGeneration.t19_enters_directly S.A S.stateAt S.horizon S.K S.x content generate
    S.roots S.nonempty S.complete ratCarrier S.weight S.events S.positive

/-- P* as a selected root of T19's closure. Root status comes from D16(ii)
(`pstar_root`); `RootsOn` from the reflection state lying on the actual
trajectory inside the horizon (`inside`, `hx`). The one remaining input is
P*'s factual possibility in the history-point form `Facts.Possible`
(L-PCO's posterior success; proved by the common-endpoint argument in the purpose-object
form, `GeneratedPStarClosure.finite_old_closure_implies_pstar_possible`). -/
theorem T19Setup.pstar_selected (S : T19Setup State Goal Index Point Event)
    (content : Goal → Normative.Claim State)
    (generate : DirectGeneration.Rule S.A content
      (T19.Derives S.A (HistoricalClosure.achievementSpan S.K) S.stateAt S.horizon) S.x)
    (t0 : Index) (inside : S.horizon t0) (hx : S.x = S.stateAt t0) :
    ∃ p, S.A.root S.x p ∧
      Normative.Equivalent (content p)
        (FiniteClosureContent.FullAmountReached
          (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events) ∧
      (Facts.Possible S.A p →
        ∃ r : HistoricalClosure.Selected S.A S.stateAt S.horizon, r.val = p) := by
  obtain ⟨p, hroot, hc⟩ := S.pstar_root content generate
  refine ⟨p, hroot, hc, fun hposs => ⟨⟨p, ?_⟩, rfl⟩⟩
  apply HistoricalRoots.held_later_possible_root_is_eligible S.A S.stateAt S.horizon
    t0 p inside _ hposs
  rw [← hx]
  exact hroot

/-! ### P*'s possibility in the same closure, and P* selected

No second frame is needed. K's resolutions are facts of the one actual history,
so take any time m after P*'s generation and after every selected root's
endpoint (finite roots on a total timeline, `exists_upper_bound`). At m every
selected root is achieved, so the full amount is reached, so P*'s content
holds, so P*'s target occurs: P* is possible (common-endpoint argument). Whether P* is
itself among the selected roots does not matter: its endpoint, if any, is
also before m. Inputs: `contentIsTarget` (the D16(ii)-generated purpose's
target is its content: the two target encodings agree), `position_actual`
(the trajectory state at index t sits at t). -/

theorem exists_upper_bound {ι : Type*} (T : Lifecycle.Timeline ι) (b : ι) (l : List ι) :
    ∃ m, T.le b m ∧ ∀ x ∈ l, T.le x m := by
  induction l with
  | nil => exact ⟨b, T.refl b, fun x hx => by simp at hx⟩
  | cons x xs ih =>
    obtain ⟨m, hbm, hm⟩ := ih
    rcases T.total x m with hxm | hmx
    · refine ⟨m, hbm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxm
      · exact hm y hy'
    · refine ⟨x, T.trans hbm hmx, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact T.refl _
      · exact T.trans (hm y hy') hmx

theorem T19Setup.pstar_possible (S : T19Setup State Goal Index Point Event)
    (content : Goal → Normative.Claim State) (p : Goal)
    (hc : Normative.Equivalent (content p)
      (FiniteClosureContent.FullAmountReached
        (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events))
    (contentIsTarget : ∀ t, S.A.history.actual t = S.A.history.target p ↔
      content p (S.stateAt t))
    (position_actual : ∀ t, S.K.position (S.stateAt t) = t) :
    Facts.Possible S.A p := by
  obtain ⟨m, hgen, hall⟩ := exists_upper_bound S.K.timeline (S.K.generated p)
    (S.roots.map fun r => (S.K.resolved r).endpoint)
  refine ⟨m, (S.K.birth_scope p m).mpr hgen, (contentIsTarget m).mpr ((hc _).mpr ?_)⟩
  apply (FiniteClosureContent.all_achieved_iff_full_amount
    (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events S.positive
    (S.stateAt m)).1
  intro r
  apply (FiniteClosureContent.achieved_iff_endpoint_reached
    (HistoricalClosure.closureFrame S.K) (S.stateAt m) r).2
  show S.K.timeline.le (S.K.resolved r).endpoint (S.K.position (S.stateAt m))
  rw [position_actual]
  exact hall _ (List.mem_map.mpr ⟨r, S.complete r, rfl⟩)

/-- P* is a selected root of T19's own closure: root by D16(ii), held on the
horizon, possible by the common-endpoint argument. This supplies §2c's `pstar`. -/
theorem T19Setup.pstar_is_selected (S : T19Setup State Goal Index Point Event)
    (content : Goal → Normative.Claim State)
    (generate : DirectGeneration.Rule S.A content
      (T19.Derives S.A (HistoricalClosure.achievementSpan S.K) S.stateAt S.horizon) S.x)
    (t0 : Index) (inside : S.horizon t0) (hx : S.x = S.stateAt t0)
    (contentIsTarget : ∀ p t, S.A.history.actual t = S.A.history.target p ↔
      content p (S.stateAt t))
    (position_actual : ∀ t, S.K.position (S.stateAt t) = t) :
    ∃ r : HistoricalClosure.Selected S.A S.stateAt S.horizon,
      S.A.root S.x r.val ∧
      Normative.Equivalent (content r.val)
        (FiniteClosureContent.FullAmountReached
          (HistoricalClosure.closureFrame S.K) ratCarrier S.weight S.events) := by
  obtain ⟨p, hroot, hc, hsel⟩ := S.pstar_selected content generate t0 inside hx
  obtain ⟨r, hr⟩ := hsel (S.pstar_possible content p hc (contentIsTarget p) position_actual)
  subst hr
  exact ⟨r, hroot, hc⟩

/-! ## 8. The assembled chain

T19 → P* selected and possible → (SameRule) prospective quantity = expected
represented window M → D7 → the supported means maximize it. Plus, for that
same P*, T19's relevant window = past prefix + P*'s window. Only existing
theorems are called. D24 = E[M] (`pstar_d24_eq_expected_M`) is not part of
this theorem: it needs every branch to be a finite closure witness, which is
the condition for merging the D24 reading, not for the progress F3. -/

/-- How P* is generated: D16(ii) and the alignment inputs. -/
structure PStarGeneration (S : T19Setup State Goal Index Point Event) where
  content : Goal → Normative.Claim State
  generate : DirectGeneration.Rule S.A content
    (T19.Derives S.A (HistoricalClosure.achievementSpan S.K) S.stateAt S.horizon) S.x
  t0 : Index
  inside : S.horizon t0
  hx : S.x = S.stateAt t0
  contentIsTarget : ∀ p t, S.A.history.actual t = S.A.history.target p ↔
    content p (S.stateAt t)
  position_actual : ∀ t, S.K.position (S.stateAt t) = t

open Classical in
/-- For a P* root: T19's relevant window = events before P*'s generation +
P*'s window, for any enumerations of the two. -/
def PrefixDecomposition {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root)
    (w : Event → ℚ) : Prop :=
  ∀ (rel : PaperI.FiniteMeasure.Enumeration (RelevantWindow F pstar))
    (b : PaperI.FiniteMeasure.Enumeration (PStarWindowEvents F pstar)),
    PaperI.FiniteMeasure.amount ratCarrier w rel =
        ((rel.events.filter
          (fun e => !decide (PStarWindowEvents F pstar e))).map w).sum +
          PaperI.FiniteMeasure.amount ratCarrier w b ∧
      ∀ ev ∈ rel.events.filter (fun e => !decide (PStarWindowEvents F pstar e)),
        ¬ F.timeline.le (F.generated pstar) (F.eventPosition ev)

open Classical in
theorem prefixDecomposition_holds {Root : Type*}
    (F : FiniteClosureContent.Frame State Root Index Point Event) (pstar : Root)
    (w : Event → ℚ) : PrefixDecomposition F pstar w :=
  fun rel b => relevant_eq_prefix_plus_pstar F pstar w rel b

/-- The P* that D16(ii) generates, as a selected root of T19's closure. -/
noncomputable def T19Setup.pstarSel (S : T19Setup State Goal Index Point Event)
    (G : PStarGeneration S) : HistoricalClosure.Selected S.A S.stateAt S.horizon :=
  ⟨Classical.choose (S.pstar_root G.content G.generate),
    HistoricalRoots.held_later_possible_root_is_eligible S.A S.stateAt S.horizon G.t0 _
      G.inside
      (by
        rw [← G.hx]
        exact (Classical.choose_spec (S.pstar_root G.content G.generate)).1)
      (S.pstar_possible G.content _
        (Classical.choose_spec (S.pstar_root G.content G.generate)).2
        (G.contentIsTarget _) G.position_actual)⟩

/-- A content rule over a record, applied to an enumeration of that record,
gives the record's amount. -/
theorem contentRule_eq_amount {W : PaperI.History.Record Event} [DecidablePred W]
    (w : Event → ℚ) (b : PaperI.FiniteMeasure.Enumeration W) :
    FullAmountChain.contentRule W w b.events = PaperI.FiniteMeasure.amount ratCarrier w b := by
  unfold FullAmountChain.contentRule
  rw [FullAmountChain.window_amount_eq_total _ w b.events
    (fun ev hev => (b.represents ev).mp hev)]
  show _ = Magnitude.total ratCarrier w b.events
  rw [total_rat_eq_sum]

open Classical in
/-- SameRule with the FACTUAL rule: represented developments are lists of the
same events, counted by P*'s own window and T19's own weights. -/
structure FactualSameRule (S : T19Setup State Goal Index Point Event)
    (G : PStarGeneration S) (B : OutcomeModel Means) where
  rep : Means → List (ℚ × List Event)
  same : FullAmountChain.SameRule B rep
    (FullAmountChain.contentRule
      (PStarWindowEvents (HistoricalClosure.closureFrame S.K) (S.pstarSel G)) S.weight)


/-! ## 9. D24's reading, by L-NIR

By L-NIR a finite agent completes no infinite computation, so every
development it represents is a finite history; under SameRule it has the
structure of a history, whose possible roots resolve at their endpoints. So
each branch is a `FiniteClosureWitness`, χ(P*) = 1 on it by the common-endpoint
argument, and D24's E[χM] equals the progress quantity. The supported means
therefore also maximize D24's quantity. Inputs: the branches of `P.B` are
those witnesses (`hwb`, the L-NIR representation), and their M is
nonnegative (`hM`, Lemma 1.1). -/


/-! ## 10. Theorem A: the transport holds for every possible purpose

Nothing in the prospective chain needs P* except χ = 1. For any independent
possible purpose P with its own window rule `inWindow`, its weights `w` and its
estimated full amount F > 0, one number for every means compared (L-FIX): if the represented branches are valued by D10's rule
Q = χ · M_W (`SameRuleChi`), D24's prospective quantity is the expected χ · M_W,
and with D7's advancement defined as realization degree, the supported means
maximize it. P* is the case χ ≡ 1 (§6, §9). The `pstar*` helpers used here
are generic in the outcome model; only their names mention P*.

Purpose geometry: the represented branches are cognitive
representations used, in the one reality, to find the one realizing path;
they are not further realizations. Every purpose is objectively measured by
M / F; whether an agent uses M / F as its indicator depends on holding P*
(§12, §14).

Interpretation (option 1): for an ordinary purpose this is its
factual realization quantity and objective progress, not its own selection
standard. Selection is at the root: under P* ordinary purposes are
sub-purposes (T-ROOT, D17) whose authority is inherited from the root, and M
is counted jointly without double counting (T-AU). M is finite: more M in one
purpose's window can mean less in later windows, so only the joint total
decides. A single purpose's Q can grow with its window, even by delay,
without any gain in that total.
Whether a delay raises, lowers or leaves P*'s total unchanged is not settled
in advance: it is decided by the factual model through the split
EM = EL + EA (§13, §11). ATI neither forbids nor favours delay as such; it
gives one standard for judging it. So the theorem describes how much a
purpose is realized; what is to be chosen is decided at the root (F3).

Audit of what is derived. `SameRuleChi` fixes only the branch VALUES (D10's
Q on each represented development); it contains no ordering. The degree D7
compares is the expectation of the branches' factual realization degrees
Q_b / F (`degree_is_expected_branch_degree`). The ordering comes from D7 with
advancement defined as increase of that degree (`degreeDominance`) and D7's
dominance clause `hdom`. -/

/-- SameRule with D10's indicator: each branch is (probability, χ, events). -/
def SameRuleChi {Ev : Type*} (B : OutcomeModel Means)
    (rep : Means → List (ℚ × Bool × List Ev)) (inWindow : Ev → Prop)
    [DecidablePred inWindow] (w : Ev → ℚ) : Prop :=
  ∀ m, B.branches m = (rep m).map (fun b =>
    (b.1, if b.2.1 then FullAmountChain.contentRule inWindow w b.2.2 else 0))

theorem qhat_eq_expected_chiM {Ev : Type*} (V : PureQEvaluator) (B : OutcomeModel Means)
    (rep : Means → List (ℚ × Bool × List Ev)) (inWindow : Ev → Prop)
    [DecidablePred inWindow] (w : Ev → ℚ) (same : SameRuleChi B rep inWindow w)
    (m : Means) :
    qhat V B m = ((rep m).map (fun b =>
      b.1 * (if b.2.1 then FullAmountChain.contentRule inWindow w b.2.2 else 0))).sum := by
  rw [qhat_eq_conditional_expectedQ, same m, List.map_map]
  all_goals rfl

/-- Linearity: the expectation of q / F is the expectation of q, over F. -/
theorem sum_mul_div {α : Type*} (f g : α → ℚ) (F : ℚ) (l : List α) :
    (l.map (fun b => f b * (g b / F))).sum = (l.map (fun b => f b * g b)).sum / F := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- The degree D7 compares is DERIVED, not stipulated: it is the expectation
(L-MC) of each branch's factual realization degree Q_b / F at its end (§6 of
FullAmountChain, with the common F), and that equals qhat / F. -/
theorem degree_is_expected_branch_degree {Ev : Type*} (V : PureQEvaluator)
    (B : OutcomeModel Means) (rep : Means → List (ℚ × Bool × List Ev))
    (inWindow : Ev → Prop) [DecidablePred inWindow] (w : Ev → ℚ)
    (same : SameRuleChi B rep inWindow w) (F : ℚ) :
    pstarDegreeOf V B F = fun m => ((rep m).map (fun b =>
      b.1 * ((if b.2.1 then FullAmountChain.contentRule inWindow w b.2.2 else 0) / F))).sum := by
  funext m
  rw [pstarDegreeOf_eq]
  show qhat V B m / F = _
  rw [qhat_eq_expected_chiM V B rep inWindow w same m]
  exact (sum_mul_div _ _ F _).symm


/-! ## 11. Theorem B: minimal cost as a derived strategy under P*

Split P*'s window under each means into the local purpose's window (the route)
and the rest of P*'s window (what follows), by Paper I additivity (`EM = EL + EA`,
an input here, given by `sum_filter_split` per branch). Then:
* P* prefers a over b iff what a gains afterwards exceeds what it loses on the
  way (`pstar_prefers_iff`);
* minimal cost is optimal exactly when the saved time pays off later
  (`min_cost_optimal_iff`);
* with equal futures, the means with the richer process wins
  (`richer_process_wins`): minimal cost is not an unconditional principle. -/

theorem pstar_prefers_iff (EL EA EM : Means → ℚ) (hdec : ∀ m, EM m = EL m + EA m)
    (a b : Means) : EM b < EM a ↔ EL b - EL a < EA a - EA b := by
  rw [hdec a, hdec b]
  constructor <;> intro h <;> linarith

theorem min_cost_optimal_iff (EL EA EM : Means → ℚ) (hdec : ∀ m, EM m = EL m + EA m)
    (short long : Means) (_cheaper : EL short ≤ EL long) :
    EM long < EM short ↔ EL long - EL short < EA short - EA long :=
  pstar_prefers_iff EL EA EM hdec short long

theorem richer_process_wins (EL EA EM : Means → ℚ) (hdec : ∀ m, EM m = EL m + EA m)
    (a b : Means) (sameFuture : EA a = EA b) (richer : EL b < EL a) : EM b < EM a := by
  rw [hdec a, hdec b, sameFuture]
  linarith

/-! ## 12. The normative jump as a process

Stages of one agent, on one actual history:
1. before tgen: several purposes, evaluated by proxy evaluative means; M / F is
   not recognized (`before`). A choice that is top under every recognized
   means is governed, whatever M / F would say: insufficient means, not a fault;
2. at tgen: reflection derives T19, D16(ii) makes P* a root (§7), and M / F
   becomes a recognized evaluative means; a single admission keeps it
   recognized afterwards (`adopt`, Appendix B (ii));
3. after tgen: a governed choice is M / F-maximal among the represented
   feasible means, so it maximizes expected M (F's value not needed); a
   knowingly inferior choice is a failure of P*'s dominance (L-PCO (iii));
4. throughout: the facts do not change at tgen; P*'s modelled evaluation point
   only extends (`horizon`, the ratchet), while F stays the one full amount of
   the one history. The models may change over time (scores are time-indexed),
   since A updates on evidence (D25). -/

structure EvaluativeState (Means : Type*) (Ev : Type*) where
  score : Nat → Ev → Means → ℚ
  recognized : Nat → Ev → Prop

def KnowinglyInferior {Ev : Type*} (E : EvaluativeState Means Ev)
    (feasible : Means → Prop) (t : Nat) (c : Means) : Prop :=
  ∃ e, E.recognized t e ∧ ∃ m, feasible m ∧ E.score t e c < E.score t e m

theorem not_violation_of_recognized_top {Ev : Type*} (E : EvaluativeState Means Ev)
    (feasible : Means → Prop) (t : Nat) (c : Means)
    (top : ∀ e, E.recognized t e → ∀ m, feasible m → E.score t e m ≤ E.score t e c) :
    ¬ KnowinglyInferior E feasible t c := by
  rintro ⟨e, he, m, hm, hlt⟩
  exact absurd (top e he m hm) (not_le.mpr hlt)

structure AgentProcess (Means : Type*) (Ev : Type*) where
  E : EvaluativeState Means Ev
  mf : Ev
  tgen : Nat
  before : ∀ t, t < tgen → ¬ E.recognized t mf
  adopt : ∀ t, tgen ≤ t → E.recognized t mf
  feasibleAt : Nat → Means → Prop
  choice : Nat → Means
  horizon : Nat → Nat
  ratchet : ∀ s t, s ≤ t → horizon s ≤ horizon t

def AgentProcess.Governed {Ev : Type*} (P : AgentProcess Means Ev) (t : Nat) : Prop :=
  ¬ KnowinglyInferior P.E (P.feasibleAt t) t (P.choice t)

theorem AgentProcess.recognized_iff {Ev : Type*} (P : AgentProcess Means Ev) (t : Nat) :
    P.E.recognized t P.mf ↔ P.tgen ≤ t := by
  constructor
  · intro h
    by_contra hlt
    exact P.before t (not_le.mp hlt) h
  · exact P.adopt t

theorem AgentProcess.governed_before {Ev : Type*} (P : AgentProcess Means Ev) (t : Nat)
    (top : ∀ e, P.E.recognized t e → ∀ m, P.feasibleAt t m →
      P.E.score t e m ≤ P.E.score t e (P.choice t)) : P.Governed t :=
  not_violation_of_recognized_top P.E (P.feasibleAt t) t (P.choice t) top

theorem AgentProcess.governed_after_maximal {Ev : Type*} (P : AgentProcess Means Ev)
    (t : Nat) (ht : P.tgen ≤ t) (hg : P.Governed t) :
    ∀ m, P.feasibleAt t m → P.E.score t P.mf m ≤ P.E.score t P.mf (P.choice t) := by
  intro m hm
  by_contra hlt
  exact hg ⟨P.mf, P.adopt t ht, m, hm, not_le.mp hlt⟩

theorem AgentProcess.governed_after_maximizes_expected_M {Ev : Type*}
    (P : AgentProcess Means Ev) (t : Nat) (ht : P.tgen ≤ t) (hg : P.Governed t)
    (V : PureQEvaluator) (B : OutcomeModel Means) (F : ℚ) (hF : 0 < F)
    (hmf : P.E.score t P.mf = pstarDegreeOf V B F) :
    ∀ m, P.feasibleAt t m → qhat V B m ≤ qhat V B (P.choice t) := by
  intro m hm
  have h := P.governed_after_maximal t ht hg m hm
  rw [hmf, pstarDegreeOf_eq] at h
  exact (div_le_div_iff_of_pos_right hF).mp h

/-- The jump: one choice, one history; governed before tgen, a violation after. -/
theorem AgentProcess.normative_jump {Ev : Type*} (P : AgentProcess Means Ev)
    (t₁ t₂ : Nat) (h₂ : P.tgen ≤ t₂) (c m : Means)
    (top₁ : ∀ e, P.E.recognized t₁ e → ∀ m', P.feasibleAt t₁ m' →
      P.E.score t₁ e m' ≤ P.E.score t₁ e c)
    (hm : P.feasibleAt t₂ m) (lower : P.E.score t₂ P.mf c < P.E.score t₂ P.mf m) :
    ¬ KnowinglyInferior P.E (P.feasibleAt t₁) t₁ c ∧
      KnowinglyInferior P.E (P.feasibleAt t₂) t₂ c :=
  ⟨not_violation_of_recognized_top P.E (P.feasibleAt t₁) t₁ c top₁,
    ⟨P.mf, P.adopt t₂ h₂, m, hm, lower⟩⟩

theorem AgentProcess.horizon_extends {Ev : Type*} (P : AgentProcess Means Ev)
    {s t : Nat} (h : s ≤ t) : P.horizon s ≤ P.horizon t :=
  P.ratchet s t h

/-! ## 13. The split EM = EL + EA, derived

Per branch, P*'s window W splits by a local predicate L (the local purpose's
window, the route) into the local part and the rest (what follows). This is
Paper I additivity (`sum_filter_split`). Taking expectations is linear. So the
decomposition used in §11 is a theorem, not an input. -/

def localPart {Ev : Type*} (W L : Ev → Prop) [DecidablePred W] [DecidablePred L]
    (w : Ev → ℚ) (d : List Ev) : ℚ :=
  ((((d.filter (fun e => decide (W e))).filter (fun e => decide (L e)))).map w).sum

def afterPart {Ev : Type*} (W L : Ev → Prop) [DecidablePred W] [DecidablePred L]
    (w : Ev → ℚ) (d : List Ev) : ℚ :=
  ((((d.filter (fun e => decide (W e))).filter (fun e => !decide (L e)))).map w).sum

theorem contentRule_split {Ev : Type*} (W L : Ev → Prop) [DecidablePred W]
    [DecidablePred L] (w : Ev → ℚ) (d : List Ev) :
    FullAmountChain.contentRule W w d = localPart W L w d + afterPart W L w d := by
  unfold FullAmountChain.contentRule localPart afterPart
  exact sum_filter_split w L _

theorem sum_mul_add {α : Type*} (f x y : α → ℚ) (l : List α) :
    (l.map (fun b => f b * (x b + y b))).sum =
      (l.map (fun b => f b * x b)).sum + (l.map (fun b => f b * y b)).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Expected P*-window M under each means = expected route part + expected rest. -/
theorem expected_window_split {Ev : Type*} (W L : Ev → Prop) [DecidablePred W]
    [DecidablePred L] (w : Ev → ℚ) (rep : Means → List (ℚ × List Ev)) (m : Means) :
    ((rep m).map (fun b => b.1 * FullAmountChain.contentRule W w b.2)).sum =
      ((rep m).map (fun b => b.1 * localPart W L w b.2)).sum +
        ((rep m).map (fun b => b.1 * afterPart W L w b.2)).sum := by
  rw [← sum_mul_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [contentRule_split W L w b.2]

/-- §11's comparison with the split derived: P* prefers a over b iff a's gain
afterwards exceeds its loss on the route. -/
theorem pstar_prefers_iff_from_branches {Ev : Type*} (W L : Ev → Prop)
    [DecidablePred W] [DecidablePred L] (w : Ev → ℚ)
    (rep : Means → List (ℚ × List Ev)) (a b : Means) :
    ((rep b).map (fun x => x.1 * FullAmountChain.contentRule W w x.2)).sum <
        ((rep a).map (fun x => x.1 * FullAmountChain.contentRule W w x.2)).sum ↔
      ((rep b).map (fun x => x.1 * localPart W L w x.2)).sum -
          ((rep a).map (fun x => x.1 * localPart W L w x.2)).sum <
        ((rep a).map (fun x => x.1 * afterPart W L w x.2)).sum -
          ((rep b).map (fun x => x.1 * afterPart W L w x.2)).sum :=
  pstar_prefers_iff
    (fun m => ((rep m).map (fun x => x.1 * localPart W L w x.2)).sum)
    (fun m => ((rep m).map (fun x => x.1 * afterPart W L w x.2)).sum)
    (fun m => ((rep m).map (fun x => x.1 * FullAmountChain.contentRule W w x.2)).sum)
    (expected_window_split W L w rep) a b

/-! ## 14. Agents without the reflective evaluative means

An unreflected agent is one that can derive P* but has not yet done so: an
SE-open agent holding any purpose (the station purpose suffices) has a purpose
representation, from which T19 is derivable. Like P*, it evaluates by
achievement; what it lacks is the indicator M / F, so it measures progress by
proxy indicators carried by its purpose representations (time, distance,
effort), and ties between self-consistent options are broken by factors such
as neural noise. Before P* is held, M / F is not an available indicator. An SE-closed agent (no generation capacity O2) and an SE-open
agent that has not reflected may both lack it; reflection is not required.
What is shown is the relation between this cognitive insufficiency and choice
deviation, not that every agent without P* acts rationally:
* whenever its choice is top under the evaluative means it recognizes, it
  commits no knowing-inferiority violation (`governed_although_mf_lower`);
* its choice can still differ from what P* would pick
  (`cognitive_insufficiency_example`: equal futures, a time-proxy prefers the
  shorter route, P*'s total prefers the richer one);
* if the proxy ranks as P*'s total does, there is no gap (`no_gap_if_aligned`). -/

structure UnreflectedAgent (Means : Type*) (Ev : Type*) where
  E : EvaluativeState Means Ev
  mf : Ev
  never : ∀ t, ¬ E.recognized t mf
  feasibleAt : Nat → Means → Prop
  choice : Nat → Means

def UnreflectedAgent.Governed {Ev : Type*} (A : UnreflectedAgent Means Ev) (t : Nat) : Prop :=
  ¬ KnowinglyInferior A.E (A.feasibleAt t) t (A.choice t)

/-- Governed whenever proxy-top, even if M / F would rank the choice lower. -/
theorem UnreflectedAgent.governed_although_mf_lower {Ev : Type*} (A : UnreflectedAgent Means Ev)
    (t : Nat)
    (top : ∀ e, A.E.recognized t e → ∀ m, A.feasibleAt t m →
      A.E.score t e m ≤ A.E.score t e (A.choice t))
    (m : Means) (lower : A.E.score t A.mf (A.choice t) < A.E.score t A.mf m) :
    A.Governed t ∧ A.E.score t A.mf (A.choice t) < A.E.score t A.mf m :=
  ⟨not_violation_of_recognized_top A.E (A.feasibleAt t) t (A.choice t) top, lower⟩

/-- Two routes (false = short, true = rich), equal futures. -/
def proxyShort : Bool → ℚ := fun b => if b then 0 else 1
def routeEL : Bool → ℚ := fun b => if b then 5 else 2
def routeEA : Bool → ℚ := fun _ => 7

theorem cognitive_insufficiency_example :
    (∀ m, proxyShort m ≤ proxyShort false) ∧
      (fun b => routeEL b + routeEA b) false < (fun b => routeEL b + routeEA b) true := by
  refine ⟨fun m => ?_, ?_⟩
  · cases m <;> norm_num [proxyShort]
  · exact richer_process_wins routeEL routeEA (fun b => routeEL b + routeEA b)
      (fun _ => rfl) true false rfl (by norm_num [routeEL])

theorem no_gap_if_aligned (proxy EM : Means → ℚ)
    (aligned : ∀ a b, proxy a ≤ proxy b ↔ EM a ≤ EM b)
    (feasible : Means → Prop) (c : Means)
    (top : ∀ m, feasible m → proxy m ≤ proxy c) :
    ∀ m, feasible m → EM m ≤ EM c :=
  fun m hm => (aligned m c).mp (top m hm)

/-! ## 15. SE-closed: several purposes, no common standard

D19: an SE-closed agent's purpose set does not expand over its whole history;
it lacks O2 and can only select among existing purposes by O1. So it never
acquires P* (`closed_never_acquires`), and T19 holds for it only as an
external theorem (scope of L-SIP).

Without a common standard, joint D7 dominance can be unsatisfiable: two held
purposes that rank two means in opposite ways make EVERY choice knowingly
inferior under one of them (`opposed_purposes_every_choice_inferior`). That is
the normative contradiction O1 responds to by abandoning one purpose. Under a
single root evaluation (P*'s degree) a choice at its top is never knowingly
inferior (`not_violation_of_recognized_top`), so the same conflict is settled
by comparison, not by abandonment. -/

structure ClosedAgent (Goal : Type*) where
  purposes : Nat → Goal → Prop
  no_expansion : ∀ t g, purposes t g → purposes 0 g

theorem ClosedAgent.closed_never_acquires {Goal : Type*} (A : ClosedAgent Goal)
    (g : Goal) (absent : ¬ A.purposes 0 g) : ∀ t, ¬ A.purposes t g :=
  fun t h => absent (A.no_expansion t g h)

/-- Two held purposes and two means, both indexed by `Bool`: purpose e scores
the means equal to e at 1 and the other at 0, so the two purposes rank the
two means in opposite ways. -/
def opposedState : EvaluativeState Bool Bool where
  score := fun _ e m => if e = m then 1 else 0
  recognized := fun _ _ => True

theorem opposed_purposes_every_choice_inferior (t : Nat) (c : Bool) :
    KnowinglyInferior opposedState (fun _ => True) t c := by
  cases c
  · exact ⟨true, trivial, true, trivial, by norm_num [opposedState]⟩
  · exact ⟨false, trivial, false, trivial, by norm_num [opposedState]⟩

/-! ## 16. Unabandonable purposes: capacity, not declaration

A purpose the agent cannot abandon is a constraint only if "cannot" is a
matter of CAPACITY (its structure, body or circumstances), fixed before the
choice (L-OPT: the chosen act does not define the constraint set). If the agent
could declare purposes unabandonable, it could shrink the admissible set to the
one means it wants, and every choice would pass
(`declared_constraints_make_any_choice_governed`): dominance would be vacuous,
as with the weak reading (D7-NV). A purpose the agent CAN abandon is not a
constraint: abandoning it is a represented feasible means, compared under P*;
kept if compatible, and refusing to drop an incompatible one is a failure of
P*'s dominance (L-PCO (iii)).

Class SE-bound (`CapacityAgent`): SE with O2, but some purposes
cannot be abandoned by capacity. They act as prerequisites: they fix the
admissible means before the choice, and P* optimizes within them
(`CapacityAgent.root_top_governed`). The attainable value is at most the
unconstrained one (`constrained_value_le`): such an agent's P* reaches less.
If a fixed purpose also ranks the remaining means against P*, the conflict
among those means persists (§15, `opposed_purposes_every_choice_inferior`). -/

theorem declared_constraints_make_any_choice_governed {Ev : Type*}
    (E : EvaluativeState Means Ev) (t : Nat) (c : Means) :
    ¬ KnowinglyInferior E (fun m => m = c) t c := by
  rintro ⟨e, _, m, hm, hlt⟩
  subst hm
  exact lt_irrefl _ hlt

structure CapacityAgent (Means : Type*) (Ev : Type*) (Goal : Type*) where
  E : EvaluativeState Means Ev
  root : Ev
  fixedGoals : Goal → Prop
  /-- Means compatible with the purposes the agent cannot abandon: a fact
  given before the choice, not a function of it. -/
  admissible : Nat → Means → Prop
  choice : Nat → Means

theorem CapacityAgent.root_top_governed {Ev Goal : Type*}
    (A : CapacityAgent Means Ev Goal) (t : Nat)
    (onlyRoot : ∀ e, A.E.recognized t e → e = A.root)
    (top : ∀ m, A.admissible t m →
      A.E.score t A.root m ≤ A.E.score t A.root (A.choice t)) :
    ¬ KnowinglyInferior A.E (A.admissible t) t (A.choice t) := by
  apply not_violation_of_recognized_top
  intro e he m hm
  rw [onlyRoot e he]
  exact top m hm

theorem constrained_value_le (score : Means → ℚ) (admissible feasible : Means → Prop)
    (sub : ∀ m, admissible m → feasible m) (best : Means)
    (bestMax : ∀ m, feasible m → score m ≤ score best) (c : Means) (hc : admissible c) :
    score c ≤ score best :=
  bestMax c (sub c hc)

/-! ## 17. Leaving SE-bound: self-improvement removes capacity limits

An SE-bound agent's capacity limits (SE-bound ⊆ SE-open, D20a) (purposes it cannot abandon) are counted by
`fixedCount`. Limits never grow by themselves (`no_new_limits`). A
self-improving means `improve t` changes the agent's capacity: if chosen
while limits remain, it removes at least one (`improvement_removes`). This
is a change of capacity, not a declaration (§16). When no limits remain, the
admissible means are all the feasible ones: the agent is SE-open and no
longer SE-bound (`free`).

If, whenever limits remain, the improvement is admissible and strictly best
for P* (necessary and optimal for P*), then a P*-governed agent chooses it
(`chooses_improvement`), and within `fixedCount 0` steps all limits are gone
(`becomes_open`): the agent leaves SE-bound over time. -/

structure EvolvingAgent (Means : Type*) (Ev : Type*) where
  E : EvaluativeState Means Ev
  root : Ev
  feasible : Nat → Means → Prop
  admissible : Nat → Means → Prop
  fixedCount : Nat → Nat
  free : ∀ t, fixedCount t = 0 → ∀ m, admissible t m ↔ feasible t m
  choice : Nat → Means
  choice_admissible : ∀ t, admissible t (choice t)
  improve : Nat → Means
  no_new_limits : ∀ t, fixedCount (t + 1) ≤ fixedCount t
  improvement_removes : ∀ t, 0 < fixedCount t → choice t = improve t →
    fixedCount (t + 1) < fixedCount t

def EvolvingAgent.Governed {Ev : Type*} (A : EvolvingAgent Means Ev) (t : Nat) : Prop :=
  ¬ KnowinglyInferior A.E (A.admissible t) t (A.choice t)

/-- A strictly P*-best admissible improvement is what a governed agent chooses. -/
theorem EvolvingAgent.chooses_improvement {Ev : Type*} (A : EvolvingAgent Means Ev)
    (t : Nat) (hroot : A.E.recognized t A.root) (hg : A.Governed t)
    (hadm : A.admissible t (A.improve t))
    (strict : ∀ m, A.admissible t m → m ≠ A.improve t →
      A.E.score t A.root m < A.E.score t A.root (A.improve t)) :
    A.choice t = A.improve t := by
  by_contra hne
  exact hg ⟨A.root, hroot, A.improve t, hadm,
    strict (A.choice t) (A.choice_admissible t) hne⟩

/-- An SE-bound agent loses all capacity limits within `fixedCount 0` steps. -/
theorem EvolvingAgent.becomes_open {Ev : Type*} (A : EvolvingAgent Means Ev)
    (hroot : ∀ t, A.E.recognized t A.root) (hg : ∀ t, A.Governed t)
    (avail : ∀ t, 0 < A.fixedCount t →
      A.admissible t (A.improve t) ∧
      ∀ m, A.admissible t m → m ≠ A.improve t →
        A.E.score t A.root m < A.E.score t A.root (A.improve t)) :
    A.fixedCount (A.fixedCount 0) = 0 ∧
      ∀ m, A.admissible (A.fixedCount 0) m ↔ A.feasible (A.fixedCount 0) m := by
  have key : ∀ t, A.fixedCount t = 0 ∨ A.fixedCount t + t ≤ A.fixedCount 0 := by
    intro t
    induction t with
    | zero => exact Or.inr (by simp)
    | succ t ih =>
      rcases ih with h0 | hle
      · left
        have := A.no_new_limits t
        omega
      · by_cases hpos : 0 < A.fixedCount t
        · right
          obtain ⟨hadm, strict⟩ := avail t hpos
          have hc := A.chooses_improvement t (hroot t) (hg t) hadm strict
          have := A.improvement_removes t hpos hc
          omega
        · left
          have := A.no_new_limits t
          omega
  have hz : A.fixedCount (A.fixedCount 0) = 0 := by
    rcases key (A.fixedCount 0) with h | h
    · exact h
    · omega
  exact ⟨hz, A.free _ hz⟩

/-! ## 18. SE-closed never acquires P*

D19 fixes the purpose set over the agent's ENTIRE history, so no
self-improvement can add P*: unlike SE-bound's capacity limits (§17), SE-closed's
closure is part of what it is, not a state it can leave. An agent that later
gains O2 was not SE-closed to begin with. -/

theorem ClosedAgent.never_reaches {Goal : Type*} (A : ClosedAgent Goal) (g : Goal)
    (absent : ¬ A.purposes 0 g) : ¬ ∃ t, A.purposes t g :=
  fun ⟨t, h⟩ => A.closed_never_acquires g absent t h

/-! ## 19. Closed stages can end: by achieving an existing purpose

D19's SE-closed is a whole-history class (§18). A closed STAGE is a stretch
of time without O2, during which the purpose set does not expand
(`closed_step`). It can end without generating anything: if the agent already
holds a purpose of improving its own capacity and achieves it, it gains O2
(`gains_O2`, a change of capacity); O2 is then kept (`persists`); and once it
reflects with O2, P* enters (`enters`, Cor 19.4 via D16(ii)).
* possibility: held self-improvement purpose, achieved at t, reflection at
  some s > t ⇒ P* is held at s + 1 (`pstar_after_improvement`);
* necessity: never O2 ⇒ P* never enters (`never_without_O2`), the staged
  version of §18. -/

namespace HeldImprovement

structure StagedAgent (Goal : Type*) where
  purposes : Nat → Goal → Prop
  generates : Nat → Prop
  closed_step : ∀ t g, ¬ generates t → purposes (t + 1) g → purposes t g
  improveGoal : Goal
  improveAchieved : Nat → Prop
  gains_O2 : ∀ t, purposes t improveGoal → improveAchieved t → generates (t + 1)
  persists : ∀ t, generates t → generates (t + 1)
  pstar : Goal
  reflects : Nat → Prop
  enters : ∀ t, generates t → reflects t → purposes (t + 1) pstar

theorem StagedAgent.generates_mono {Goal : Type*} (A : StagedAgent Goal) {a b : Nat}
    (h : a ≤ b) (ha : A.generates a) : A.generates b := by
  induction h with
  | refl => exact ha
  | step _ ih => exact A.persists _ ih

theorem StagedAgent.pstar_after_improvement {Goal : Type*} (A : StagedAgent Goal)
    (t s : Nat) (hheld : A.purposes t A.improveGoal) (hach : A.improveAchieved t)
    (hts : t < s) (hrefl : A.reflects s) : A.purposes (s + 1) A.pstar :=
  A.enters s (A.generates_mono (by omega : t + 1 ≤ s) (A.gains_O2 t hheld hach)) hrefl

theorem StagedAgent.never_without_O2 {Goal : Type*} (A : StagedAgent Goal)
    (absent : ¬ A.purposes 0 A.pstar) (never : ∀ t, ¬ A.generates t) :
    ∀ t, ¬ A.purposes t A.pstar := by
  intro t
  induction t with
  | zero => exact absent
  | succ t ih => exact fun h => ih (A.closed_step t A.pstar (never t) h)

end HeldImprovement

/-! ## 19. Closed stages

D19's SE-closed is a whole-history class (§18). A closed STAGE is a stretch of
time without O2, during which the purpose set does not expand. It can end
without generating anything: if one of the purposes the agent already holds is
to improve its own capacity, achieving it gives O2 (a change of capacity), and
once O2 is there, reflection lets T19's conclusion enter as P*
(`pstar_enters`). Without ever having O2, P* never enters
(`never_without_generation`, the staged form of §18).

An SE-closed agent may also hold ONLY P* from the start: D19 fixes the purpose
set, not its content. Then P* governs every choice directly by M / F, with no
sub-purposes (it cannot generate them) and no conflicts. This reconciles the
paper's remark that for SE-closed "T19 holds and P* ∈ P(A)": it is the case
where P* is initial. §15 and §18 assume P* absent at the start. Such an agent
needs no separate self-improvement purpose to end a closed stage: P* itself
selects capacity-improving means when they are P*-optimal
(`PStarOnlyStage.gains_generation`), the same mechanism as §17 with "cannot
generate" in place of "cannot abandon". -/

structure StagedAgent (Goal : Type*) where
  purposes : Nat → Goal → Prop
  generates : Nat → Prop
  closed_stage : ∀ t g, ¬ generates t → purposes (t + 1) g → purposes t g
  improveGoal : Goal
  achieved : Nat → Goal → Prop
  gains : ∀ t, achieved t improveGoal → generates (t + 1)
  keeps : ∀ t, generates t → generates (t + 1)
  pstar : Goal
  reflects : Nat → Prop
  enters : ∀ t, generates t → reflects t → purposes (t + 1) pstar

theorem StagedAgent.generates_mono {Goal : Type*} (A : StagedAgent Goal) {a b : Nat}
    (ha : A.generates a) (hab : a ≤ b) : A.generates b := by
  induction hab with
  | refl => exact ha
  | step _ ih => exact A.keeps _ ih

/-- A closed stage ends by achieving an existing self-improvement purpose;
after a later reflection P* is held. -/
theorem StagedAgent.pstar_enters {Goal : Type*} (A : StagedAgent Goal) (t s : Nat)
    (h : A.achieved t A.improveGoal) (hts : t < s) (hr : A.reflects s) :
    A.purposes (s + 1) A.pstar :=
  A.enters s (A.generates_mono (A.gains t h) hts) hr

/-- Never having O2, the agent never acquires a purpose it did not start with. -/
theorem StagedAgent.never_without_generation {Goal : Type*} (A : StagedAgent Goal)
    (never : ∀ t, ¬ A.generates t) (g : Goal) (absent : ¬ A.purposes 0 g) :
    ∀ t, ¬ A.purposes t g := by
  intro t
  induction t with
  | zero => exact absent
  | succ t ih => exact fun h => ih (A.closed_stage t g (never t) h)

/-- A closed stage whose only purpose is P*. -/
structure PStarOnlyStage (Means : Type*) (Ev : Type*) (Goal : Type*) where
  E : EvaluativeState Means Ev
  root : Ev
  admissible : Nat → Means → Prop
  choice : Nat → Means
  choice_admissible : ∀ t, admissible t (choice t)
  pstar : Goal
  purposes : Nat → Goal → Prop
  only_pstar : ∀ t g, purposes t g → g = pstar
  generates : Nat → Prop
  improve : Nat → Means
  gains : ∀ t, choice t = improve t → generates (t + 1)

/-- P* alone ends the closed stage: when a capacity-improving means is
admissible and strictly P*-best, a governed agent chooses it and gains O2. -/
theorem PStarOnlyStage.gains_generation {Ev Goal : Type*}
    (A : PStarOnlyStage Means Ev Goal) (t : Nat) (hroot : A.E.recognized t A.root)
    (hg : ¬ KnowinglyInferior A.E (A.admissible t) t (A.choice t))
    (hadm : A.admissible t (A.improve t))
    (strict : ∀ m, A.admissible t m → m ≠ A.improve t →
      A.E.score t A.root m < A.E.score t A.root (A.improve t)) :
    A.generates (t + 1) := by
  apply A.gains t
  by_contra hne
  exact hg ⟨A.root, hroot, A.improve t, hadm,
    strict (A.choice t) (A.choice_admissible t) hne⟩

/-! ## 20. An SE-closed agent without P* can deviate from P* and pass

M / F can be a representable score while not being a recognized evaluative
means: it is recognized only together with holding P* (`mf_needs_pstar`). An
SE-closed agent that did not start with P* never holds it (§18), so it never
recognizes M / F (`mf_never_recognized`). A choice that is top under its held
purposes' evaluative means then commits no knowing-inferiority violation,
even though M / F ranks it strictly lower (`deviation_passes`). The example
(`closed_deviation_example`) shows the configuration is not empty: the
deviation occurs and passes at every time. -/

structure ClosedChooser (Means : Type*) (Ev : Type*) (Goal : Type*) where
  A : ClosedAgent Goal
  E : EvaluativeState Means Ev
  pstar : Goal
  mf : Ev
  mf_needs_pstar : ∀ t, E.recognized t mf → A.purposes t pstar
  feasibleAt : Nat → Means → Prop
  choice : Nat → Means

theorem ClosedChooser.mf_never_recognized {Ev Goal : Type*}
    (C : ClosedChooser Means Ev Goal) (absent : ¬ C.A.purposes 0 C.pstar) :
    ∀ t, ¬ C.E.recognized t C.mf :=
  fun t h => C.A.closed_never_acquires C.pstar absent t (C.mf_needs_pstar t h)

theorem ClosedChooser.deviation_passes {Ev Goal : Type*}
    (C : ClosedChooser Means Ev Goal) (t : Nat)
    (top : ∀ e, C.E.recognized t e → ∀ m, C.feasibleAt t m →
      C.E.score t e m ≤ C.E.score t e (C.choice t))
    (m : Means) (lower : C.E.score t C.mf (C.choice t) < C.E.score t C.mf m) :
    ¬ KnowinglyInferior C.E (C.feasibleAt t) t (C.choice t) ∧
      C.E.score t C.mf (C.choice t) < C.E.score t C.mf m :=
  ⟨not_violation_of_recognized_top C.E (C.feasibleAt t) t (C.choice t) top, lower⟩

/-- Goals and evaluators indexed by `Bool`: goal / evaluator `false` is an
ordinary purpose preferring means `false`; `true` is P* / M / F, preferring
means `true`. The agent holds only `false`. -/
def exClosed : ClosedAgent Bool := ⟨fun _ g => g = false, fun _ _ h => h⟩

def exState : EvaluativeState Bool Bool where
  score := fun _ e m => if e = m then 1 else 0
  recognized := fun _ e => e = false

def exChooser : ClosedChooser Bool Bool Bool where
  A := exClosed
  E := exState
  pstar := true
  mf := true
  mf_needs_pstar := fun _ h => False.elim (by simpa [exState] using h)
  feasibleAt := fun _ _ => True
  choice := fun _ => false

theorem closed_deviation_example (t : Nat) :
    ¬ KnowinglyInferior exChooser.E (exChooser.feasibleAt t) t (exChooser.choice t) ∧
      exChooser.E.score t exChooser.mf (exChooser.choice t) <
        exChooser.E.score t exChooser.mf true := by
  refine ⟨?_, by norm_num [exChooser, exState]⟩
  rintro ⟨e, he, m, _, hlt⟩
  have he' : e = false := he
  subst he'
  cases m <;> norm_num [exChooser, exState] at hlt

/-! ## 21. T-CAP: unabandonability by capacity, not declaration (Paper II)

The paper's T-CAP in three parts.
(i) Declared reading: if the admissible set may be chosen together with the
choice, every choice passes (`tcap_declared_vacuous`).
(ii) Capacity reading: with the admissible set fixed before the choice, a
choice ranked below an admissible means under a recognized standard is
excluded (`tcap_capacity_excludes`). So only the fixed reading leaves
dominance able to exclude anything (`tcap_contrast`).
(iii) Within a capacity restriction, a P*-top admissible choice is governed,
and its value is at most the unrestricted maximum (`CapacityAgent.root_top_governed`,
`constrained_value_le`). `tcap` bundles the three. -/

/-- Declared reading: some admissible set containing `c`, chosen with `c`,
under which `c` is not knowingly inferior. -/
def DeclaredGoverned {Ev : Type*} (E : EvaluativeState Means Ev) (t : Nat) (c : Means) : Prop :=
  ∃ adm : Means → Prop, adm c ∧ ¬ KnowinglyInferior E adm t c

theorem tcap_declared_vacuous {Ev : Type*} (E : EvaluativeState Means Ev) (t : Nat)
    (c : Means) : DeclaredGoverned E t c :=
  ⟨fun m => m = c, rfl, declared_constraints_make_any_choice_governed E t c⟩

theorem tcap_capacity_excludes {Ev : Type*} (E : EvaluativeState Means Ev)
    (adm : Means → Prop) (t : Nat) {e : Ev} (he : E.recognized t e) {c m : Means}
    (hm : adm m) (hlt : E.score t e c < E.score t e m) :
    KnowinglyInferior E adm t c :=
  ⟨e, he, m, hm, hlt⟩

/-- The same choice `c` passes under the declared reading and is excluded under
the fixed one. -/
theorem tcap_contrast {Ev : Type*} (E : EvaluativeState Means Ev)
    (adm : Means → Prop) (t : Nat) {e : Ev} (he : E.recognized t e) {c m : Means}
    (hm : adm m) (hlt : E.score t e c < E.score t e m) :
    DeclaredGoverned E t c ∧ KnowinglyInferior E adm t c :=
  ⟨tcap_declared_vacuous E t c, tcap_capacity_excludes E adm t he hm hlt⟩

theorem tcap {Ev Goal : Type*} (A : CapacityAgent Means Ev Goal) (t : Nat)
    (onlyRoot : ∀ e, A.E.recognized t e → e = A.root)
    (top : ∀ m, A.admissible t m →
      A.E.score t A.root m ≤ A.E.score t A.root (A.choice t))
    (feasible : Means → Prop) (sub : ∀ m, A.admissible t m → feasible m)
    (best : Means)
    (bestMax : ∀ m, feasible m → A.E.score t A.root m ≤ A.E.score t A.root best)
    (hc : A.admissible t (A.choice t)) :
    (∀ c, DeclaredGoverned A.E t c) ∧
      ¬ KnowinglyInferior A.E (A.admissible t) t (A.choice t) ∧
      A.E.score t A.root (A.choice t) ≤ A.E.score t A.root best :=
  ⟨fun c => tcap_declared_vacuous A.E t c,
   A.root_top_governed t onlyRoot top,
   constrained_value_le (A.E.score t A.root) (A.admissible t) feasible sub best bestMax
     (A.choice t) hc⟩

/-! ## 22. Dominance is choosing a representable optimum

Purpose, means, representation, evaluation function and optimal choice:
the represented feasible means `rep` (representation) are ranked by each
recognized standard's `score` (evaluation function). A single choice is not
knowingly inferior iff it is at the top of `rep` under every recognized
standard (`governed_iff_top`). This is a property of one choice; dominance
(D7) is the property of the choosing rule in every situation (§23, T-DOM). Under a single root standard this is: choose an
optimum of the root's evaluation among the represented means
(`governed_iff_root_optimal`). With finitely many means such an optimum exists
whenever some means is represented (`rep_optimal_exists`), so under the root
the requirement can always be met. With two opposed standards and no root, no
choice meets it (`opposed_purposes_every_choice_inferior`, §15). -/

theorem governed_iff_top {Ev : Type*} (E : EvaluativeState Means Ev)
    (rep : Means → Prop) (t : Nat) (c : Means) :
    ¬ KnowinglyInferior E rep t c ↔
      ∀ e, E.recognized t e → ∀ m, rep m → E.score t e m ≤ E.score t e c := by
  constructor
  · intro h e he m hm
    by_contra hle
    exact h ⟨e, he, m, hm, not_le.mp hle⟩
  · exact not_violation_of_recognized_top E rep t c

theorem governed_iff_root_optimal {Ev : Type*} (E : EvaluativeState Means Ev)
    (rep : Means → Prop) (t : Nat) (root : Ev) (hroot : E.recognized t root)
    (onlyRoot : ∀ e, E.recognized t e → e = root) (c : Means) :
    ¬ KnowinglyInferior E rep t c ↔
      ∀ m, rep m → E.score t root m ≤ E.score t root c := by
  rw [governed_iff_top]
  constructor
  · intro h
    exact h root hroot
  · intro h e he
    rw [onlyRoot e he]
    exact h

theorem rep_optimal_exists {Ev : Type*} (E : EvaluativeState Means Ev)
    (rep : Means → Prop) (t : Nat) (e : Ev) (hne : ∃ m, rep m) :
    ∃ c, rep c ∧ ∀ m, rep m → E.score t e m ≤ E.score t e c := by
  classical
  obtain ⟨m0, hm0⟩ := hne
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.univ.filter rep)
    (fun m => E.score t e m) ⟨m0, by simp [hm0]⟩
  exact ⟨c, (Finset.mem_filter.mp hc).2, fun m hm => hmax m (by simp [hm])⟩

/-- Under a single root standard, a governed choice exists among the
represented means. -/
theorem root_governed_choice_exists {Ev : Type*} (E : EvaluativeState Means Ev)
    (rep : Means → Prop) (t : Nat) (root : Ev) (hroot : E.recognized t root)
    (onlyRoot : ∀ e, E.recognized t e → e = root) (hne : ∃ m, rep m) :
    ∃ c, rep c ∧ ¬ KnowinglyInferior E rep t c := by
  obtain ⟨c, hc, hmax⟩ := rep_optimal_exists E rep t root hne
  exact ⟨c, hc, (governed_iff_root_optimal E rep t root hroot onlyRoot c).mpr hmax⟩

/-! ## 23. Dominance as a property of the choosing rule (T-DOM)

Second reading of D7: dominance belongs to A's way of
choosing, not to one choice. A choosing rule `π` gives the selected means in
each decision situation; `Sit` ranges over the situations A actually meets
while holding the purpose. A difference between rules that no such situation
reveals has no physical consequence (RP). The purpose dominates iff, in every situation, the
rule's choice is not knowingly inferior (`Dominates`), iff in every situation
it is an optimum of the root's evaluation among the represented means
(`dominates_iff`). Such a rule exists whenever every situation has a
represented means (`dominating_rule_exists`).

A single choice that is the top does not show dominance: when A meets both
situations, a habit rule (always the left road) is at the top in the one where
the left road is best (`habit_lucky_today`) but does not dominate
(`habit_not_dominating`); the rule that follows the evaluation does
(`evaluation_rule_dominates`). -/

/-- Decision situations under one root standard: in situation `s`, `rep s`
are the represented feasible means and `score s` the root's evaluation. -/
structure RootProblem (Sit : Type*) (Means : Type*) where
  rep : Sit → Means → Prop
  score : Sit → Means → ℚ

/-- In situation `s`, the rule's choice is represented and not knowingly inferior. -/
def RootProblem.GovernedAt {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) (s : Sit) : Prop :=
  P.rep s (π s) ∧ ¬ ∃ m, P.rep s m ∧ P.score s (π s) < P.score s m

/-- Dominance (second reading): governed in every situation. -/
def RootProblem.Dominates {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) : Prop :=
  ∀ s, P.GovernedAt π s

/-- In situation `s`, the rule's choice is an optimum among the represented means. -/
def RootProblem.OptimalAt {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) (s : Sit) : Prop :=
  P.rep s (π s) ∧ ∀ m, P.rep s m → P.score s m ≤ P.score s (π s)

theorem RootProblem.governedAt_iff_optimalAt {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) (s : Sit) : P.GovernedAt π s ↔ P.OptimalAt π s := by
  unfold RootProblem.GovernedAt RootProblem.OptimalAt
  constructor
  · rintro ⟨hr, hn⟩
    refine ⟨hr, fun m hm => ?_⟩
    by_contra hle
    exact hn ⟨m, hm, not_le.mp hle⟩
  · rintro ⟨hr, hmax⟩
    refine ⟨hr, ?_⟩
    rintro ⟨m, hm, hlt⟩
    exact absurd (hmax m hm) (not_le.mpr hlt)

/-- T-DOM: the purpose dominates iff the rule chooses a representable optimum
in every situation. -/
theorem RootProblem.dominates_iff {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) : P.Dominates π ↔ ∀ s, P.OptimalAt π s := by
  unfold RootProblem.Dominates
  exact forall_congr' fun s => P.governedAt_iff_optimalAt π s

theorem RootProblem.dominating_rule_exists {Sit : Type*} (P : RootProblem Sit Means)
    (hne : ∀ s, ∃ m, P.rep s m) : ∃ π, P.Dominates π := by
  classical
  have h : ∀ s, ∃ c, P.rep s c ∧ ∀ m, P.rep s m → P.score s m ≤ P.score s c := by
    intro s
    obtain ⟨m0, hm0⟩ := hne s
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (P.rep s))
      (fun m => P.score s m) ⟨m0, by simp [hm0]⟩
    exact ⟨c, (Finset.mem_filter.mp hc).2, fun m hm => hmax m (by simp [hm])⟩
  choose π hπ using h
  refine ⟨π, (P.dominates_iff π).mpr ?_⟩
  intro s
  unfold RootProblem.OptimalAt
  exact hπ s

/-- The road example: situations and means are `Bool` (`false` = left road);
in situation `s` the best road is `s`. -/
def roadProblem : RootProblem Bool Bool where
  rep := fun _ _ => True
  score := fun s m => if m = s then 1 else 0

/-- The habit: always the left road. -/
def habitRule : Bool → Bool := fun _ => false

theorem habit_lucky_today : roadProblem.GovernedAt habitRule false := by
  unfold RootProblem.GovernedAt
  refine ⟨trivial, ?_⟩
  rintro ⟨m, _, hlt⟩
  cases m <;> norm_num [roadProblem, habitRule] at hlt

theorem habit_not_dominating : ¬ roadProblem.Dominates habitRule := by
  intro h
  have h1 := h true
  unfold RootProblem.GovernedAt at h1
  exact h1.2 ⟨true, trivial, by norm_num [roadProblem, habitRule]⟩

theorem evaluation_rule_dominates : roadProblem.Dominates (fun s => s) := by
  intro s
  unfold RootProblem.GovernedAt
  refine ⟨trivial, ?_⟩
  rintro ⟨m, _, hlt⟩
  cases s <;> cases m <;> norm_num [roadProblem] at hlt

/-! ## 24. Equivalence of contents by function

By D7 a purpose is constituted by its dominance, so its function lies solely
in governing choices. Two evaluations are then equivalent as purposes when
they make the same strict comparisons between all prospects, over every
outcome space (`ChoiceEquiv` for each `Ω`); by T-DOM they then
have the same optimal means in every situation (`ChoiceEquiv.same_optimal`).

Under uncertainty a prospect is a finite weighted family of outcomes, ranked by
expectation. A positive affine change of the evaluation preserves the
equivalence (`affine_choiceEquiv`); in particular dividing by a positive
number does (`ratio_choiceEquiv`): with F read as the estimate E(F), ranking by
E(M | m)/E(F) and ranking by E(M | m) are the same evaluation by function. (P*'s content is realization, M/F = 1; "maximize M"
names the ranking, not a target state.) This rests on E(F) being one number for every means
compared within a decision, because the joint system fixes it (L-FIX; module
ATIEvalFixedPoint, `EF_not_vary`). An order-preserving change that is not affine need not
preserve it: x ↦ x² reverses "10 or 0 at even odds" against "6 for sure"
(`square_not_choiceEquiv`). -/

/-- A prospect: finitely many outcomes, with weights and meaning quantities. -/
structure Prospect (Ω : Type*) where
  w : Ω → ℚ
  M : Ω → ℚ

/-- Expected evaluation of a prospect under `f`. -/
def Prospect.expect {Ω : Type*} [Fintype Ω] (f : ℚ → ℚ) (p : Prospect Ω) : ℚ :=
  ∑ ω, p.w ω * f (p.M ω)

/-- Weights are probabilities: nonnegative, summing to one. -/
def Prospect.Normalized {Ω : Type*} [Fintype Ω] (p : Prospect Ω) : Prop :=
  (∀ ω, 0 ≤ p.w ω) ∧ (∑ ω, p.w ω) = 1

/-- Two evaluations make the same strict comparisons between prospects. -/
def ChoiceEquiv (Ω : Type*) [Fintype Ω] (f g : ℚ → ℚ) : Prop :=
  ∀ p q : Prospect Ω, p.Normalized → q.Normalized →
    (p.expect f < q.expect f ↔ p.expect g < q.expect g)

/-- Equivalent evaluations have the same optimal means in every situation. -/
theorem ChoiceEquiv.same_optimal {Ω : Type*} [Fintype Ω] {f g : ℚ → ℚ}
    (h : ChoiceEquiv Ω f g) (pr : Means → Prospect Ω)
    (hn : ∀ m, (pr m).Normalized) (c : Means) :
    (∀ m, (pr m).expect f ≤ (pr c).expect f) ↔
      (∀ m, (pr m).expect g ≤ (pr c).expect g) := by
  constructor
  · intro hf m
    have hm := hf m
    rw [← not_lt] at hm ⊢
    rwa [← h (pr c) (pr m) (hn c) (hn m)]
  · intro hg m
    have hm := hg m
    rw [← not_lt] at hm ⊢
    rwa [h (pr c) (pr m) (hn c) (hn m)]

theorem expect_affine {Ω : Type*} [Fintype Ω] (p : Prospect Ω) (a b : ℚ)
    (hsum : (∑ ω, p.w ω) = 1) :
    p.expect (fun x => a * x + b) = a * p.expect id + b := by
  unfold Prospect.expect
  have key : ∀ ω, p.w ω * (a * p.M ω + b) = a * (p.w ω * id (p.M ω)) + b * p.w ω := by
    intro ω
    simp only [id_eq]
    ring
  rw [Finset.sum_congr rfl (fun ω _ => key ω), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]

theorem affine_choiceEquiv (Ω : Type*) [Fintype Ω] {a : ℚ} (ha : 0 < a) (b : ℚ) :
    ChoiceEquiv Ω (fun x => a * x + b) id := by
  intro p q hp hq
  rw [expect_affine p a b hp.2, expect_affine q a b hq.2]
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    nlinarith
  · intro h
    nlinarith

/-- Dividing by one positive number `F` preserves every comparison. Read `F` as
E(F), one number for every means compared (L-FIX): ranking by E(M | m)/E(F)
and by E(M | m) are the same purpose by function. -/
theorem ratio_choiceEquiv (Ω : Type*) [Fintype Ω] {F : ℚ} (hF : 0 < F) :
    ChoiceEquiv Ω (fun x => x / F) id := by
  have h := affine_choiceEquiv Ω (inv_pos.mpr hF) 0
  intro p q hp hq
  have e : (fun x : ℚ => x / F) = (fun x => F⁻¹ * x + 0) := by
    funext x
    rw [add_zero, div_eq_inv_mul]
  rw [e]
  exact h p q hp hq

/-- "10 or 0 at even odds". -/
def gambleProspect : Prospect Bool := ⟨fun _ => 1 / 2, fun ω => if ω then 10 else 0⟩

/-- "6 for sure". -/
def sureProspect : Prospect Bool := ⟨fun _ => 1 / 2, fun _ => 6⟩

theorem square_not_choiceEquiv : ¬ ChoiceEquiv Bool (fun x => x ^ 2) id := by
  intro h
  have hiff := h gambleProspect sureProspect
    ⟨fun _ => by norm_num [gambleProspect], by norm_num [gambleProspect, Fintype.sum_bool]⟩
    ⟨fun _ => by norm_num [sureProspect], by norm_num [sureProspect, Fintype.sum_bool]⟩
  have hid : gambleProspect.expect id < sureProspect.expect id := by
    norm_num [Prospect.expect, gambleProspect, sureProspect, Fintype.sum_bool]
  have hsq := hiff.mpr hid
  norm_num [Prospect.expect, gambleProspect, sureProspect, Fintype.sum_bool] at hsq

/-! ## 25. Dominance yields realization

From T-DOM (each choice a representable optimum) to the factual history.
A dynamic problem: at state `s` with `n + 1` steps left, means `m` gains
`gain s m` and leads to `next s m`. `V n s` is the best attainable total. `V`
and `Q` belong to a model of the problem (the representation layer), not to the
fact layer, which has only the one history. At the start `V` is the model's
best attainable total, the value of E(F) at the model's optimum (L-FIX); it
equals the factual F only when the model is correct and the optimum is
followed. `Q n s m`
is the value of `m`: its gain plus the best continuation. `total π n s` is what
the choosing rule `π` accumulates.

* No rule exceeds `V` (`total_le_V`), and a rule that picks a `Q`-optimum at
  every step attains it (`greedy_total_eq_V`): `V` is F.
* Ideal case: if A's representation is correct (the score of a means is its
  true value `Q`) and P* dominates in the T-DOM sense, the history reaches the
  full amount (`dominance_realizes`), so M/F = 1 (`dominance_ratio_one`).
* Non-ideal case: if each score is within ε of the true value, the rule that
  dominates under those scores loses at most 2ε per step
  (`approx_dominance`). -/

section Realization
variable [Nonempty Means]

structure DynProblem (St : Type*) (Means : Type*) where
  next : St → Means → St
  gain : St → Means → ℚ

/-- Best attainable total with `n` steps left: the full amount. -/
noncomputable def DynProblem.V {St : Type*} (D : DynProblem St Means) : Nat → St → ℚ
  | 0, _ => 0
  | n + 1, s => Finset.univ.sup' Finset.univ_nonempty
      (fun m => D.gain s m + D.V n (D.next s m))

/-- True value of means `m` with `n + 1` steps left: gain plus best continuation. -/
noncomputable def DynProblem.Q {St : Type*} (D : DynProblem St Means) (n : Nat) (s : St)
    (m : Means) : ℚ :=
  D.gain s m + D.V n (D.next s m)

/-- What the choosing rule accumulates; `π n s` is the choice with `n + 1` steps left. -/
def DynProblem.total {St : Type*} (D : DynProblem St Means) (π : Nat → St → Means) :
    Nat → St → ℚ
  | 0, _ => 0
  | n + 1, s => D.gain s (π n s) + D.total π n (D.next s (π n s))

theorem DynProblem.V_succ {St : Type*} (D : DynProblem St Means) (n : Nat) (s : St) :
    D.V (n + 1) s = Finset.univ.sup' Finset.univ_nonempty (fun m => D.Q n s m) := by
  simp only [DynProblem.V, DynProblem.Q]

theorem DynProblem.total_succ {St : Type*} (D : DynProblem St Means) (π : Nat → St → Means)
    (n : Nat) (s : St) :
    D.total π (n + 1) s = D.gain s (π n s) + D.total π n (D.next s (π n s)) := by
  simp only [DynProblem.total]

theorem DynProblem.total_le_V {St : Type*} (D : DynProblem St Means) (π : Nat → St → Means) :
    ∀ n s, D.total π n s ≤ D.V n s := by
  intro n
  induction n with
  | zero => intro s; simp [DynProblem.total, DynProblem.V]
  | succ n ih =>
    intro s
    rw [D.total_succ, D.V_succ]
    have h1 : D.gain s (π n s) + D.total π n (D.next s (π n s)) ≤ D.Q n s (π n s) := by
      unfold DynProblem.Q
      linarith [ih (D.next s (π n s))]
    exact le_trans h1 (Finset.le_sup' (fun m => D.Q n s m) (Finset.mem_univ (π n s)))

theorem DynProblem.greedy_total_eq_V {St : Type*} (D : DynProblem St Means)
    (π : Nat → St → Means) (hopt : ∀ n s m, D.Q n s m ≤ D.Q n s (π n s)) :
    ∀ n s, D.total π n s = D.V n s := by
  intro n
  induction n with
  | zero => intro s; simp [DynProblem.total, DynProblem.V]
  | succ n ih =>
    intro s
    rw [D.total_succ, D.V_succ, ih]
    have hq : D.gain s (π n s) + D.V n (D.next s (π n s)) = D.Q n s (π n s) := rfl
    rw [hq]
    apply le_antisymm
    · exact Finset.le_sup' (fun m => D.Q n s m) (Finset.mem_univ (π n s))
    · exact Finset.sup'_le _ _ (fun m _ => hopt n s m)

/-- Correct representation: every means is represented, and its score is its
true value. Situation `(n, s)` has `n + 1` steps left. -/
noncomputable def DynProblem.correctRep {St : Type*} (D : DynProblem St Means) :
    RootProblem (Nat × St) Means where
  rep := fun _ _ => True
  score := fun x m => D.Q x.1 x.2 m

theorem DynProblem.dominance_realizes {St : Type*} (D : DynProblem St Means)
    (π : Nat → St → Means) (hdom : D.correctRep.Dominates (fun x => π x.1 x.2)) :
    ∀ n s, D.total π n s = D.V n s := by
  apply D.greedy_total_eq_V π
  intro n s m
  have h := (D.correctRep.dominates_iff _).mp hdom (n, s)
  unfold RootProblem.OptimalAt at h
  exact h.2 m trivial

theorem DynProblem.dominance_ratio_one {St : Type*} (D : DynProblem St Means)
    (π : Nat → St → Means) (hdom : D.correctRep.Dominates (fun x => π x.1 x.2))
    (n : Nat) (s : St) (hF : 0 < D.V n s) :
    D.total π n s / D.V n s = 1 := by
  rw [D.dominance_realizes π hdom n s]
  exact div_self (ne_of_gt hF)

theorem DynProblem.approx_dominance {St : Type*} (D : DynProblem St Means)
    (π : Nat → St → Means) (score : Nat → St → Means → ℚ) {ε : ℚ}
    (herr : ∀ n s m, |score n s m - D.Q n s m| ≤ ε)
    (hdom : ∀ n s m, score n s m ≤ score n s (π n s)) :
    ∀ n s, D.V n s - 2 * ε * n ≤ D.total π n s := by
  intro n
  induction n with
  | zero => intro s; simp [DynProblem.total, DynProblem.V]
  | succ n ih =>
    intro s
    rw [D.total_succ, D.V_succ]
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset Means).Nonempty) (fun m => D.Q n s m)
    have hV : Finset.univ.sup' Finset.univ_nonempty (fun m => D.Q n s m) = D.Q n s m := hm
    rw [hV]
    obtain ⟨h1a, h1b⟩ := abs_le.mp (herr n s m)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (herr n s (π n s))
    have h3 := hdom n s m
    have h4 := ih (D.next s (π n s))
    simp only [DynProblem.Q] at h1a h1b h2a h2b ⊢
    push_cast
    linarith

end Realization

/-! ## 26. When several purposes can govern together (O1 generalized)

Several recognized evaluations, one choosing rule. A rule satisfies all of
them (T-DOM for each) iff in every situation some represented means is
optimal under all of them at once (`dominates_exists_iff`). If in some
situation no means is (`conflict_no_rule`), no rule can satisfy all: this is
the contradiction O1 removes (§15 is an instance). A single root always has
such a rule (`root_exists`). Purposes that make the same strict comparisons as
the root on the represented means, situation by situation (local equivalence,
T19-FP), coexist with it (`locally_equivalent_coexist`).

L-NC: purposes that are all held, i.e. dominate one rule over the situations
met, have a common optimum in each of those situations
(`held_purposes_no_conflict`). So a contradiction among held purposes cannot be
retained: O1 follows from D7 and T-DOM. -/

structure MultiProblem (Sit : Type*) (Ev : Type*) (Means : Type*) where
  rep : Sit → Means → Prop
  recognized : Ev → Prop
  score : Ev → Sit → Means → ℚ

/-- `c` is represented in `s` and optimal there under every recognized evaluation. -/
def MultiProblem.CommonOptimal {Sit Ev : Type*} (P : MultiProblem Sit Ev Means)
    (s : Sit) (c : Means) : Prop :=
  P.rep s c ∧ ∀ e, P.recognized e → ∀ m, P.rep s m → P.score e s m ≤ P.score e s c

def MultiProblem.Dominates {Sit Ev : Type*} (P : MultiProblem Sit Ev Means)
    (π : Sit → Means) : Prop :=
  ∀ s, P.CommonOptimal s (π s)

theorem MultiProblem.dominates_exists_iff {Sit Ev : Type*} (P : MultiProblem Sit Ev Means) :
    (∃ π, P.Dominates π) ↔ ∀ s, ∃ c, P.CommonOptimal s c := by
  constructor
  · rintro ⟨π, hπ⟩ s
    exact ⟨π s, hπ s⟩
  · intro h
    choose π hπ using h
    exact ⟨π, hπ⟩

theorem MultiProblem.conflict_no_rule {Sit Ev : Type*} (P : MultiProblem Sit Ev Means)
    (s : Sit) (hs : ∀ c, ¬ P.CommonOptimal s c) : ¬ ∃ π, P.Dominates π := by
  rw [P.dominates_exists_iff]
  intro h
  obtain ⟨c, hc⟩ := h s
  exact hs c hc

theorem MultiProblem.locally_equivalent_coexist {Sit Ev : Type*}
    (P : MultiProblem Sit Ev Means) (root : Ev)
    (equiv : ∀ e, P.recognized e → ∀ s m m', P.rep s m → P.rep s m' →
      (P.score e s m < P.score e s m' ↔ P.score root s m < P.score root s m'))
    (hne : ∀ s, ∃ m, P.rep s m) : ∃ π, P.Dominates π := by
  classical
  rw [P.dominates_exists_iff]
  intro s
  obtain ⟨m0, hm0⟩ := hne s
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (P.rep s))
    (fun m => P.score root s m) ⟨m0, by simp [hm0]⟩
  have hcr : P.rep s c := (Finset.mem_filter.mp hc).2
  refine ⟨c, ?_⟩
  unfold MultiProblem.CommonOptimal
  refine ⟨hcr, ?_⟩
  intro e he m hm
  rw [← not_lt, equiv e he s c m hcr hm, not_lt]
  exact hmax m (by simp [hm])

theorem MultiProblem.held_purposes_no_conflict {Sit Ev : Type*}
    (P : MultiProblem Sit Ev Means) (π : Sit → Means) (h : P.Dominates π) :
    ∀ s, ∃ c, P.CommonOptimal s c :=
  (P.dominates_exists_iff).mp ⟨π, h⟩

/-- A single root: the root is locally equivalent to itself. -/
theorem MultiProblem.root_exists {Sit Ev : Type*} (P : MultiProblem Sit Ev Means)
    (root : Ev) (onlyRoot : ∀ e, P.recognized e → e = root)
    (hne : ∀ s, ∃ m, P.rep s m) : ∃ π, P.Dominates π := by
  apply P.locally_equivalent_coexist root _ hne
  intro e he s m m' _ _
  rw [onlyRoot e he]

/-! ## 27. Retained contradictions and impossible roots

Every class is a class of SE systems, named by its
properties (O2 generation, O4 fact-responsive probability, capacity limits).
O1 is not a property one may lack: by L-NC (§26) a contradiction cannot be
retained among held purposes.

* What "retaining" a contradiction amounts to: in a situation with no common
  optimum, every choice is ranked below some represented means by one of the
  purposes (`MultiProblem.retained_contradiction_violates`), so that purpose
  does not dominate there; calling it held is a declaration (T-CAP).
* An impossible root held as if possible is an ideal target (§33). By fact its
  quantity is 0 under every rule (`impossible_root_ties`, T14), while achieved
  sub-purposes of an approaching chain carry positive quantity
  (`impossible_root_subpurposes_carry`). -/

/-- Where no means is optimal for all, every represented choice is ranked
below some represented means by some recognized purpose. -/
theorem MultiProblem.retained_contradiction_violates {Sit Ev : Type*}
    (P : MultiProblem Sit Ev Means) (s : Sit) (hs : ∀ c, ¬ P.CommonOptimal s c)
    (π : Sit → Means) (hrep : P.rep s (π s)) :
    ∃ e, P.recognized e ∧ ∃ m, P.rep s m ∧ P.score e s (π s) < P.score e s m := by
  have h := hs (π s)
  unfold MultiProblem.CommonOptimal at h
  push_neg at h
  exact h hrep

open Classical in
/-- Factual quantity of a purpose under rule `π`: M if achieved, else 0 (D10, T14). -/
noncomputable def factualQ {R : Type*} (achieved : R → Prop) (M : R → ℚ) (π : R) : ℚ :=
  if achieved π then M π else 0

/-- An impossible purpose has factual quantity 0 under every rule. -/
theorem impossible_root_ties {R : Type*} (achieved : R → Prop) (M : R → ℚ)
    (imp : ∀ π, ¬ achieved π) (π π' : R) :
    factualQ achieved M π = factualQ achieved M π' := by
  unfold factualQ
  rw [if_neg (imp π), if_neg (imp π')]

/-- Under a rule `π`, an impossible root has quantity 0 while the achieved
sub-purposes of an approaching chain carry positive quantity. -/
theorem impossible_root_subpurposes_carry {R : Type*} {n : Nat}
    (rootAchieved : R → Prop) (rootM : R → ℚ) (imp : ∀ π, ¬ rootAchieved π)
    (subAchieved : Fin n → R → Prop) (subM : Fin n → R → ℚ) (π : R)
    (hsub : ∀ k, subAchieved k π) (hpos : ∀ k, 0 < subM k π) (hn : 0 < n) :
    factualQ rootAchieved rootM π = 0 ∧
      0 < ∑ k, factualQ (subAchieved k) (subM k) π := by
  refine ⟨?_, ?_⟩
  · unfold factualQ
    rw [if_neg (imp π)]
  · have hq : ∀ k, factualQ (subAchieved k) (subM k) π = subM k π := by
      intro k
      unfold factualQ
      rw [if_pos (hsub k)]
    simp only [hq]
    have : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun k _ => hpos k) this

/-! ## 28. Time: no pure time preference under P*

M is additive over the window (D10), so the total does not depend on when each
part arrives (`no_time_preference`). A later part counts less only through the
probability `q t`, in A's representation, that it is still received within
the window (`windowTotal`); with a certain window there is no discount
(`certain_window_no_discount`). Example: 5 now against 6 later, the later 6
reached with probability p: the later is better iff p > 5/6
(`later_better_iff`); with p = 1 it is always better. -/

theorem no_time_preference {n : Nat} (g : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    ∑ t, g (σ t) = ∑ t, g t :=
  Equiv.sum_comp σ g

/-- Expected total when the part `g t` is received only if the window is still
open at `t`, with probability `q t`. -/
def windowTotal {n : Nat} (q g : Fin n → ℚ) : ℚ :=
  ∑ t, q t * g t

theorem certain_window_no_discount {n : Nat} (q g : Fin n → ℚ) (h : ∀ t, q t = 1) :
    windowTotal q g = ∑ t, g t := by
  unfold windowTotal
  simp [h]

theorem later_better_iff (p : ℚ) : 5 < p * 6 ↔ 5 / 6 < p := by
  constructor <;> intro h <;> linarith

/-! ## 29. Risk: neutral in total M, cautious through ruin

P* ranks by expected total M (L-FEQ), so it is neutral to risk in total M.
Caution appears when a loss ends A's further contribution ("ruin"): a risky
means wins `a` with probability `p` and continues, and otherwise gets 0 and A
contributes nothing more; a safe means gets `b` and continues; A's further
contribution is worth `V`. The risky means
can be better in immediate expected M (`b < p * a`) and worse in total
(`ruin_caution`). Example: even odds of 10, against 4 for sure, with a
future worth more than 2 (`ruin_example`). -/

theorem ruin_caution {p a b V : ℚ} (hfut : p * a - b < V * (1 - p)) :
    p * (a + V) < b + V := by
  nlinarith

theorem ruin_example (V : ℚ) (hV : 2 < V) :
    (4 : ℚ) < 1 / 2 * 10 ∧ 1 / 2 * (10 + V) < 4 + V := by
  constructor <;> linarith

/-! ## 30. Opportunity loss (representation layer)

A's estimate of F is one number (L-FIX), so for P* the opportunity loss of a
means `c` in situation `s` is: the expected M of an optimum `o` among the
represented means, minus the expected M of `c` (`oppLoss`). It is never
negative (`oppLoss_nonneg`), and the choice is governed iff its opportunity
loss is 0 (`governedAt_iff_oppLoss_zero`). So under P*, a means with positive
opportunity loss is never chosen; the notion measures choices made by other
standards. An agent choosing by its own evaluation (here: shortest route) can
have opportunity loss 0 by its own standard and positive opportunity loss by
expected M (`own_zero_M_positive`, the gap of §14 and §20). Effects on other
systems' interactions are counted in M(U), hence in this loss. -/

/-- Opportunity loss of `c` in situation `s`, against an optimum `o`. -/
def RootProblem.oppLoss {Sit : Type*} (P : RootProblem Sit Means) (s : Sit)
    (o c : Means) : ℚ :=
  P.score s o - P.score s c

theorem RootProblem.oppLoss_nonneg {Sit : Type*} (P : RootProblem Sit Means) (s : Sit)
    {o c : Means} (ho : ∀ m, P.rep s m → P.score s m ≤ P.score s o) (hc : P.rep s c) :
    0 ≤ P.oppLoss s o c := by
  unfold RootProblem.oppLoss
  linarith [ho c hc]

theorem RootProblem.governedAt_iff_oppLoss_zero {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) (s : Sit) {o : Means} (hor : P.rep s o)
    (ho : ∀ m, P.rep s m → P.score s m ≤ P.score s o) (hc : P.rep s (π s)) :
    P.GovernedAt π s ↔ P.oppLoss s o (π s) = 0 := by
  rw [P.governedAt_iff_optimalAt]
  unfold RootProblem.OptimalAt RootProblem.oppLoss
  constructor
  · rintro ⟨_, hmax⟩
    have h1 := hmax o hor
    have h2 := ho (π s) hc
    linarith
  · intro h
    refine ⟨hc, fun m hm => ?_⟩
    have := ho m hm
    linarith

/-- Two scores on the road example: own (prefers `false`, the shorter route)
and expected M (prefers `true`, the richer route). -/
def ownRoad : RootProblem Unit Bool where
  rep := fun _ _ => True
  score := fun _ m => if m then 0 else 1

def mRoad : RootProblem Unit Bool where
  rep := fun _ _ => True
  score := fun _ m => if m then 1 else 0

theorem own_zero_M_positive :
    ownRoad.oppLoss () false false = 0 ∧ 0 < mRoad.oppLoss () true false := by
  constructor <;> norm_num [RootProblem.oppLoss, ownRoad, mRoad]

/-! ## 31. Allocation between two sub-purposes (conditional theorem)

Condition: diminishing returns, each extra unit adds no more than the one
before (`hf`, `hg`). `B` units go to two sub-purposes, `x` to the first and
`B - x` to the second, with total `f x + g (B - x)`. Under the condition, an
allocation from which moving one unit either way does not raise the total is
optimal among all allocations (`two_subpurpose_allocation`). Without the
condition only the converse holds: an optimal allocation admits no improving
one-unit move (`global_max_local`). -/

/-- Change in the total when one more unit goes to the first sub-purpose. -/
def allocIncr (T : Nat → ℚ) (z : Nat) : ℚ := T (z + 1) - T z

theorem allocIncr_antitone (T : Nat → ℚ) (B : Nat)
    (hd : ∀ z, z + 2 ≤ B → allocIncr T (z + 1) ≤ allocIncr T z) :
    ∀ k a, a + k + 1 ≤ B → allocIncr T (a + k) ≤ allocIncr T a := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    have h1 := hd (a + k) (by omega)
    have h2 := ih a (by omega)
    rw [show a + (k + 1) = a + k + 1 by omega]
    linarith

theorem local_max_global (T : Nat → ℚ) (B x : Nat) (hx : x ≤ B)
    (hd : ∀ z, z + 2 ≤ B → allocIncr T (z + 1) ≤ allocIncr T z)
    (hup : x < B → allocIncr T x ≤ 0) (hdown : ∀ z, z + 1 = x → 0 ≤ allocIncr T z) :
    ∀ y, y ≤ B → T y ≤ T x := by
  intro y hy
  rcases le_total x y with hxy | hyx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have key : ∀ j, x + j ≤ B → T (x + j) ≤ T x := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := hup (by omega)
        have h1 := allocIncr_antitone T B hd j x (by omega)
        have h2 : allocIncr T (x + j) = T (x + j + 1) - T (x + j) := rfl
        have h3 := ih (by omega)
        rw [show x + (j + 1) = x + j + 1 by omega]
        linarith
    exact key k hy
  · rcases Nat.eq_zero_or_pos x with hx0 | hx0
    · have hy0 : y = 0 := by omega
      simp only [hy0, hx0, le_refl]
    · have hz : 0 ≤ allocIncr T (x - 1) := hdown (x - 1) (by omega)
      have hinc : ∀ z, z < x → T z ≤ T (z + 1) := by
        intro z hzx
        obtain ⟨k, hk⟩ : ∃ k, x - 1 = z + k := ⟨x - 1 - z, by omega⟩
        have h3 := allocIncr_antitone T B hd k z (by omega)
        rw [← hk] at h3
        have h4 : 0 ≤ allocIncr T z := le_trans hz h3
        unfold allocIncr at h4
        linarith
      have chain : ∀ k y, y + k ≤ x → T y ≤ T (y + k) := by
        intro k
        induction k with
        | zero => intro y _; simp
        | succ k ih =>
          intro y hyk
          have h1 := ih y (by omega)
          have h2 := hinc (y + k) (by omega)
          rw [show y + (k + 1) = y + k + 1 by omega]
          linarith
      have h5 := chain (x - y) y (by omega)
      rwa [show y + (x - y) = x by omega] at h5

theorem global_max_local (T : Nat → ℚ) (B x : Nat) (hx : x ≤ B)
    (hmax : ∀ y, y ≤ B → T y ≤ T x) :
    (x < B → allocIncr T x ≤ 0) ∧ (∀ z, z + 1 = x → 0 ≤ allocIncr T z) := by
  refine ⟨fun h => ?_, fun z hz => ?_⟩
  · unfold allocIncr
    have := hmax (x + 1) (by omega)
    linarith
  · unfold allocIncr
    have := hmax z (by omega)
    rw [hz]
    linarith

/-- Diminishing returns in both sub-purposes give diminishing increments of the total. -/
theorem split_allocIncr_antitone (f g : Nat → ℚ) (B : Nat)
    (hf : ∀ z, f (z + 2) - f (z + 1) ≤ f (z + 1) - f z)
    (hg : ∀ z, g (z + 2) - g (z + 1) ≤ g (z + 1) - g z) :
    ∀ z, z + 2 ≤ B →
      allocIncr (fun y => f y + g (B - y)) (z + 1) ≤ allocIncr (fun y => f y + g (B - y)) z := by
  intro z hz
  unfold allocIncr
  show f (z + 1 + 1) + g (B - (z + 1 + 1)) - (f (z + 1) + g (B - (z + 1))) ≤
    f (z + 1) + g (B - (z + 1)) - (f z + g (B - z))
  obtain ⟨w, hw⟩ : ∃ w, w = B - (z + 2) := ⟨_, rfl⟩
  have h1 : B - (z + 1 + 1) = w := by omega
  have h2 : B - (z + 1) = w + 1 := by omega
  have h3 : B - z = w + 2 := by omega
  have e0 : f (z + 1 + 1) = f (z + 2) := rfl
  rw [h1, h2, h3, e0]
  have := hf z
  have := hg w
  linarith

/-- Conditional theorem: under diminishing returns, an allocation with no
improving one-unit move is optimal. -/
theorem two_subpurpose_allocation (f g : Nat → ℚ) (B x : Nat) (hx : x ≤ B)
    (hf : ∀ z, f (z + 2) - f (z + 1) ≤ f (z + 1) - f z)
    (hg : ∀ z, g (z + 2) - g (z + 1) ≤ g (z + 1) - g z)
    (hup : x < B → allocIncr (fun y => f y + g (B - y)) x ≤ 0)
    (hdown : ∀ z, z + 1 = x → 0 ≤ allocIncr (fun y => f y + g (B - y)) z) :
    ∀ y, y ≤ B → f y + g (B - y) ≤ f x + g (B - x) :=
  local_max_global (fun y => f y + g (B - y)) B x hx
    (split_allocIncr_antitone f g B hf hg) hup hdown

/-! ## 32. Rational deviation and reality deviation

All evaluations are evaluation functions; a represented one ranks the options
A has not excluded as impossible, by A's representation (e.g. the represented
displacement evaluation function: larger x is better). Both sides of a
comparison are taken in the same layer.

Rational deviation: how far the choice made under another purpose is from P*,
on the options, in expected M (`RootProblem.oppLoss` of the M-problem at the
chosen means). It is never negative (`oppLoss_nonneg`); it can be 0 by
coincidence in one situation (`habit_deviation`); it is 0 in every situation
iff the rule is P*-dominated (`dominates_iff_deviation_zero`).

Reality deviation: fact minus representation (`realityDeviation`); this is the
one cross-layer quantity, and its sign is not fixed. The shortfall of the
actual history from F splits exactly into four parts
(`shortfall_decomposition`): the reality deviation of F; the gap between A's
estimate of F and the best expected M among the represented options (0 whenever
E(F) is the solution of the joint system, which is the largest feasible
expected M: L-FIX, module ATIEvalFixedPoint, `EFD_max`, `EFD_attained`;
nonzero only for an estimate the joint system does not fix); the
rational deviation; and minus the reality deviation of the chosen means. -/

theorem RootProblem.dominates_iff_deviation_zero {Sit : Type*} (P : RootProblem Sit Means)
    (π : Sit → Means) (o : Sit → Means) (hor : ∀ s, P.rep s (o s))
    (ho : ∀ s m, P.rep s m → P.score s m ≤ P.score s (o s)) (hc : ∀ s, P.rep s (π s)) :
    P.Dominates π ↔ ∀ s, P.oppLoss s (o s) (π s) = 0 := by
  unfold RootProblem.Dominates
  exact forall_congr' fun s => P.governedAt_iff_oppLoss_zero π s (hor s) (ho s) (hc s)

theorem habit_deviation :
    roadProblem.oppLoss false false (habitRule false) = 0 ∧
      roadProblem.oppLoss true true (habitRule true) = 1 := by
  constructor <;> norm_num [RootProblem.oppLoss, roadProblem, habitRule]

/-- Reality deviation: fact minus A's representation of it. -/
def realityDeviation (fact rep : ℚ) : ℚ := fact - rep

/-- `F - Mc` = reality deviation of F + self-consistency gap `EF - Emax` +
rational deviation `Emax - EMc` − reality deviation of the chosen means. `EF`
is A's estimate of F, `Emax` the best expected M among the represented
options, `EMc` the expected M of the chosen means, `Mc` its factual M. -/
theorem shortfall_decomposition (F EF Emax EMc Mc : ℚ) :
    F - Mc = realityDeviation F EF + (EF - Emax) + (Emax - EMc) -
      realityDeviation Mc EMc := by
  unfold realityDeviation
  ring

/-! ## 33. Ideal targets

An ideal target is first an impossible purpose: no rule achieves it
(`impossible`), so its factual quantity is 0 under every rule
(`IdealTarget.factual_zero`). In A's represented world it acts as the root,
with a represented evaluation function over the options A has not excluded as
unable to reach it (e.g. displacement: larger x is better). Before A
recognizes the impossibility it ranks options (`idealTarget_ranks_before`).
When A recognizes it at `tc`, every option is excluded, so the evaluation has
nothing left to rank (`collapsed`). From then on no choice is governed by it
(`IdealTarget.collapsed_governs_nothing`) and it fails D7-NV on every later
situation (`IdealTarget.collapsed_fails_nonvacuity`): it is no longer a
purpose. An agent holding nothing else then has no dominant expectation and is
not in SE (A3). An agent that can generate purposes and reflects takes P* as
root (Cor 19.4) and re-roots its still-possible sub-purposes (T-ROOT);
reflection is not required, and an agent that does not reflect, or cannot
generate, keeps its remaining purposes without a root. -/

structure IdealTarget (Means : Type*) where
  /-- The represented evaluation at time `t`, over the options not excluded. -/
  problem : RootProblem Nat Means
  /-- Whether a rule achieves the target, in fact. -/
  achieved : (Nat → Means) → Prop
  impossible : ∀ π, ¬ achieved π
  /-- The time A recognizes the target as impossible. -/
  tc : Nat
  collapsed : ∀ t, tc ≤ t → ∀ m, ¬ problem.rep t m

theorem IdealTarget.factual_zero (I : IdealTarget Means) (M : (Nat → Means) → ℚ)
    (π : Nat → Means) : factualQ I.achieved M π = 0 := by
  unfold factualQ
  rw [if_neg (I.impossible π)]

theorem IdealTarget.collapsed_governs_nothing (I : IdealTarget Means) (π : Nat → Means)
    (t : Nat) (ht : I.tc ≤ t) : ¬ I.problem.GovernedAt π t := by
  unfold RootProblem.GovernedAt
  rintro ⟨hrep, _⟩
  exact I.collapsed t ht (π t) hrep

/-- D7-NV on the situations from `t` on: some situation in which some
represented means is ranked below another. -/
def RootProblem.ExcludesFrom {Sit : Type*} [LE Sit] (P : RootProblem Sit Means) (t : Sit) : Prop :=
  ∃ s, t ≤ s ∧ ∃ c m, P.rep s c ∧ P.rep s m ∧ P.score s c < P.score s m

theorem IdealTarget.collapsed_fails_nonvacuity (I : IdealTarget Means) :
    ¬ I.problem.ExcludesFrom I.tc := by
  rintro ⟨s, hs, c, _, hc, _, _⟩
  exact I.collapsed s hs c hc

/-- Example: displacement over `Bool` (`true` goes further); recognized at 5. -/
def displacementTarget : IdealTarget Bool where
  problem := ⟨fun t _ => t < 5, fun _ m => if m then 1 else 0⟩
  achieved := fun _ => False
  impossible := fun _ h => h
  tc := 5
  collapsed := by
    intro t ht m h
    have h' : t < 5 := h
    omega

theorem idealTarget_ranks_before :
    ¬ displacementTarget.problem.GovernedAt (fun _ => false) 0 := by
  unfold RootProblem.GovernedAt
  rintro ⟨_, hn⟩
  exact hn ⟨true, (show (0 : Nat) < 5 by norm_num), by norm_num [displacementTarget]⟩

/-! ## 34. Time-varying evaluation functions

An evaluation function that changes with time can reverse a choice: with the
discounted evaluation `amount / (1 + delay)`, at time 0 "7 at time 3" beats
"5 at time 2", and at time 2 the order is reversed (`discount_reversal`).
P*'s evaluation does not depend on when it is applied (§28), so such a
reversal does not occur under it (`undiscounted_no_reversal`). A change of
A's ranking caused by new evidence (D25) is a change of representation, not of
the evaluation function. -/

def discountedEval (amount : ℚ) (time now : ℚ) : ℚ := amount / (1 + (time - now))

theorem discount_reversal :
    discountedEval 5 2 0 < discountedEval 7 3 0 ∧ discountedEval 7 3 2 < discountedEval 5 2 2 := by
  constructor <;> norm_num [discountedEval]

/-- P*'s evaluation of an amount: it does not depend on the time of evaluation. -/
def undiscountedEval (amount : ℚ) (_time _now : ℚ) : ℚ := amount

theorem undiscounted_no_reversal (a b ta tb now now' : ℚ) :
    undiscountedEval a ta now < undiscountedEval b tb now ↔
      undiscountedEval a ta now' < undiscountedEval b tb now' :=
  Iff.rfl

/-! ## 35. Purpose sets

The purpose set over time is an object of study (`PurposeSetProcess`). A
progressive purpose set changes in one direction only: expanding (purposes are
added, none dropped) or shrinking (purposes are dropped, none added).

* Shrinking, finitely many purposes: it stops changing after finitely many
  steps (`shrinking_stabilizes`). A purpose set without generation (SE-closed)
  only loses purposes, by achievement or abandonment, so it is of this kind.
* Expanding: a pair once admitted is never removed
  (`expanding_conflict_persists`). Held purposes cannot conflict in a
  situation A meets (L-NC), so an expanding set of held purposes never admits
  a pair that conflicts in a situation A later meets. -/

structure PurposeSetProcess (Goal : Type*) where
  P : Nat → Goal → Prop

def PurposeSetProcess.Expanding {Goal : Type*} (A : PurposeSetProcess Goal) : Prop :=
  ∀ t g, A.P t g → A.P (t + 1) g

def PurposeSetProcess.Shrinking {Goal : Type*} (A : PurposeSetProcess Goal) : Prop :=
  ∀ t g, A.P (t + 1) g → A.P t g

def PurposeSetProcess.Progressive {Goal : Type*} (A : PurposeSetProcess Goal) : Prop :=
  A.Expanding ∨ A.Shrinking

theorem PurposeSetProcess.shrinking_subset {Goal : Type*} (A : PurposeSetProcess Goal)
    (h : A.Shrinking) : ∀ k t g, A.P (t + k) g → A.P t g := by
  intro k
  induction k with
  | zero => intro t g hg; simpa using hg
  | succ k ih => intro t g hg; exact ih t g (h (t + k) g hg)

theorem PurposeSetProcess.expanding_superset {Goal : Type*} (A : PurposeSetProcess Goal)
    (h : A.Expanding) : ∀ k t g, A.P t g → A.P (t + k) g := by
  intro k
  induction k with
  | zero => intro t g hg; simpa using hg
  | succ k ih => intro t g hg; exact h (t + k) g (ih t g hg)

theorem PurposeSetProcess.shrinking_stabilizes {Goal : Type*} [Fintype Goal]
    (A : PurposeSetProcess Goal) (h : A.Shrinking) :
    ∃ T, ∀ t, T ≤ t → ∀ g, A.P t g ↔ A.P T g := by
  classical
  have hex : ∃ n, ∃ t, (Finset.univ.filter (A.P t)).card = n := ⟨_, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec hex
  refine ⟨T, fun t ht g => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  constructor
  · intro hg
    exact A.shrinking_subset h k T g hg
  · intro hg
    have hsub : Finset.univ.filter (A.P (T + k)) ⊆ Finset.univ.filter (A.P T) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact A.shrinking_subset h k T x hx
    have hle : (Finset.univ.filter (A.P T)).card ≤ (Finset.univ.filter (A.P (T + k))).card := by
      rw [hT]
      exact Nat.find_min' hex ⟨T + k, rfl⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have hmem : g ∈ Finset.univ.filter (A.P T) := by simp [hg]
    rw [← heq] at hmem
    simpa using hmem

theorem PurposeSetProcess.expanding_conflict_persists {Goal : Type*}
    (A : PurposeSetProcess Goal) (h : A.Expanding) (conflict : Goal → Goal → Prop)
    {g₁ g₂ : Goal} {t : Nat} (h₁ : A.P t g₁) (h₂ : A.P t g₂) (hc : conflict g₁ g₂) :
    ∀ k, A.P (t + k) g₁ ∧ A.P (t + k) g₂ ∧ conflict g₁ g₂ :=
  fun k => ⟨A.expanding_superset h k t g₁ h₁, A.expanding_superset h k t g₂ h₂, hc⟩

/-! ## 36. Purpose contents: states, conditions, transitions

A purpose is the transition of its target from not achieved to achieved in
the one actual history; at its generation `a` the target is not yet achieved. Whether and when this happens is fixed by the
history alone; χ is an objective quantity, whatever A expects.

Three forms of content are inter-convertible:

* S, history-states. The history-state at `t` (`histState`) is the time
  label `t` with the history up to `t`. History-states never recur in one
  history (`histState_no_recurrence`), unlike physical states, which can
  return (s0 → s1 → s0, Paper I). A target is a set of history-states. An
  untimed physical-state target is the special case that looks only at the
  current physical state, at any time label (`physTarget`, `physTarget_iff`).
* C, conditions on the history up to the window's end (`Content`).
* R, the transition: `AchievedBy T a ω t` says a target history-state has
  appeared in [a, t]. It never goes back (`achievedBy_mono`), depends only on
  the history so far (`achievedBy_causal`), and when the target is reached
  there is a first time at which it switches from not achieved to achieved
  (`first_transition`).

C → S → C: the target set of a condition (`Content.targetSet`) is reached in
the window iff the condition holds (`Content.reached_iff`). S → R: reaching
a target in [a, b] is `AchievedBy` at `b` (by definition). The special
contents (deadline, maintenance, until, conditional, periodic) are
conditions (`byDeadline`, `maintain`, `untilC`, `ifThen`, `periodicFamily`),
hence also history-state targets and transitions. A maintenance target, for
instance, is reached only at the window's end, by the history-state whose
history kept the condition throughout; a physical-state target cannot express
it (`return_separates`). -/

/-- A history: A's state at each event index. -/
abbrev Traj (St : Type*) := Nat → St

/-- The history-state at `t`: the time label and the history up to `t`. -/
def histState {St : Type*} (ω : Traj St) (t : Nat) : Nat × (Nat → Option St) :=
  (t, fun u => if u ≤ t then some (ω u) else none)

theorem histState_time {St : Type*} {ω ω' : Traj St} {t t' : Nat}
    (h : histState ω t = histState ω' t') : t = t' :=
  congrArg Prod.fst h

theorem histState_no_recurrence {St : Type*} (ω : Traj St) {t t' : Nat} (hne : t ≠ t') :
    histState ω t ≠ histState ω t' :=
  fun h => hne (histState_time h)

theorem histState_agree {St : Type*} {ω ω' : Traj St} {t : Nat}
    (h : histState ω t = histState ω' t) : ∀ u, u ≤ t → ω u = ω' u := by
  intro u hu
  have h2 := congrFun (congrArg Prod.snd h) u
  simpa [histState, hu] using h2

theorem histState_eq_of_agree {St : Type*} {ω ω' : Traj St} {u : Nat}
    (h : ∀ v, v ≤ u → ω v = ω' v) : histState ω u = histState ω' u := by
  unfold histState
  congr 1
  funext v
  by_cases hv : v ≤ u
  · rw [if_pos hv, if_pos hv, h v hv]
  · rw [if_neg hv, if_neg hv]

/-- An untimed physical-state target: any time label, current state in `φ`. -/
def physTarget {St : Type*} (φ : St → Prop) : Set (Nat × (Nat → Option St)) :=
  {σ | ∃ x, σ.2 σ.1 = some x ∧ φ x}

theorem physTarget_iff {St : Type*} (φ : St → Prop) (ω : Traj St) (t : Nat) :
    histState ω t ∈ physTarget φ ↔ φ (ω t) := by
  simp [physTarget, histState]

/-- C: a condition on the history up to the window's end `b`. -/
structure Content (St : Type*) where
  a : Nat
  b : Nat
  hab : a ≤ b
  cond : Traj St → Prop
  upToEnd : ∀ ω ω' : Traj St, (∀ t, t ≤ b → ω t = ω' t) → (cond ω ↔ cond ω')

/-- S → C reading: some target history-state appears in [a, b]. -/
def ReachedIn {St : Type*} (T : Set (Nat × (Nat → Option St))) (a b : Nat) (ω : Traj St) : Prop :=
  ∃ t, a ≤ t ∧ t ≤ b ∧ histState ω t ∈ T

/-- C → S: the history-states at `b` whose history satisfies the condition. -/
def Content.targetSet {St : Type*} (c : Content St) : Set (Nat × (Nat → Option St)) :=
  {σ | ∃ ω, histState ω c.b = σ ∧ c.cond ω}

theorem Content.reached_iff {St : Type*} (c : Content St) (ω : Traj St) :
    ReachedIn c.targetSet c.a c.b ω ↔ c.cond ω := by
  constructor
  · rintro ⟨t, _, _, hmem⟩
    simp only [Content.targetSet, Set.mem_setOf_eq] at hmem
    obtain ⟨ω', heq, hc⟩ := hmem
    have ht : c.b = t := histState_time heq
    subst ht
    exact (c.upToEnd ω' ω (histState_agree heq)).mp hc
  · intro hc
    refine ⟨c.b, c.hab, le_rfl, ?_⟩
    simp only [Content.targetSet, Set.mem_setOf_eq]
    exact ⟨ω, rfl, hc⟩

/-- R: the target has been achieved by `t`. -/
def AchievedBy {St : Type*} (T : Set (Nat × (Nat → Option St))) (a : Nat) (ω : Traj St)
    (t : Nat) : Prop :=
  ∃ u, a ≤ u ∧ u ≤ t ∧ histState ω u ∈ T

theorem achievedBy_mono {St : Type*} {T : Set (Nat × (Nat → Option St))} {a : Nat}
    {ω : Traj St} {t t' : Nat} (h : AchievedBy T a ω t) (htt : t ≤ t') : AchievedBy T a ω t' := by
  obtain ⟨u, ha, hu, hT⟩ := h
  exact ⟨u, ha, le_trans hu htt, hT⟩

theorem achievedBy_causal {St : Type*} (T : Set (Nat × (Nat → Option St))) (a : Nat)
    {ω ω' : Traj St} {t : Nat} (h : ∀ u, u ≤ t → ω u = ω' u) :
    AchievedBy T a ω t ↔ AchievedBy T a ω' t := by
  constructor
  · rintro ⟨u, ha, hu, hT⟩
    refine ⟨u, ha, hu, ?_⟩
    rw [← histState_eq_of_agree (ω := ω) (ω' := ω') (u := u) (fun v hv => h v (le_trans hv hu))]
    exact hT
  · rintro ⟨u, ha, hu, hT⟩
    refine ⟨u, ha, hu, ?_⟩
    rw [histState_eq_of_agree (ω := ω) (ω' := ω') (u := u) (fun v hv => h v (le_trans hv hu))]
    exact hT

theorem first_transition {St : Type*} (T : Set (Nat × (Nat → Option St))) (a b : Nat)
    (ω : Traj St) (h : ReachedIn T a b ω) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ AchievedBy T a ω t ∧ ∀ t', t' < t → ¬ AchievedBy T a ω t' := by
  classical
  have hex : ∃ t, AchievedBy T a ω t := by
    obtain ⟨t, ha, hb, hT⟩ := h
    exact ⟨t, t, ha, le_rfl, hT⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, fun t' ht' => Nat.find_min hex ht'⟩
  · obtain ⟨u, ha, hu, _⟩ := Nat.find_spec hex
    omega
  · obtain ⟨t, ha, hb, hT⟩ := h
    have := Nat.find_min' hex ⟨t, ha, le_rfl, hT⟩
    omega

def stateTarget {St : Type*} (a b : Nat) (hab : a ≤ b) (φ : St → Prop) : Content St where
  a := a
  b := b
  hab := hab
  cond := fun ω => φ (ω b)
  upToEnd := by
    intro ω ω' h
    simp only [h b le_rfl]

def maintain {St : Type*} (a b : Nat) (hab : a ≤ b) (φ : St → Prop) : Content St where
  a := a
  b := b
  hab := hab
  cond := fun ω => ∀ t, a ≤ t → t ≤ b → φ (ω t)
  upToEnd := by
    intro ω ω' h
    constructor
    · intro hφ t ha hb
      rw [← h t hb]
      exact hφ t ha hb
    · intro hφ t ha hb
      rw [h t hb]
      exact hφ t ha hb

def byDeadline {St : Type*} (a b : Nat) (hab : a ≤ b) (φ : St → Prop) : Content St where
  a := a
  b := b
  hab := hab
  cond := fun ω => ∃ t, a ≤ t ∧ t ≤ b ∧ φ (ω t)
  upToEnd := by
    intro ω ω' h
    constructor
    · rintro ⟨t, ha, hb, hφ⟩
      exact ⟨t, ha, hb, by rw [← h t hb]; exact hφ⟩
    · rintro ⟨t, ha, hb, hφ⟩
      exact ⟨t, ha, hb, by rw [h t hb]; exact hφ⟩

def untilC {St : Type*} (a b : Nat) (hab : a ≤ b) (φ ψ : St → Prop) : Content St where
  a := a
  b := b
  hab := hab
  cond := fun ω => ∃ t, a ≤ t ∧ t ≤ b ∧ ψ (ω t) ∧ ∀ u, a ≤ u → u < t → φ (ω u)
  upToEnd := by
    intro ω ω' h
    constructor
    · rintro ⟨t, ha, hb, hψ, hφ⟩
      refine ⟨t, ha, hb, by rw [← h t hb]; exact hψ, fun u hu hut => ?_⟩
      rw [← h u (by omega)]
      exact hφ u hu hut
    · rintro ⟨t, ha, hb, hψ, hφ⟩
      refine ⟨t, ha, hb, by rw [h t hb]; exact hψ, fun u hu hut => ?_⟩
      rw [h u (by omega)]
      exact hφ u hu hut

def ifThen {St : Type*} (a b : Nat) (hab : a ≤ b) (trig resp : St → Prop) : Content St where
  a := a
  b := b
  hab := hab
  cond := fun ω => (∃ t, a ≤ t ∧ t ≤ b ∧ trig (ω t)) → ∃ t, a ≤ t ∧ t ≤ b ∧ resp (ω t)
  upToEnd := by
    intro ω ω' h
    have key : ∀ (θ : St → Prop), (∃ t, a ≤ t ∧ t ≤ b ∧ θ (ω t)) ↔
        (∃ t, a ≤ t ∧ t ≤ b ∧ θ (ω' t)) := by
      intro θ
      constructor
      · rintro ⟨t, ha, hb, hθ⟩
        exact ⟨t, ha, hb, by rw [← h t hb]; exact hθ⟩
      · rintro ⟨t, ha, hb, hθ⟩
        exact ⟨t, ha, hb, by rw [h t hb]; exact hθ⟩
    simp only [key trig, key resp]

/-- Periodic: `k` periods of length `p + 1` from `a`; period `i` is a deadline
sub-purpose on its own window. -/
def periodicFamily {St : Type*} (a p k : Nat) (φ : St → Prop) : Fin k → Content St :=
  fun i => byDeadline (a + i.1 * (p + 1)) (a + i.1 * (p + 1) + p) (by omega) φ

/-- A physical state that only has to appear once in the window: the
untimed target is reached iff the state appears at some time in [a, b]. -/
theorem physTarget_reached_iff {St : Type*} (a b : Nat) (hab : a ≤ b) (φ : St → Prop)
    (ω : Traj St) :
    ReachedIn (physTarget φ) a b ω ↔ (byDeadline a b hab φ).cond ω := by
  show (∃ t, a ≤ t ∧ t ≤ b ∧ histState ω t ∈ physTarget φ) ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ φ (ω t)
  simp only [physTarget_iff]

/-- Once the state has appeared, the target stays achieved, whatever states
follow. -/
theorem physTarget_stays {St : Type*} (φ : St → Prop) (a : Nat) (ω : Traj St) {t t' : Nat}
    (ha : a ≤ t) (hφ : φ (ω t)) (htt : t ≤ t') : AchievedBy (physTarget φ) a ω t' :=
  ⟨t, ha, htt, (physTarget_iff φ ω t).mpr hφ⟩

/-- A state can return while the history differs: the maintenance content
separates two histories with the same state at the window's end. -/
theorem return_separates :
    (maintain 0 2 (by norm_num) (fun s : Nat => s = 0)).cond (fun _ => 0) ∧
      ¬ (maintain 0 2 (by norm_num) (fun s : Nat => s = 0)).cond
        (fun t => if t = 1 then 1 else 0) := by
  constructor
  · intro t _ _
    rfl
  · intro h
    have h1 := h 1 (by norm_num) (by norm_num)
    simp at h1

/-! ## 37. Higher-order representation and communication

Several agents `Ag`. Agent `j` represents options `rep j` and evaluates them
by `score j` (its represented evaluation function). Agent `i` represents
agent `j`'s representation: `modelRep i j`, `model i j` (higher-order
representation).

* Prediction: if `i`'s model of `j` is correct and `j`'s rule is dominated by
  its evaluation (T-DOM), then `j`'s rule is dominated in `i`'s model of `j`:
  `i` can predict `j`'s choices (`SocialRep.predicts`).
* Coordination: with a unique optimum in each situation, every dominated rule
  picks it (`RootProblem.dominates_unique`), so two agents sharing one
  evaluation and one representation choose alike (`RootProblem.coordinate`).
* Communication is an interaction that changes the receiver's
  representation. What can be wrong is an estimate, not an evaluation
  function: an evaluation function ranks, and a different one is a different
  purpose (L-FEQ). A receiver holding P* that adopts wrong estimates of
  expected M chooses by them. In its own representation its opportunity loss
  is 0; the loss is a factual shortfall, and it equals minus the reality
  deviation of the chosen means (`adopting_wrong_estimates`, §32). So
  communication is not beneficial as such. -/

structure SocialRep (Ag Sit : Type*) (Means : Type*) where
  rep : Ag → Sit → Means → Prop
  score : Ag → Sit → Means → ℚ
  modelRep : Ag → Ag → Sit → Means → Prop
  model : Ag → Ag → Sit → Means → ℚ

/-- Agent `j`'s own decision problem. -/
def SocialRep.problemOf {Ag Sit : Type*} (S : SocialRep Ag Sit Means) (j : Ag) :
    RootProblem Sit Means :=
  ⟨S.rep j, S.score j⟩

/-- Agent `i`'s representation of agent `j`'s decision problem. -/
def SocialRep.modelOf {Ag Sit : Type*} (S : SocialRep Ag Sit Means) (i j : Ag) :
    RootProblem Sit Means :=
  ⟨S.modelRep i j, S.model i j⟩

theorem SocialRep.predicts {Ag Sit : Type*} (S : SocialRep Ag Sit Means) (i j : Ag)
    (π : Sit → Means) (hrep : S.modelRep i j = S.rep j) (hscore : S.model i j = S.score j)
    (hdom : (S.problemOf j).Dominates π) : (S.modelOf i j).Dominates π := by
  have e : S.modelOf i j = S.problemOf j := by
    unfold SocialRep.modelOf SocialRep.problemOf
    rw [hrep, hscore]
  rw [e]
  exact hdom

theorem RootProblem.dominates_unique {Sit : Type*} (P : RootProblem Sit Means)
    (o : Sit → Means) (hor : ∀ s, P.rep s (o s))
    (huniq : ∀ s m, P.rep s m → m ≠ o s → P.score s m < P.score s (o s))
    (π : Sit → Means) (h : P.Dominates π) : ∀ s, π s = o s := by
  intro s
  have hg : P.GovernedAt π s := h s
  unfold RootProblem.GovernedAt at hg
  obtain ⟨hr, hn⟩ := hg
  by_contra hne
  exact hn ⟨o s, hor s, huniq s (π s) hr hne⟩

theorem RootProblem.coordinate {Sit : Type*} (P : RootProblem Sit Means)
    (o : Sit → Means) (hor : ∀ s, P.rep s (o s))
    (huniq : ∀ s m, P.rep s m → m ≠ o s → P.score s m < P.score s (o s))
    (π π' : Sit → Means) (h : P.Dominates π) (h' : P.Dominates π') : ∀ s, π s = π' s :=
  fun s => (P.dominates_unique o hor huniq π h s).trans
    (P.dominates_unique o hor huniq π' h' s).symm

/-- In fact the richer route `true` yields more M (`mRoad`, the factual M);
the transmitted estimates rank `false` higher (`ownRoad`, read here as wrong
estimates of expected M). A receiver governed by them picks `false`; its
opportunity loss in its own representation is 0, and its factual shortfall
is 1, all of it reality deviation of the chosen means. -/
theorem adopting_wrong_estimates (π : Unit → Bool) (h : ownRoad.Dominates π) :
    π () = false ∧ ownRoad.oppLoss () false (π ()) = 0 ∧
      mRoad.score () true - mRoad.score () (π ()) = 1 ∧
      mRoad.score () true - mRoad.score () (π ()) =
        - realityDeviation (mRoad.score () (π ())) (ownRoad.score () (π ())) := by
  have hπ := ownRoad.dominates_unique (fun _ => false) (fun _ => trivial)
    (by
      intro s m _ hm
      cases m
      · exact absurd rfl hm
      · norm_num [ownRoad])
    π h ()
  have hπ' : π () = false := hπ
  refine ⟨hπ', ?_, ?_, ?_⟩ <;> rw [hπ'] <;>
    norm_num [RootProblem.oppLoss, realityDeviation, ownRoad, mRoad]

/-! ## 38. Operations on purposes

With targets as sets of history-states (§36), operations on purposes are
operations on target sets.

* More specific: a smaller target set (`MoreSpecific`); a preorder
  (`MoreSpecific.refl`, `MoreSpecific.trans`). Achieving a more specific
  purpose achieves the more general one (`refine_reached`).
* Either one: the union (`union_reached_iff`).
* Both: reaching the intersection gives both (`inter_reached_both`), but not
  conversely, since the two may be reached at different times
  (`both_not_inter`). "Both by `b`" is a condition (`bothBy`), hence by §36
  itself a target set.
* Jointly sufficient family: sub-targets whose joint achievement logically
  achieves the root (`JointlySufficient`). This is a refinement relation
  (logical inclusion), not a means–end decomposition: decomposing a root into
  means is causal (the sub-purposes bring the root about), which needs the
  causal model of means, not set inclusion.
* Refinement and generalization change what counts as achieved (target
  sets, fact layer). Merging identifies purposes that rank all prospects alike
  (L-FEQ, §24): it changes no choice and lives in the evaluation layer. -/

/-- A target: a set of history-states. -/
abbrev HTarget (St : Type*) := Set (Nat × (Nat → Option St))

def MoreSpecific {St : Type*} (T' T : HTarget St) : Prop := T' ⊆ T

theorem MoreSpecific.refl {St : Type*} (T : HTarget St) : MoreSpecific T T :=
  fun _ hx => hx

theorem MoreSpecific.trans {St : Type*} {T₁ T₂ T₃ : HTarget St}
    (h₁ : MoreSpecific T₁ T₂) (h₂ : MoreSpecific T₂ T₃) : MoreSpecific T₁ T₃ :=
  fun _ hx => h₂ (h₁ hx)

theorem refine_reached {St : Type*} {T' T : HTarget St} {a b : Nat} {ω : Traj St}
    (h : MoreSpecific T' T) (hr : ReachedIn T' a b ω) : ReachedIn T a b ω := by
  obtain ⟨t, ha, hb, hT⟩ := hr
  exact ⟨t, ha, hb, h hT⟩

theorem union_reached_iff {St : Type*} (T₁ T₂ : HTarget St) (a b : Nat) (ω : Traj St) :
    ReachedIn (T₁ ∪ T₂) a b ω ↔ ReachedIn T₁ a b ω ∨ ReachedIn T₂ a b ω := by
  constructor
  · rintro ⟨t, ha, hb, hT | hT⟩
    · exact Or.inl ⟨t, ha, hb, hT⟩
    · exact Or.inr ⟨t, ha, hb, hT⟩
  · rintro (⟨t, ha, hb, hT⟩ | ⟨t, ha, hb, hT⟩)
    · exact ⟨t, ha, hb, Or.inl hT⟩
    · exact ⟨t, ha, hb, Or.inr hT⟩

theorem inter_reached_both {St : Type*} {T₁ T₂ : HTarget St} {a b : Nat} {ω : Traj St}
    (hr : ReachedIn (T₁ ∩ T₂) a b ω) : ReachedIn T₁ a b ω ∧ ReachedIn T₂ a b ω :=
  ⟨refine_reached (fun _ hx => hx.1) hr, refine_reached (fun _ hx => hx.2) hr⟩

/-- Both purposes achieved by `b`, each at its own time. -/
def bothBy {St : Type*} (T₁ T₂ : HTarget St) (a b : Nat) (ω : Traj St) : Prop :=
  ReachedIn T₁ a b ω ∧ ReachedIn T₂ a b ω

/-- `false` at time 0, `true` at time 1. -/
def flipTraj : Traj Bool := fun t => decide (t = 1)

theorem both_not_inter :
    bothBy (physTarget (· = false)) (physTarget (· = true)) 0 1 flipTraj ∧
      ¬ ReachedIn (physTarget (· = false) ∩ physTarget (· = true)) 0 1 flipTraj := by
  refine ⟨⟨⟨0, le_rfl, by norm_num, (physTarget_iff _ flipTraj 0).mpr (by simp [flipTraj])⟩,
    ⟨1, by norm_num, le_rfl, (physTarget_iff _ flipTraj 1).mpr (by simp [flipTraj])⟩⟩, ?_⟩
  rintro ⟨t, _, _, h₁, h₂⟩
  have e₁ : flipTraj t = false := (physTarget_iff (· = false) flipTraj t).mp h₁
  have e₂ : flipTraj t = true := (physTarget_iff (· = true) flipTraj t).mp h₂
  exact Bool.false_ne_true (e₁.symm.trans e₂)

/-- Achieving all of `subs` on [a, b] achieves `root`. -/
def JointlySufficient {St : Type*} {k : Nat} (subs : Fin k → HTarget St) (root : HTarget St)
    (a b : Nat) : Prop :=
  ∀ ω, (∀ i, ReachedIn (subs i) a b ω) → ReachedIn root a b ω

theorem JointlySufficient.achieves {St : Type*} {k : Nat} {subs : Fin k → HTarget St}
    {root : HTarget St} {a b : Nat} (h : JointlySufficient subs root a b) (ω : Traj St)
    (hs : ∀ i, ReachedIn (subs i) a b ω) : ReachedIn root a b ω :=
  h ω hs

end ATI.Reconstruction.T19Chain
