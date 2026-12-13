import ATI.PaperI.ReaderIntegrated

/-!
T-DEG and T-INEQ for finite event rounds. An active neighbor names one actual
boundary event; the activation list is a sublist of the distinct neighbor
list, so an edge fires at most once in that round. Bounds concern boundary M,
not a general comparison of systems' realized growth.
-/
namespace ATI.PaperI.NetworkRounds

open ATI.Interaction ATI.Magnitude ATI.PaperI.ReaderIntegrated

variable {System Event : Type}

structure ActivationRound (G : FiniteGraph System)
    (F : Frame System Event) (a : System) where
  active : List System
  neighbors_nodup : (G.neighbors a).Nodup
  once_per_edge : active.Sublist (G.neighbors a)
  eventOf : System → Event
  source : ∀ b, b ∈ active → F.source (eventOf b) = a
  target : ∀ b, b ∈ active → F.target (eventOf b) = b
  weight : Event → Nat
  maximum : Nat
  bounded : ∀ b, b ∈ active → weight (eventOf b) ≤ maximum
  positive : ∀ b, b ∈ active → 0 < weight (eventOf b)

def degree (G : FiniteGraph System) (a : System) : Nat :=
  (G.neighbors a).length

def increment {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (R : ActivationRound G F a) : Nat :=
  total ATI.Models.natCarrier R.weight (R.active.map R.eventOf)

theorem active_neighbors_nodup
    {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (R : ActivationRound G F a) : R.active.Nodup :=
  R.once_per_edge.nodup R.neighbors_nodup

theorem T_DEG_round_bound
    {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (R : ActivationRound G F a) :
    increment R ≤ degree G a * R.maximum := by
  have hweight : ∀ w, w ∈ R.active.map (fun b => R.weight (R.eventOf b)) →
      w ≤ R.maximum := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨b, hb, rfl⟩
    exact R.bounded b hb
  have hs := finite_round_growth_bound
    (R.active.map (fun b => R.weight (R.eventOf b))) R.maximum hweight
  rw [List.length_map] at hs
  have hlength : R.active.length ≤ (G.neighbors a).length :=
    R.once_per_edge.length_le
  have hdegree : R.active.length * R.maximum ≤
      (G.neighbors a).length * R.maximum :=
    Nat.mul_le_mul_right R.maximum hlength
  rw [total_map] at hs
  change total ATI.Models.natCarrier
    (fun b => R.weight (R.eventOf b)) R.active ≤
      R.active.length * R.maximum at hs
  unfold increment degree
  rw [total_map]
  exact Nat.le_trans hs hdegree

/-- The equality case of T-DEG. Every incident edge fires in this round and
    every occurrence has the same magnitude. -/
theorem T_DEG_full_uniform_round_exact
    {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (R : ActivationRound G F a) (c : Nat)
    (full : R.active = G.neighbors a)
    (uniform : ∀ b, b ∈ R.active → R.weight (R.eventOf b) = c) :
    increment R = degree G a * c := by
  have sum_uniform : ∀ xs : List System,
      (∀ b, b ∈ xs → R.weight (R.eventOf b) = c) →
      total ATI.Models.natCarrier
        (fun b => R.weight (R.eventOf b)) xs = xs.length * c := by
    intro xs
    induction xs with
    | nil =>
        intro _
        simp [total, ATI.Models.natCarrier]
    | cons b bs ih =>
        intro h
        have hb : R.weight (R.eventOf b) = c := h b List.mem_cons_self
        have hbs : ∀ x, x ∈ bs → R.weight (R.eventOf x) = c := by
          intro x hx
          exact h x (List.mem_cons_of_mem b hx)
        change R.weight (R.eventOf b) +
          total ATI.Models.natCarrier
            (fun x => R.weight (R.eventOf x)) bs =
          (bs.length + 1) * c
        rw [hb, ih hbs, Nat.add_mul]
        omega
  unfold increment degree
  rw [total_map, sum_uniform R.active uniform, full]

/-- T-DEG.1 compares attainable growth only when both sets of incident
    edges can fire together at the same positive event magnitude. -/
theorem T_DEG_uniform_achievable_degree_order
    {G : FiniteGraph System} {F : Frame System Event} {a b : System}
    (A : ActivationRound G F a) (B : ActivationRound G F b)
    (c : Nat) (positive : 0 < c)
    (fullA : A.active = G.neighbors a)
    (fullB : B.active = G.neighbors b)
    (uniformA : ∀ x, x ∈ A.active → A.weight (A.eventOf x) = c)
    (uniformB : ∀ x, x ∈ B.active → B.weight (B.eventOf x) = c)
    (degree_lt : degree G a < degree G b) :
    increment A < increment B := by
  rw [T_DEG_full_uniform_round_exact A c fullA uniformA,
    T_DEG_full_uniform_round_exact B c fullB uniformB]
  exact Nat.mul_lt_mul_of_pos_right degree_lt positive

def roundsGrowth {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (rounds : List (ActivationRound G F a)) : Nat :=
  total ATI.Models.natCarrier increment rounds

def roundsMaximum {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (rounds : List (ActivationRound G F a)) : Nat :=
  total ATI.Models.natCarrier ActivationRound.maximum rounds

theorem T_INEQ_finite_rounds
    {G : FiniteGraph System} {F : Frame System Event} {a : System}
    (rounds : List (ActivationRound G F a)) :
    roundsGrowth rounds ≤ degree G a * roundsMaximum rounds := by
  induction rounds with
  | nil => simp [roundsGrowth, roundsMaximum, total, ATI.Models.natCarrier]
  | cons round rest ih =>
      have hround := T_DEG_round_bound round
      change increment round + roundsGrowth rest ≤
        degree G a * (round.maximum + roundsMaximum rest)
      rw [Nat.mul_add]
      exact Nat.add_le_add hround ih

/-! Audit of the general-network sentence following T29. The graph is
connected: 0 has three neighbors, while 3 has two. In one globally possible
round only the 3--4 event occurs, so the higher-degree vertex gains zero. -/
namespace T29Counterexample

abbrev Node := Fin 9
abbrev Occurrence := Fin 4

def source (e : Occurrence) : Node :=
  if e = 3 then 3 else 0

def target (e : Occurrence) : Node :=
  if e = 0 then 1 else if e = 1 then 2 else if e = 2 then 3 else 4

def composite (e : Occurrence) : Node :=
  if e = 0 then 5 else if e = 1 then 6 else if e = 2 then 7 else 8

def properPart (x y : Node) : Prop :=
  (x = 0 ∧ y = 5) ∨ (x = 1 ∧ y = 5) ∨
  (x = 0 ∧ y = 6) ∨ (x = 2 ∧ y = 6) ∨
  (x = 0 ∧ y = 7) ∨ (x = 3 ∧ y = 7) ∨
  (x = 3 ∧ y = 8) ∨ (x = 4 ∧ y = 8)

instance (x y : Node) : Decidable (properPart x y) := by
  unfold properPart
  infer_instance

def frame : Frame Node Occurrence where
  source := source
  target := target
  properPart := properPart
  properPart_irrefl := by decide
  composite := composite
  sourcePart := by decide
  targetPart := by decide
  distinct := by decide
  noForwardNesting := by decide
  noBackwardNesting := by decide
  noCommonPart := by decide

def graph : FiniteGraph Node where
  vertices := [0, 1, 2, 3, 4]
  neighbors v :=
    if v = 0 then [1, 2, 3]
    else if v = 1 then [0]
    else if v = 2 then [0]
    else if v = 3 then [0, 4]
    else if v = 4 then [3]
    else []
  neighbor_mem := by decide
  symmetric := by decide
  loopless := by decide

theorem graph_connected_from_zero (v : Node) (hv : v ∈ graph.vertices) :
    ReaderIntegrated.Reachable graph 0 v := by
  have choices : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
    simpa [graph] using hv
  rcases choices with h | h | h | h | h
  · subst v
    exact ⟨ReaderIntegrated.Walk.refl⟩
  · subst v
    exact ⟨ReaderIntegrated.Walk.step ReaderIntegrated.Walk.refl (by decide)⟩
  · subst v
    exact ⟨ReaderIntegrated.Walk.step ReaderIntegrated.Walk.refl (by decide)⟩
  · subst v
    exact ⟨ReaderIntegrated.Walk.step ReaderIntegrated.Walk.refl (by decide)⟩
  · subst v
    exact ⟨ReaderIntegrated.Walk.step (middle := 3) (endpoint := 4)
      (ReaderIntegrated.Walk.step (middle := 0) (endpoint := 3)
        ReaderIntegrated.Walk.refl (by decide))
      (by decide)⟩

def highRound : ActivationRound graph frame 0 where
  active := []
  neighbors_nodup := by decide
  once_per_edge := by decide
  eventOf := fun _ => 0
  source := by decide
  target := by decide
  weight := fun _ => 1
  maximum := 1
  bounded := by decide
  positive := by decide

def lowRound : ActivationRound graph frame 3 where
  active := [4]
  neighbors_nodup := by decide
  once_per_edge := by decide
  eventOf := fun _ => 3
  source := by decide
  target := by decide
  weight := fun _ => 1
  maximum := 1
  bounded := by decide
  positive := by decide

theorem connected_graph_higher_degree_lower_actual_growth :
    degree graph 3 < degree graph 0 ∧
      increment highRound < increment lowRound := by
  decide

end T29Counterexample

end ATI.PaperI.NetworkRounds
