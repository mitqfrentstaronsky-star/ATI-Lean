import ATI.Reconstruction.PredictionCut

/-!
  Direct and historical modeling frontiers.

  The existence of a frontier and its maximality are semantic data about the
  realized modeling history.  They are not inferred from arbitrary deductive
  closure.
-/
namespace ATI.Reconstruction.HistoricalFrontier

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h => subst y; exact Nat.le_max_left _ _
      | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A nonempty finite list attains its computed maximum. The empty-list
default `0` is not asserted to be a modeling event. -/
theorem listMax_mem_of_ne_nil (xs : List Nat) (hne : xs ≠ []) :
    listMax xs ∈ xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x rest ih =>
      by_cases hrest : rest = []
      · subst rest
        simp [listMax]
      · have hmem : listMax rest ∈ rest := ih hrest
        by_cases hle : x ≤ listMax rest
        · have hmax : max x (listMax rest) = listMax rest := by omega
          change max x (listMax rest) ∈ x :: rest
          rw [hmax]
          exact List.mem_cons_of_mem x hmem
        · have hge : listMax rest ≤ x := Nat.le_of_lt (Nat.lt_of_not_ge hle)
          have hmax : max x (listMax rest) = x := by omega
          change max x (listMax rest) ∈ x :: rest
          rw [hmax]
          exact List.mem_cons_self

def maxPast (direct : Nat → Nat) : Nat → Nat
  | 0 => direct 0
  | n + 1 => max (maxPast direct n) (direct (n + 1))

theorem direct_le_maxPast (direct : Nat → Nat) (t : Nat) :
    direct t ≤ maxPast direct t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
      exact Nat.le_max_right _ _

theorem maxPast_monotone (direct : Nat → Nat) {s t : Nat} (h : s ≤ t) :
    maxPast direct s ≤ maxPast direct t := by
  induction t generalizing s with
  | zero =>
      have hs : s = 0 := Nat.eq_zero_of_le_zero h
      subst s
      exact Nat.le_refl _
  | succ t ih =>
      cases Nat.eq_or_lt_of_le h with
      | inl he => subst s; exact Nat.le_refl _
      | inr hs =>
          exact Nat.le_trans (ih (Nat.le_of_lt_succ hs)) (Nat.le_max_left _ _)

structure Frame (Agent Referent : Type) where
  prediction : PredictionCut.Frame Agent Referent
  direct : Agent → Nat → Nat
  historical : Agent → Nat → Nat
  modeled_cut_le_direct : ∀ agent t k,
    PredictionCut.ModeledCut prediction agent t k → k ≤ direct agent t
  direct_le_historical : ∀ agent s t, s ≤ t → direct agent s ≤ historical agent t
  ratchet : ∀ agent s t, s ≤ t → historical agent s ≤ historical agent t

/-- A finite record supplies actual cut lists; all frontier laws are derived. -/
structure FiniteRecord (Agent Referent : Type) where
  prediction : PredictionCut.Frame Agent Referent
  cuts : Agent → Nat → List Nat
  cut_iff_member : ∀ agent t k,
    PredictionCut.ModeledCut prediction agent t k ↔ k ∈ cuts agent t

def FiniteRecord.toFrame {Agent Referent : Type}
    (R : FiniteRecord Agent Referent) : Frame Agent Referent where
  prediction := R.prediction
  direct := fun agent t => max t (listMax (R.cuts agent t))
  historical := fun agent t => maxPast (fun s => max s (listMax (R.cuts agent s))) t
  modeled_cut_le_direct := by
    intro agent t k modeled
    exact Nat.le_trans (le_listMax ((R.cut_iff_member agent t k).mp modeled))
      (Nat.le_max_right _ _)
  direct_le_historical := by
    intro agent s t h
    exact Nat.le_trans
      (direct_le_maxPast (fun u => max u (listMax (R.cuts agent u))) s)
      (maxPast_monotone (fun u => max u (listMax (R.cuts agent u))) h)
  ratchet := by
    intro agent s t h
    exact maxPast_monotone _ h

def DirectFrontier (F : Frame Agent Referent) (agent : Agent) (t : Nat) : Nat :=
  F.direct agent t

/-- The radius of a finite record is computed from its actually recorded
modeled cuts. It is not a radius supplied for an arbitrary abstract `Frame`. -/
def FiniteRecord.radius {Agent Referent : Type}
    (R : FiniteRecord Agent Referent) (agent : Agent) (t : Nat) : Nat :=
  listMax (R.cuts agent t) - t

theorem FiniteRecord.direct_eq_time_add_radius {Agent Referent : Type}
    (R : FiniteRecord Agent Referent) (agent : Agent) (t : Nat) :
    DirectFrontier R.toFrame agent t = t + R.radius agent t := by
  simp only [DirectFrontier, FiniteRecord.toFrame, FiniteRecord.radius]
  omega

def HistoricalFrontier (F : Frame Agent Referent) (agent : Agent) (t : Nat) : Nat :=
  F.historical agent t

theorem modeled_cut_le_frontier {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t k : Nat)
    (h : PredictionCut.ModeledCut F.prediction agent t k) :
    k ≤ HistoricalFrontier F agent t := by
  exact Nat.le_trans (F.modeled_cut_le_direct agent t k h)
    (F.direct_le_historical agent t t (Nat.le_refl _))

theorem modeled_cut_le_direct_frontier {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t k : Nat)
    (h : PredictionCut.ModeledCut F.prediction agent t k) :
    k ≤ DirectFrontier F agent t :=
  F.modeled_cut_le_direct agent t k h

theorem direct_frontier_le_historical_frontier {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) (t : Nat) :
    DirectFrontier F agent t ≤ HistoricalFrontier F agent t :=
  F.direct_le_historical agent t t (Nat.le_refl _)

theorem frontier_monotone {Agent Referent : Type}
    (F : Frame Agent Referent) (agent : Agent) {s t : Nat} (h : s ≤ t) :
    HistoricalFrontier F agent s ≤ HistoricalFrontier F agent t :=
  F.ratchet agent s t h

end ATI.Reconstruction.HistoricalFrontier
