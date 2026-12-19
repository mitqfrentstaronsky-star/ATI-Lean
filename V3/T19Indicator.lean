import V3.T19WindowCoordinate

/-!
Finite rational L-MC. The operator works on a fixed table of cases.
Only additivity of quantities and the indicator readings are required.
The operator need not be supplied with a scalar-action or monotonicity law.
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.Indicator
open Coupling
noncomputable section
variable {Y : Type} {n : Nat}

abbrev VectorQ (n : Nat) := Fin n → Rat
def unitAt (i : Fin n) : VectorQ n := fun j => if j = i then 1 else 0
def put (x : Rat) (v : VectorQ n) : VectorQ (n+1) := Fin.cases x v

structure Rule (xs : Coupling.Rows Y) where
  run : VectorQ xs.length → Rat
  add : ∀ f g, run (fun i => f i + g i) = run f + run g
  indicator : ∀ i, run (unitAt i) = (xs.get i).2

theorem scale {g : Rat → Rat} (a : ∀ x y, g (x+y) = g x + g y) (t : Rat) :
    g t = g 1 * t := by
  have eq : EqualSteps.EqualStep g := by
    intro x h
    rw [a (x+h) h,a x h]
    grind only
  have h := a 0 0
  rw [Rat.add_zero] at h
  have z : g 0 = 0 := by grind only
  rw [EqualSteps.affine eq t,z,Rat.zero_add]
  grind

theorem origin {xs : Coupling.Rows Y} (F : Rule xs) :
    F.run (fun _ => 0) = 0 := by
  have h := F.add (fun _ => 0) (fun _ => 0)
  simp only [Rat.add_zero] at h
  grind only

theorem put_add (s t : Rat) (f g : VectorQ n) :
    put (s+t) (fun i => f i + g i) = fun j => put s f j + put t g j := by
  funext j
  cases j using Fin.cases <;> rfl

variable {z : Y × Rat} {xs : Coupling.Rows Y}

def tail (F : Rule (z::xs)) : Rule xs where
  run v := F.run (put 0 v)
  add f g := by
    have e := put_add 0 0 f g
    rw [Rat.zero_add] at e
    rw [e,← F.add]
    rfl
  indicator i := by
    have e : put 0 (unitAt i) = unitAt i.succ := by
      funext j
      cases j using Fin.cases <;> simp [put,unitAt] <;> exact (Fin.succ_ne_zero i).symm
    rw [e,F.indicator]
    rfl

theorem head_value (F : Rule (z::xs)) (s : Rat) :
    F.run (put s (fun _ : Fin xs.length => 0)) = z.2*s := by
  let g := fun x => F.run (put x (fun _ : Fin xs.length => 0))
  have a (x y : Rat) : g (x+y) = g x + g y := by
    have e := put_add x y (fun _ : Fin xs.length => 0) (fun _ => 0)
    simp only [Rat.zero_add] at e
    unfold g
    rw [e,← F.add]
    rfl
  have one : g 1 = z.2 := by
    have e : put 1 (fun _ : Fin xs.length => 0) = unitAt 0 := by
      funext j
      cases j using Fin.cases <;> simp [put,unitAt] <;> exact Fin.succ_ne_zero _
    unfold g
    rw [e,F.indicator]
    rfl
  exact (scale a s).trans (congrArg (fun t => t*s) one)

def sample (xs : Coupling.Rows Y) (f : Y → Rat) : VectorQ xs.length :=
  fun i => f (xs.get i).1

theorem unique (xs : Coupling.Rows Y) (F : Rule xs) (f : Y → Rat) :
    F.run (sample xs f) = Coupling.E xs f := by
  induction xs with
  | nil =>
    rw [show sample ([] : Coupling.Rows Y) f = fun _ => 0 by
          funext i; exact Fin.elim0 i]
    exact origin F
  | cons z xs ih =>
    have e : sample (z::xs) f = fun j =>
        put (f z.1) (fun _ : Fin xs.length => 0) j + put 0 (sample xs f) j := by
      funext j
      cases j using Fin.cases <;> simp [sample,put,Rat.add_zero,Rat.zero_add]
    rw [e]
    refine (F.add (put (f z.1) (fun _ => 0)) (put 0 (sample xs f))).trans ?_
    rw [head_value]
    change _ + (tail F).run (sample xs f) = _
    rw [ih (tail F)]
    rfl

/-- Construct an instrument to witness consistency of the two local laws. -/
def standard : (xs : Coupling.Rows Y) → Rule xs
  | [] => ⟨fun _ => 0,fun _ _ => (Rat.zero_add _).symm,fun i => Fin.elim0 i⟩
  | z::xs =>
    let G := standard xs
    { run := fun v => z.2 * v 0 + G.run (fun i => v i.succ)
      add := by
        intro f g
        rw [G.add (fun i => f i.succ) (fun i => g i.succ)]
        grind
      indicator := by
        intro i
        cases i using Fin.cases with
        | zero =>
          have e : (fun j : Fin xs.length => unitAt 0 j.succ) = fun _ => 0 := by
            funext j; simp [unitAt] <;> exact Fin.succ_ne_zero j
          rw [e,origin G]
          simp [unitAt,Rat.add_zero]
        | succ i =>
          have e : (fun j : Fin xs.length => unitAt i.succ j.succ) = unitAt i := by
            funext j; simp [unitAt] <;> omega
          rw [e,G.indicator]
          have ne : (0 : Fin (xs.length+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
          simp [unitAt,ne,Rat.mul_zero,Rat.zero_add] }

end
end ATI.Reconstruction.HistoricalReversal.Process.Indicator
