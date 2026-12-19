import V3.T19WindowDecision
namespace ATI.Reconstruction.HistoricalReversal.Process.Subdivision
open ATI.PStarWindow
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open ZeroDecision ProjectedSpan
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}
variable (R : RootReadout S G I P E) (x : S) (r : PreviewRound S E B X Act) (w : Window Act)

/-!
A local alternative to assuming a linear extension. All checks are at
finitely many rational subdivisions of the given arguments. A subdivision
of a displayed number is not a partition of the physical occurrence list.
-/
abbrev Table := T19Closure.Rows
abbrev Reader := Table → Rat

/-- Each extra copy of this piece is accounted for by addition. -/
def Copies (f : Rat → Rat) (u : Rat) (n : Nat) :=
  f 0 = 0 ∧ ∀ j : Nat, j < n → f (u*j+u) = f (u*j) + f u

theorem repeated {f : Rat → Rat} {u : Rat} {n : Nat} (h : Copies f u n) :
    f (u*n) = f u * n := by
  induction n with
  | zero => change f (u*0) = f u * 0; rw [Rat.mul_zero,Rat.mul_zero,h.1]
  | succ n ih =>
    have h' : Copies f u n := ⟨h.1,fun j hj => h.2 j (by omega)⟩
    have e : ((n+1 : Nat) : Rat) = n+1 := by rw [Rat.natCast_add]; rfl
    rw [e,Rat.mul_add,Rat.mul_one,h.2 n (by omega),ih h']
    grind

def Shared (f : Rat → Rat) (x d : Rat) :=
  ∃ (u : Rat) (n k : Nat), x = u*n ∧ d = u*k ∧ Copies f u n ∧ Copies f u k

theorem cross {f : Rat → Rat} {x d : Rat} (h : Shared f x d) :
    f x * d = f d * x := by
  obtain ⟨u,n,k,rfl,rfl,hn,hk⟩ := h
  rw [repeated hn,repeated hk]
  grind

theorem cancel {x y d : Rat} (h : x*d = y*d) (ne : d ≠ 0) : x = y := by
  have e : (x-y)*d = 0 := by grind
  have := (Rat.mul_eq_zero.mp e).resolve_right ne
  grind only

/-- The needed common pieces exist for any nonnegative rational reading
    and any positive reference. Neither argument need occur in the other history. -/
theorem pieces {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) :
    ∃ (u : Rat) (n k : Nat), x = u*n ∧ d = u*k := by
  let q := x/d
  have nd : d ≠ 0 := by grind only
  have eq : q*d = x := Rat.div_mul_cancel nd
  have hq : 0 ≤ q := by
    apply Classical.byContradiction
    intro no
    have h := Rat.mul_lt_mul_of_pos_right (show q < 0 by grind only) hd
    rw [eq,Rat.zero_mul] at h
    grind only
  have nz : (q.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp q.den_nz
  have e := Rat.num_divInt_den q
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  have prod : q*q.den = (q.num : Rat) :=
    (congrArg (fun v : Rat => v * q.den) e.symm).trans (Rat.div_mul_cancel nz)
  have su : (d/q.den)*q.den = d := Rat.div_mul_cancel nz
  refine ⟨d/q.den,q.num.toNat,q.den,?_,su.symm⟩
  rw [← Rat.intCast_natCast q.num.toNat,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq),← prod]
  grind

theorem shared_add {f : Rat → Rat} (a : ∀ s t, f (s+t) = f s + f t)
    {x d : Rat} (hx : 0 ≤ x) (hd : 0 < d) : Shared f x d := by
  obtain ⟨u,n,k,en,ek⟩ := pieces hx hd
  have h := a 0 0
  rw [Rat.zero_add] at h
  have z : f 0 = 0 := by grind only
  exact ⟨u,n,k,en,ek,⟨z,fun _ _ => a _ _⟩,⟨z,fun _ _ => a _ _⟩⟩

/-- On this input only: separate rows, split the amount in a single row,
    and split the probability of the reference amount. No ordering test. -/
def Check (V : Reader) (d : Rat) : Table → Prop
  | [] => V [] = 0
  | (p,x)::xs =>
    V ((p,x)::xs) = V [(p,x)] + V xs ∧
    Shared (fun z => V [(p,z)]) x d ∧
    Shared (fun t => V [(t,d)]) p 1 ∧ Check V d xs

theorem cell {V : Reader} {d p x : Rat} (nd : d ≠ 0)
    (anchor : V [(1,d)] = d)
    (a : Shared (fun z => V [(p,z)]) x d)
    (b : Shared (fun t => V [(t,d)]) p 1) :
    V [(p,x)] = p*x := by
  have he : V [(p,d)]*1 = V [(1,d)]*p := cross b
  rw [Rat.mul_one,anchor] at he
  have hx : V [(p,x)]*d = V [(p,d)]*x := cross a
  apply cancel _ nd
  grind

theorem value {V : Reader} {d : Rat} (nd : d ≠ 0)
    (one : V [(1,d)] = d) {xs : Table} (ok : Check V d xs) :
    V xs = weighted xs := by
  induction xs with
  | nil => exact ok
  | cons z xs ih =>
    obtain ⟨p,x⟩ := z
    obtain ⟨h,a,b,t⟩ := ok
    rw [h,cell nd one a b,ih t]
    rfl

/-- Every old meter passes the local checks on nonnegative rows.
    This theorem proves existence of an implementation, not a requirement
    imposed on an arbitrary numerical purpose. -/
theorem meter_check (W : Meter) {d : Rat} (pos : 0 < d) (xs : Table)
    (nonneg : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2) : Check W.v d xs := by
  induction xs with
  | nil => exact W.empty
  | cons z xs ih =>
    obtain ⟨p,x⟩ := z
    obtain ⟨hp,hx⟩ := nonneg (p,x) List.mem_cons_self
    refine ⟨W.append [(p,x)] xs,shared_add ?_ hx pos,shared_add ?_ hp (by decide),
      ih (fun z h => nonneg z (List.mem_cons_of_mem _ h))⟩
    · intro s t
      simp only [W.scale p,W.certain]
      grind
    · intro s t
      simp only [W.scale (s+t),W.scale s,W.scale t]
      grind

def delta (a b : S) := rootRemaining R a - rootRemaining R b

/-- A single observable receiving its unit from the original joint norm.
    The calibration test is on a factual segment only. -/
def Anchor (V : Reader) (a b : S) :=
  RootAuthority.Der R (Identity.insert R a b (V [(1,delta R a b)]))

theorem anchor_iff (sane : ¬ RootAuthority.Der R (fun _ => False)) (V : Reader) (a b : S) :
    Anchor R V a b ↔ V [(1,delta R a b)] = delta R a b := by
  unfold Anchor
  rw [RootAuthority.segment R sane,Identity.balance]
  rfl

theorem anchor_exists (op : OpenCut R) (W : Meter) :
    ∃ a b, 0 < delta R a b ∧ Anchor R W.v a b := by
  obtain ⟨b,a,ab⟩ := anchor R op
  have lt := (factual_advance R b a).mp ab
  refine ⟨a,b,by unfold delta; grind only,?_⟩
  unfold Anchor
  rw [W.certain,show delta R a b = rootAccumulated R b - rootAccumulated R a from
      (Identity.balance R a b).symm]
  exact Identity.source_derives R a b

end
end ATI.Reconstruction.HistoricalReversal.Process.Subdivision
