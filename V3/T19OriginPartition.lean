import V3.T19FourScore

/-!
# 同一已知总量的分账
独立于递归、L-MC、D7 和误差检验。列是同一物理量的记账部分，
行是一个等权的认识格。固定一行即为一次实现。没有把互斥的行同时当真。
-/
namespace ATI.FourScore.Partition

def sumN : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => f 0 + sumN n (fun i => f (i+1))

/-- 行内合计始终为 T，每一列的质量表均为 P。只读取左上角 n × n 区域。 -/
def Sheet (n : Nat) (T : Rat) (P : Profile) : Prop :=
  ∃ m : Nat → Nat → Rat,
    (∀ i j, i < n → j < n → 0 ≤ m i j) ∧
    (∀ i, i < n → sumN n (m i) = T) ∧
    (∀ j, j < n → ∀ z, sumN n (fun i => atom (m i j) z) = (n : Rat)*P z)

/-- 对同一笔确定总量，单独重分各栏不能产生所有栏都严格变好的结果。
只检验两种分账各自的所有列同分布的情况。不规定各栏评分之和。 -/
def NoGain (V : Reader) : Prop :=
  ∀ n T P R, 0 < n → Sheet n T P → Sheet n T R → ¬ V.run P < V.run R

private theorem cast_succ (n : Nat) : ((n+1 : Nat) : Rat) = n+1 := by
  rw [Rat.natCast_add]
  rfl

private theorem cast_prod (m n : Nat) : ((m*n : Nat) : Rat) = (m:Rat)*n := by
  induction n with
  | zero => rw [Nat.mul_zero]; change (0:Rat) = (m:Rat)*0; grind
  | succ n ih =>
    rw [Nat.mul_succ,Rat.natCast_add,ih,cast_succ n]
    grind

private theorem const_sum (n : Nat) (a : Rat) :
    sumN n (fun _ => a) = (n:Rat)*a := by
  induction n with
  | zero => change (0:Rat) = 0*a; grind
  | succ n ih => rw [sumN,ih,cast_succ]; grind

theorem level (n : Nat) (a : Rat) (ha : 0 ≤ a) : Sheet n ((n:Rat)*a) (atom a) := by
  refine ⟨fun _ _ => a,fun _ _ _ _ => ha,fun _ _ => const_sum n a,?_⟩
  exact fun _ _ z => const_sum n (atom a z)

private theorem sum_ext {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [sumN,sumN,h 0 (by omega)]
    exact congrArg (fun x => g 0 + x) (ih (f := fun i => f (i+1))
      (g := fun i => g (i+1)) (fun i hi => h (i+1) (by omega)))

private theorem slide (n : Nat) (f : Nat → Rat) :
    f 0 + sumN n (fun i => f (i+1)) = sumN n f + f n := by
  induction n generalizing f with
  | zero => rw [sumN,sumN]; grind only
  | succ n ih =>
    have step := ih (fun i => f (i+1))
    rw [sumN,sumN]
    grind only

private theorem cyclic (n k : Nat) (f : Nat → Rat) :
    sumN n (fun i => f ((k+i)%n)) = sumN n f := by
  induction k with
  | zero =>
    apply sum_ext
    intro i hi
    rw [Nat.zero_add,Nat.mod_eq_of_lt hi]
  | succ k ih =>
    have step := slide n (fun i => f ((k+i)%n))
    have eq : (fun i => f ((k+1+i)%n)) = fun i => f ((k+(i+1))%n) := by
      funext i
      rw [show k+1+i = k+(i+1) by omega]
    rw [eq]
    change f ((k+0)%n) + sumN n (fun i => f ((k+(i+1))%n)) =
      sumN n (fun i => f ((k+i)%n)) + f ((k+n)%n) at step
    rw [Nat.add_zero,Nat.add_mod_right,ih] at step
    grind only

private def get : List Rat → Nat → Rat
  | [], _ => 0
  | a::_, 0 => a
  | _::xs, i+1 => get xs i

private def tally (xs : List Rat) (f : Rat → Rat) := (xs.map f).sum

private theorem tally_eq (xs : List Rat) (f : Rat → Rat) :
    sumN xs.length (fun i => f (get xs i)) = tally xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumN xs.length (fun i => f (get xs i)) = f x + tally xs f
    rw [ih]

private theorem get_nn (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) (i : Nat) : 0 ≤ get xs i := by
  induction xs generalizing i with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    cases i with
    | zero => exact h x List.mem_cons_self
    | succ i => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i

private theorem repeat_count (k : Nat) (a : Rat) (xs : List Rat) (f : Rat → Rat) :
    tally (List.replicate k a ++ xs) f = (k:Rat)*f a + tally xs f := by
  induction k with
  | zero => change tally xs f = 0*f a + tally xs f; grind
  | succ k ih =>
    change f a + tally (List.replicate k a ++ xs) f =
      ((k+1 : Nat):Rat)*f a + tally xs f
    rw [ih,cast_succ]
    grind

/-- 按有理质量展开等权格。辅助倍数 m 允许头尾递归时统一分母。 -/
private theorem expand (xs : Entries) (nn : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2) :
    ∃ n : Nat, 0 < n ∧ ∀ m : Nat, ∃ ys : List Rat,
      (∀ y ∈ ys, 0 ≤ y) ∧
      (ys.length : Rat) = ((n*m : Nat) : Rat)*mass xs ∧
      tally ys id = ((n*m : Nat) : Rat)*weighted xs ∧
      ∀ z, tally ys (fun y => atom y z) = ((n*m : Nat) : Rat)*profile xs z := by
  induction xs with
  | nil =>
    refine ⟨1,by decide +kernel,fun m => ⟨[],by simp,?_,?_,?_⟩⟩
    · change (0:Rat) = _ * (0:Rat); grind
    · change (0:Rat) = _ * (0:Rat); grind
    · intro z; change (0:Rat) = _ * (0:Rat); grind
  | cons t xs ih =>
    obtain ⟨p,a⟩ := t
    have pos : 0 ≤ p ∧ 0 ≤ a := nn (p,a) List.mem_cons_self
    obtain ⟨n,hn,tail⟩ := ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
    have pden : p*(p.den:Rat) = (p.num.toNat:Rat) := by
      have nz : (p.den : Rat) ≠ 0 := mt Rat.natCast_eq_zero_iff.mp p.den_nz
      have e := Rat.num_divInt_den p
      rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
      rw [← Rat.intCast_natCast p.num.toNat,Int.toNat_of_nonneg (Rat.num_nonneg.mpr pos.1)]
      exact (congrArg (fun v : Rat => v * p.den) e.symm).trans (Rat.div_mul_cancel nz)
    refine ⟨n*p.den,Nat.mul_pos hn (Nat.pos_of_ne_zero p.den_nz),?_⟩
    intro m
    obtain ⟨ys,ok,len,tot,cnt⟩ := tail (p.den*m)
    let k := n*m*p.num.toNat
    let N := n*p.den*m
    have kd : (k:Rat) = (N:Rat)*p := by
      unfold k N
      simp only [cast_prod]
      rw [← pden]
      grind
    have assoc : n*(p.den*m) = N := (Nat.mul_assoc _ _ _).symm
    rw [assoc] at len tot cnt
    refine ⟨List.replicate k a ++ ys,?_,?_,?_,?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with l | u
      · have eq : y = a := by
          exact (List.mem_replicate.mp l).2
        rw [eq]
        exact pos.2
      · exact ok y u
    · rw [List.length_append,List.length_replicate,Rat.natCast_add,kd,len]
      change (N:Rat)*p + (N:Rat)*mass xs = (N:Rat)*(p+mass xs)
      grind
    · rw [repeat_count,kd,tot]
      change (N:Rat)*p*a + (N:Rat)*weighted xs = (N:Rat)*(p*a+weighted xs)
      grind
    · intro z
      rw [repeat_count,kd,cnt,profile_cons]
      change (N:Rat)*p*atom a z + (N:Rat)*profile xs z =
        (N:Rat)*(p*atom a z + profile xs z)
      grind

theorem rotated (xs : Entries) (good : Good xs) :
    ∃ n : Nat, 0 < n ∧ Sheet n ((n:Rat)*weighted xs) (profile xs) := by
  obtain ⟨N,pos,h⟩ := expand xs good.2
  obtain ⟨ys,nn,len,total,col⟩ := h 1
  rw [good.1,Rat.mul_one,Nat.mul_one] at len
  rw [Nat.mul_one,← len] at total col
  have ne : 0 < ys.length := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z] at len
    have q : (N:Rat) = 0 := len.symm
    exact (Nat.ne_of_gt pos) (Rat.natCast_eq_zero_iff.mp q)
  let n := ys.length
  let t := fun i j : Nat => get ys ((i+j)%n)
  refine ⟨n,ne,t,fun i j _ _ => get_nn ys nn _,?_,?_⟩
  · intro i _
    exact (cyclic n i (get ys)).trans ((tally_eq ys id).trans total)
  · intro j _ z
    have swap : (fun i => atom (t i j) z) =
        fun i => atom (get ys ((j+i)%n)) z := by
      funext i
      unfold t
      rw [Nat.add_comm i j]
    rw [swap]
    exact (cyclic n j (fun i => atom (get ys i) z)).trans
      ((tally_eq ys (fun y => atom y z)).trans (col z))

private theorem amount_nn (xs : Entries) (nn : ∀ z ∈ xs, 0 ≤ z.1 ∧ 0 ≤ z.2) :
    0 ≤ weighted xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons z xs ih =>
    have a := nn z List.mem_cons_self
    have b := Rat.mul_nonneg a.1 a.2
    have c := ih (fun t ht => nn t (List.mem_cons_of_mem _ ht))
    change 0 ≤ z.1*z.2 + weighted xs
    grind only

variable {V : Reader}

/-- 纯序结论。没有要求分数按原单位编码。 -/
theorem sure_equivalent (h : NoGain V) (xs : Entries) (good : Good xs) :
    V.run (profile xs) = V.run (atom (weighted xs)) := by
  obtain ⟨n,ne,s⟩ := rotated xs good
  have u := level n (weighted xs) (amount_nn xs good.2)
  have left := h _ _ _ _ ne s u
  have right := h _ _ _ _ ne u s
  grind only

theorem raw (h : NoGain V) (unit : ∀ a, 0 ≤ a → V.run (atom a) = a)
    (xs : Entries) (good : Good xs) : V.run (profile xs) = weighted xs :=
  (sure_equivalent h xs good).trans (unit _ (amount_nn xs good.2))

theorem ordinal (h : NoGain V) (ord : ∀ a b, 0 ≤ a → 0 ≤ b →
      (V.run (atom a) < V.run (atom b) ↔ a < b))
    {xs ys : Entries} (gx : Good xs) (gy : Good ys) :
    V.run (profile xs) < V.run (profile ys) ↔ weighted xs < weighted ys := by
  rw [sure_equivalent h xs gx,sure_equivalent h ys gy]
  exact ord _ _ (amount_nn xs gx.2) (amount_nn ys gy.2)

#print axioms rotated
#print axioms sure_equivalent
#print axioms raw
#print axioms ordinal
end ATI.FourScore.Partition
