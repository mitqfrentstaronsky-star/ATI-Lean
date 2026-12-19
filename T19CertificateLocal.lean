import T19Prefix

/-!
证书的精确强度。这里保留每一份证书的根、委托链和它判断的两个数。
新的校准可以换用另一对已见切口。没有断言原来的切口或事件集完全相同。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.LocalDecision
noncomputable section
variable {S G E E' A : Type}
variable (T : Tape S G E) (calls : G → G → Prop)

abbrev plain := localRead T (fun _ => 0)
def Moving := ∃ a b, T.seen a ∧ T.seen b ∧ amount T b < amount T a

inductive Path : G → Prop where
  | start (p : G) : T.root p → Path p
  | via {p q} : T.operative p → calls p q → Path q → Path p

private theorem fit {z w vA vB : Rat} (hzw : w < z) (hv : vB < vA) :
    ∃ k t : Rat, 0 < k ∧ k*z+t = vA ∧ k*w+t = vB := by
  have hd : z - w ≠ 0 := by grind only
  let k := (vA - vB) / (z - w)
  have kd : k * (z - w) = vA - vB := Rat.div_mul_cancel hd
  have kpos : 0 < k := by
    show 0 < (vA - vB) * (z - w)⁻¹
    exact Rat.mul_pos (by grind only) (Rat.inv_pos.mpr (by grind only))
  refine ⟨k, vA - k*z, kpos, by grind only, ?_⟩
  have : k*w = k*z - (vA - vB) := by rw [← kd]; grind
  grind only

private theorem calibrate (u v : Rat) (s : ∃ a, T.seen a) (enough : u ≠ v → Moving T) :
    ∃ o a b, T.seen o ∧ T.seen a ∧ T.seen b ∧
      ∃ k t : Rat, 0 < k ∧
        k * (amount T a - amount T o) + t = u ∧ k * (amount T b - amount T o) + t = v := by
  by_cases eq : u = v
  · obtain ⟨o,so⟩ := s
    exact ⟨o,o,o,so,so,so,1,u,by decide +kernel,by grind,by grind⟩
  obtain ⟨a,b,sa,sb,lt⟩ := enough eq
  by_cases pos : v < u
  · exact ⟨b,a,b,sb,sa,sb,fit (by grind only) pos⟩
  · have uv : u < v := by grind only
    obtain ⟨k,t,hk,l,r⟩ := fit
      (z := amount T a - amount T b) (w := amount T b - amount T b) (by grind only) uv
    exact ⟨b,b,a,sb,sb,sa,k,t,hk,r,l⟩

/-- 任意严格读数差都要求过去有两个不同刻度。平手只需要一个切口。 -/
theorem certificate_shape {K : Prop → Prop} {p : G} {u v : Rat} :
    Certificate T (plain T) calls K p u v ↔
      Path T calls p ∧ (∃ a, T.seen a) ∧ (u ≠ v → Moving T) ∧ K (v < u) := by
  constructor
  · intro h
    have correct := sound T (plain T) calls (local_accurate T (fun _ => 0)) h
    refine ⟨?_,?_,?_,correct⟩
    · clear correct
      induction h with
      | start root => exact .start _ root
      | delegate op e _ ih => exact .via op e ih
    · clear correct
      induction h with
      | start _ o _ _ so => exact ⟨o,so⟩
      | delegate _ _ _ ih => exact ih
    · clear correct
      induction h with
      | start root o a b so sa sb z w k t lp rp hk j =>
        intro diff
        have gap := local_accurate T (fun _ => 0) o a b so sa sb z w lp rp
        have ne : amount T a ≠ amount T b := by
          intro eq
          have e : z = w := by grind only
          exact diff (by rw [e])
        by_cases gt : amount T b < amount T a
        · exact ⟨a,b,sa,sb,gt⟩
        exact ⟨b,a,sb,sa,by grind only⟩
      | delegate _ _ _ ih => exact ih
  · rintro ⟨path,s,enough,j⟩
    induction path with
    | via op e _ ih => exact .delegate op e ih
    | start g root =>
      obtain ⟨o,a,b,so,sa,sb,k,t,hk,l,r⟩ := calibrate T u v s enough
      have eq : richer T a b ↔ v < u := by
        rw [order_iff T sa sb,← l,← r]
        constructor
        · intro lt
          have h : amount T b - amount T o < amount T a - amount T o := by grind only
          have := Rat.mul_lt_mul_of_pos_left h hk
          grind only
        · intro lt
          have h : k * (amount T b - amount T o) < k * (amount T a - amount T o) := by
            grind only
          have := (Rat.mul_lt_mul_left hk).mp h
          grind only
      have jj := Eq.mpr (congrArg K (propext eq)) j
      rw [← l,← r]
      exact .start root o a b so sa sb _ _ k t
        (by unfold plain localRead; rw [Rat.add_zero])
        (by unfold plain localRead; rw [Rat.add_zero]) hk jj

variable (U : Tape S G E')
theorem path_transfer (root : ∀ p, T.root p → U.root p)
    (op : ∀ p, T.operative p → U.operative p) {p : G} (h : Path T calls p) :
    Path U calls p := by
  induction h with
  | start p hr => exact .start p (root p hr)
  | via ho e _ ih => exact .via (op _ ho) e ih

/-- 换成另一张过去的物理记录。只需目的和委托相容，且新记录中有正的已见增量。 -/
theorem rebase (root : ∀ p, T.root p → U.root p)
    (op : ∀ p, T.operative p → U.operative p) (move : Moving U)
    {K : Prop → Prop} {p : G} {u v : Rat}
    (h : Certificate T (plain T) calls K p u v) :
    Certificate U (plain U) calls K p u v := by
  obtain ⟨path,_,_,j⟩ := (certificate_shape T calls).mp h
  have s : ∃ a, U.seen a := by
    obtain ⟨a,_,sa,_,_⟩ := move
    exact ⟨a,sa⟩
  exact (certificate_shape U calls).mpr
    ⟨path_transfer T calls U root op path,s,fun _ => move,j⟩

theorem sources_transfer (root : ∀ p, T.root p → U.root p)
    (op : ∀ p, T.operative p → U.operative p) (move : Moving U)
    {menu : A → Prop} {done rel : A → A → Prop} {v : A → Rat} {K : Prop → Prop}
    (src : Sourced T (plain T) calls menu done rel v K) :
    Sourced U (plain U) calls menu done rel v K := by
  intro m n hm hn tested verdict
  obtain ⟨p,h⟩ := src m n hm hn tested verdict
  exact ⟨p,rebase T calls U root op move h⟩

/-- 找到一对已完成且不同分的手段时，P-SRC 自己就蕴含至少有一个严格刻度。 -/
theorem progress_required {menu : A → Prop} {done rel : A → A → Prop} {v : A → Rat}
    (yes : Sourced T (plain T) calls menu done rel v id)
    (no : Sourced T (plain T) calls menu done rel v Not)
    {m n : A} (hm : menu m) (hn : menu n) (hd : done m n) (diff : v m ≠ v n) :
    Moving T := by
  by_cases h : rel m n
  · obtain ⟨p,c⟩ := yes m n hm hn hd h
    exact ((certificate_shape T calls).mp c).2.2.1 diff
  · obtain ⟨p,c⟩ := no m n hm hn hd h
    exact ((certificate_shape T calls).mp c).2.2.1 diff

#print axioms certificate_shape
#print axioms sources_transfer
#print axioms progress_required
end
end ATI.Reconstruction.HistoricalReversal.Process.LocalDecision
