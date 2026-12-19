import WindowRatchet
import V3.T19ZeroFrontier

namespace ATI.Reconstruction.HistoricalReversal.Process.FiniteFrontier
open ForwardDefinition NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open WindowRatchet
open ATI.PStarWindow (peak peak_le)
noncomputable section
variable {S E B X A : Type} (r : PreviewRound S E B X A)

/-- 列出所有表中记录的终点。可以保留重复行与零概率行。 -/
def finishes (ms : List A) :=
  ms.flatMap fun m => (records r m).rows.map fun z => z.1.finish

theorem settled (C : Chain E) {k : Nat} (hk : C.finish ≤ k) :
    Q C (k+1) = Q C k := by
  have done (j : Nat) (hj : C.finish ≤ j) : U C j = 0 :=
    (remaining_zero_iff C.weight (C.present j) C.events C.positive).mpr
      (fun e he => C.advance C.finish j hj e he (C.doneAt e he))
  have eq := (factual_direction C (Nat.le_succ k)).1
  rw [done k hk,done (k+1) (Nat.le_trans hk (Nat.le_succ k))] at eq
  grind only

theorem level_fixed {m : A} {k : Nat}
    (bound : ∀ z ∈ (records r m).rows, z.1.finish ≤ k) :
    level r m (k+1) = level r m k := by
  unfold level mean Coupling.E avg weighted
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply]
  rw [settled z.1 (bound z hz)]

/-- 即便菜单无限，独立的统一终点界也足够。 -/
theorem of_uniform {menu : A → Prop} {b : Nat}
    (bound : ∀ m, menu m → ∀ z ∈ (records r m).rows, z.1.finish ≤ b) :
    FrontierBound r menu b := by
  intro m n hm hn k hk
  have step (a : A) (ha : menu a) : level r a (k+1) = level r a k :=
    level_fixed r (fun z hz => Nat.le_trans (bound a ha z hz) hk)
  rw [step m hm,step n hn]

/-- 有限覆盖给出可计算上界，不主张它最小。 -/
theorem finite_bound {menu : A → Prop} (ms : List A) (cover : ∀ m, menu m → m ∈ ms) :
    FrontierBound r menu (peak (finishes r ms)) := by
  apply of_uniform
  intro m hm z hz
  apply (peak_le (finishes r ms) _).mp (Nat.le_refl _)
  exact List.mem_flatMap.mpr ⟨m,cover m hm,List.mem_map.mpr ⟨z,hz,rfl⟩⟩

theorem later_bound {menu : A → Prop} {b d : Nat}
    (h : FrontierBound r menu b) (le : b ≤ d) : FrontierBound r menu d :=
  fun m n hm hn k hk => h m n hm hn k (Nat.le_trans le hk)

private theorem least_nat (P : Nat → Prop) (N : Nat) (h : P N) :
    ∃ b, P b ∧ ∀ k, P k → b ≤ k := by
  suffices all : ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ b, P b ∧ ∀ k, P k → b ≤ k from
    all N ⟨N,Nat.le_refl _,h⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k,hk,hp⟩
    exact ⟨k,hp,fun j _ => by omega⟩
  | succ n ih =>
    intro ex
    by_cases small : ∃ k, k ≤ n ∧ P k
    · exact ih small
    obtain ⟨k,hk,hp⟩ := ex
    refine ⟨k,hp,?_⟩
    intro j hj
    have no : ¬ j ≤ n := fun le => small ⟨j,le,hj⟩
    omega

def First (menu : A → Prop) (b : Nat) : Prop :=
  (r.start ≤ b ∧ FrontierBound r menu b) ∧
  ∀ k, (r.start ≤ k ∧ FrontierBound r menu k) → b ≤ k

theorem exists_first {menu : A → Prop} (ms : List A) (cover : ∀ m, menu m → m ∈ ms) :
    ∃ b, First r menu b :=
  least_nat (fun b => r.start ≤ b ∧ FrontierBound r menu b)
    (max r.start (peak (finishes r ms)))
    ⟨Nat.le_max_left _ _,later_bound r (finite_bound r ms cover) (Nat.le_max_right _ _)⟩

theorem first_unique {menu : A → Prop} {b d : Nat} (hb : First r menu b) (hd : First r menu d) :
    b = d := Nat.le_antisymm (hb.2 _ hd.1) (hd.2 _ hb.1)

/-- 若最早的合法端点不等于现在，最后一个单位区间确有一对手段的预计差发生变化。 -/
theorem last_change {menu : A → Prop} {k : Nat} (h : First r menu (k+1))
    (hk : r.start ≤ k) :
    ∃ m n, menu m ∧ menu n ∧ level r m (k+1) - level r n (k+1) ≠ level r m k - level r n k := by
  apply Classical.byContradiction
  intro no
  have prev : FrontierBound r menu k := by
    intro m n hm hn j hj
    by_cases e : j = k
    · subst j
      exact Classical.byContradiction fun ne => no ⟨m,n,hm,hn,ne⟩
    exact h.1.2 m n hm hn j (by omega)
  have bad := h.2 k ⟨hk,prev⟩
  omega

/-- 每个决策点使用该点自己的有限菜单和模型。 -/
def firstAt (model : Nat → PreviewRound S E B X A) (menu : Nat → A → Prop)
    (ms : Nat → List A) (cover : ∀ t m, menu t m → m ∈ ms t) (t : Nat) :=
  Classical.choose (exists_first (model t) (ms t) (cover t))

theorem firstAt_spec (model : Nat → PreviewRound S E B X A) (menu : Nat → A → Prop)
    (ms : Nat → List A) (cover : ∀ t m, menu t m → m ∈ ms t) (t : Nat) :
    First (model t) (menu t) (firstAt model menu ms cover t) :=
  Classical.choose_spec (exists_first (model t) (ms t) (cover t))

/-- 对按上述前沿构造的棘轮，不必额外传入 FrontierBound。 -/
theorem ratchet_bound (model : Nat → PreviewRound S E B X A) (menu : Nat → A → Prop)
    (ms : Nat → List A) (cover : ∀ t m, menu t m → m ∈ ms t) (t : Nat) :
    FrontierBound (model t) (menu t) (ratchet (firstAt model menu ms cover) t) :=
  later_bound (model t) (firstAt_spec model menu ms cover t).1.2
    (front_le_ratchet (firstAt model menu ms cover) t)

section Counterexample
/-- 第 n 个手段仅有一个权重为 1 的事件，出现在 n+1。所有手段起点相同。 -/
def delayed (n : Nat) : Chain Unit where
  events := [()]
  nodup := by simp
  weight := fun _ => 1
  present := fun k _ => decide (n+1 ≤ k)
  finish := n+1
  positive := fun _ _ => by decide +kernel
  advance := by
    intro i j ij e he yes
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true yes) ij)
  doneAt := by intro e he; simp

def infiniteRound (V : Meter) : PreviewRound Unit Unit Unit Unit Nat where
  meter := V
  background := point ()
  base := id
  kernel := fun _ _ => point ()
  history := fun n _ _ => delayed n
  start := 0
  length := 1
  represented := fun _ => True

theorem delayed_level (V : Meter) (n k : Nat) :
    level (infiniteRound V) n k = if n+1 ≤ k then 1 else 0 := by
  unfold level records laws
  rw [tower]
  change mean (point ()) (fun _ : Unit => mean (push (point ()) (fun _ : Unit => delayed n))
    (fun C => Q C k)) = _
  rw [pointE,pushE,pointE]
  simp [Q,delayed,accumulated,Rat.add_zero]

theorem no_uniform_frontier (V : Meter) :
    ¬ ∃ b, FrontierBound (infiniteRound V) (fun _ => True) b := by
  rintro ⟨b,hb⟩
  have bad := hb (b+1) 0 trivial trivial (b+1) (Nat.le_succ b)
  rw [delayed_level,delayed_level,delayed_level,delayed_level,
    if_pos (Nat.le_refl _),if_pos (show 0+1 ≤ b+1+1 by omega),
    if_neg (show ¬ b+1+1 ≤ b+1 by omega),if_pos (show 0+1 ≤ b+1 by omega)] at bad
  exact (by decide +kernel : (1 : Rat) - 1 ≠ 0 - 1) bad
end Counterexample

#print axioms finite_bound
#print axioms exists_first
#print axioms last_change
#print axioms ratchet_bound
#print axioms no_uniform_frontier
end
end ATI.Reconstruction.HistoricalReversal.Process.FiniteFrontier
