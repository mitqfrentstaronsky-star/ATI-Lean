import T19SameQuantity

/-! 修正 `estimate_balanced` 的弱点：零概率行不能当见证。
    这里两侧见证都限定为正概率行。 -/
namespace ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
open ForwardDefinition AdvanceDefinition LocalDecision Coupling
open ATI.FourScore.Empirical ATI.FourScore.Origin T19Closure EstimateFix.Conditional
noncomputable section
variable {X : Type}

theorem E_nonneg_pos (w : Rows X) (g : X → Rat) (hp : ∀ i ∈ w, 0 ≤ i.2)
    (hg : ∀ i ∈ w, 0 < i.2 → 0 ≤ g i.1) : 0 ≤ E w g := by
  induction w with
  | nil => exact Rat.le_refl
  | cons a w ih =>
    obtain ⟨x,p⟩ := a
    rw [cons]
    have rest := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi => hg i (List.mem_cons_of_mem _ hi))
    have hp0 := hp (x,p) (List.mem_cons_self ..)
    rcases Rat.le_iff_lt_or_eq.mp hp0 with pos | zero
    · have := Rat.mul_nonneg hp0 (hg (x,p) (List.mem_cons_self ..) pos)
      grind only
    · subst zero
      have : (0:Rat) * g x = 0 := Rat.zero_mul _
      grind only

theorem E_pos_pos (w : Rows X) (g : X → Rat) (hp : ∀ i ∈ w, 0 ≤ i.2)
    (hg : ∀ i ∈ w, 0 < i.2 → 0 < g i.1) (hm : 0 < mass w Prod.snd) : 0 < E w g := by
  induction w with
  | nil => change (0:Rat) < 0 at hm; exact absurd hm (by decide)
  | cons a w ih =>
    obtain ⟨x,p⟩ := a
    rw [cons]
    change 0 < p + mass w Prod.snd at hm
    have hp0 := hp (x,p) (List.mem_cons_self ..)
    have rest := E_nonneg_pos w g (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi q => Rat.le_of_lt (hg i (List.mem_cons_of_mem _ hi) q))
    rcases Rat.le_iff_lt_or_eq.mp hp0 with pos | zero
    · have := Rat.mul_pos pos (hg (x,p) (List.mem_cons_self ..) pos)
      grind only
    · subst zero
      have ih' := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
        (fun i hi => hg i (List.mem_cons_of_mem _ hi)) (by grind only)
      have : (0:Rat) * g x = 0 := Rat.zero_mul _
      grind only

/-- 期望两侧各有一个正概率行作见证。 -/
theorem mean_bracket_pos (d : Law X) (g : X → Rat) :
    (∃ i ∈ d.rows, 0 < i.2 ∧ g i.1 ≤ mean d g) ∧
    (∃ i ∈ d.rows, 0 < i.2 ∧ mean d g ≤ g i.1) := by
  have norm : 0 < mass d.rows Prod.snd := by rw [d.norm]; decide
  constructor
  · apply Classical.byContradiction
    intro hno
    have all : ∀ i ∈ d.rows, 0 < i.2 → 0 < g i.1 - mean d g := by
      intro i hi q
      have : ¬ g i.1 ≤ mean d g := fun le => hno ⟨i,hi,q,le⟩
      grind only
    have pos := E_pos_pos d.rows (fun x => g x - mean d g) d.pos all norm
    have zero := mean_sub d g (fun _ => mean d g)
    rw [fixed] at zero
    change 0 < mean d (fun x => g x - mean d g) at pos
    grind only
  · apply Classical.byContradiction
    intro hno
    have all : ∀ i ∈ d.rows, 0 < i.2 → 0 < mean d g - g i.1 := by
      intro i hi q
      have : ¬ mean d g ≤ g i.1 := fun le => hno ⟨i,hi,q,le⟩
      grind only
    have pos := E_pos_pos d.rows (fun x => mean d g - g x) d.pos all norm
    have zero := mean_sub d (fun _ => mean d g) g
    rw [fixed] at zero
    change 0 < mean d (fun x => mean d g - g x) at pos
    grind only

variable {S G E A : Type} (D : Data S G E) (f : A → Law (Row E))

/-- O-FC 的“无已知偏向”，见证限定为主体给了正概率的行。 -/
theorem estimate_balanced_pos (k : Nat) (c : A) :
    Balanced (fun i : {i // i ∈ (f c).rows ∧ 0 < i.2} => massAt D k i.1.1 - raw D f k c) := by
  obtain ⟨⟨i,hi,pi,le⟩,⟨j,hj,pj,ge⟩⟩ := mean_bracket_pos (f c) (massAt D k)
  refine ⟨⟨⟨i,hi,pi⟩,?_⟩,⟨⟨j,hj,pj⟩,?_⟩⟩
  · change massAt D k i.1 - mean (f c) (massAt D k) ≤ 0; grind only
  · change 0 ≤ massAt D k j.1 - mean (f c) (massAt D k); grind only

#print axioms mean_bracket_pos
#print axioms estimate_balanced_pos
end
end ATI.Reconstruction.HistoricalReversal.Process.PresentRound.PStar.SameQuantity
