import EmpiricalAudit
namespace ATI.FourScore.Empirical
open Origin
noncomputable section
open Classical

def Peak (X : Profile) (m : Rat) : Prop :=
  0 ≤ m ∧ 0 < X m ∧ ∀ t, 0 < X t → t ≤ m

private theorem peak_atom (a : Rat) (ha : 0 ≤ a) : Peak (atom a) a := by
  refine ⟨ha, by simp [atom]; decide, ?_⟩
  intro t h
  by_cases e : a = t
  · rw [e]; exact Rat.le_refl
  · simp [atom,e] at h

private theorem join_peak {X Y Z : Profile} {m n : Rat} (hx : Peak X m) (hy : Peak Y n)
    (supp : ∀ t, 0 < Z t ↔ 0 < X t ∨ 0 < Y t) : Peak Z (max m n) := by
  obtain ⟨a,b,c⟩ := hx
  obtain ⟨d,e,f⟩ := hy
  rw [show max m n = (if m ≤ n then n else m) by rfl]
  refine ⟨by split <;> assumption, (supp _).mpr ?_, ?_⟩
  · split
    · exact Or.inr e
    · exact Or.inl b
  · intro t ht
    rcases (supp t).mp ht with h|h
    · have := c t h
      split <;> grind only
    · have := f t h
      split <;> grind only

private theorem supported {X : Profile} (hx : Simple X) :
    (∀ t, 0 ≤ X t) ∧ ∃ m, Peak X m := by
  induction hx with
  | one a ha =>
    refine ⟨?_,a,peak_atom a ha⟩
    intro t
    unfold atom
    split <;> decide
  | @mix X Y p hp hu _ _ ix iy =>
    by_cases z : p = 0
    · have eq : mixP p X Y = X := by funext t; unfold mixP; rw [z]; grind
      rw [eq]; exact ix
    by_cases u : p = 1
    · have eq : mixP p X Y = Y := by funext t; unfold mixP; rw [u]; grind
      rw [eq]; exact iy
    obtain ⟨xx,m,hm⟩ := ix
    obtain ⟨yy,n,hn⟩ := iy
    have l (t) := Rat.mul_nonneg (show 0 ≤ 1-p by grind only) (xx t)
    have r (t) := Rat.mul_nonneg hp (yy t)
    refine ⟨fun t => Rat.add_nonneg (l t) (r t),_,join_peak hm hn ?_⟩
    intro t
    unfold mixP
    have a := xx t
    have b := yy t
    have c := l t
    have d := r t
    constructor
    · intro pos
      apply Classical.byContradiction
      intro h
      have h1 : X t = 0 := by grind only
      have h2 : Y t = 0 := by grind only
      rw [h1,h2,Rat.mul_zero,Rat.mul_zero] at pos
      grind only
    · rintro (h|h)
      · have := Rat.mul_pos (show 0 < 1-p by grind only) h
        grind only
      · have := Rat.mul_pos (show 0 < p by grind only) h
        grind only

def maxReader : Reader where
  run X := if h : ∃ m, Peak X m then h.choose else 0
  range X _ := by
    split
    · next h => exact h.choose_spec.1
    · exact Rat.le_refl

theorem reads_peak {X : Profile} {m : Rat} (h : Peak X m) : maxReader.run X = m := by
  have ex : ∃ k, Peak X k := ⟨m,h⟩
  simp only [maxReader,dite_eq_left ex]
  exact Rat.le_antisymm (h.2.2 _ ex.choose_spec.2.1) (ex.choose_spec.2.2 _ h.2.1)

theorem reads_half {X Y : Profile} (hx : Simple X) (hy : Simple Y) :
    maxReader.run (half X Y) = max (maxReader.run X) (maxReader.run Y) := by
  obtain ⟨xx,m,hm⟩ := supported hx
  obtain ⟨yy,n,hn⟩ := supported hy
  rw [reads_peak hm,reads_peak hn]
  apply reads_peak
  apply join_peak hm hn
  intro t
  have := xx t
  have := yy t
  unfold half
  grind

theorem max_passes : Audit2 maxReader where
  sure a ha := by
    rw [reads_peak (peak_atom a ha)]
    exact ⟨⟨(),by grind only⟩,⟨(),by grind only⟩⟩
  masked X Z a hx hz ha _ := by
    have f := shared_error maxReader X Z a 0
    have t := active_error maxReader X Z a 0
    rw [reads_half hx hz,reads_half (.one a ha) hz,reads_peak (peak_atom a ha)] at f t
    have mx (i j : Rat) : max i j = (if i ≤ j then j else i) := by rfl
    rw [mx,mx] at f t
    by_cases le : a ≤ maxReader.run X
    · exact ⟨⟨(false,0),by grind only⟩,⟨(true,0),by grind only⟩⟩
    · exact ⟨⟨(true,0),by grind only⟩,⟨(false,0),by grind only⟩⟩

theorem max_fails : ¬ Audit maxReader := by
  intro h
  have e : (0 : Rat) ≤ 2 := by decide
  have mid := mirror h 0 2 Rat.le_refl e
  unfold pair at mid
  rw [reads_half (.one 0 Rat.le_refl) (.one 2 e),
    reads_peak (peak_atom 0 Rat.le_refl),reads_peak (peak_atom 2 e)] at mid
  exact (by decide +kernel : ¬ max (0:Rat) 2 = (0+2)/2) mid

theorem audit2_insufficient : ∃ V, Audit2 V ∧ ¬ Audit V ∧ ¬ Calibration V :=
  ⟨maxReader,max_passes,max_fails,fun c => max_fails (recover_audit max_passes c)⟩

#print axioms reads_peak
#print axioms reads_half
#print axioms max_passes
#print axioms max_fails
#print axioms audit2_insufficient
end
end ATI.FourScore.Empirical
