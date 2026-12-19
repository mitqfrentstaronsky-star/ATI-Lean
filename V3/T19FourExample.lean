import V3.T19FourScore
import V3.T19WindowWitness

/-! 直接检验第 4 条。外层的另一半始终是确定量 9。 -/
namespace ATI.FourScore.ExampleTest
open ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
noncomputable section

def x : Profile := half (atom 6) (atom 15)
def y : Profile := atom 9

/-- 下列四项直接用原工程的波动扣分器计算。 -/
theorem prices :
    price [(1/2,6),(1/2,15)] = 9 ∧ price [(1,9)] = 9 ∧
    price [(1/4,6),(1/4,15),(1/2,9)] = 71/8 ∧
    price [(1/2,9),(1/2,9)] = 9 := by decide +kernel

/-- 将同分的子表接入同一个外层之后，原评分法不再给出同分。
    证明只取 Four.sub_half，不调用期望唯一性。 -/
theorem breaks_replacement (V : ATI.FourScore.Reader)
    (vx : V.run x = price [(1/2,6),(1/2,15)])
    (vy : V.run y = price [(1,9)])
    (vxy : V.run (half x y) = price [(1/4,6),(1/4,15),(1/2,9)])
    (vyy : V.run (half y y) = price [(1/2,9),(1/2,9)]) :
    ¬ Four V := by
  intro h
  obtain ⟨a,b,c,d⟩ := prices
  have sx : Simple x := half_ok (.one 6 (by decide +kernel)) (.one 15 (by decide +kernel))
  have sy : Simple y := .one 9 (by decide +kernel)
  have same := h.sub_half x y y sx sy sy (by rw [vx,vy,a,b])
  rw [vxy,vyy,c,d] at same
  exact (show (71:Rat)/8 ≠ 9 by decide +kernel) same

#print axioms prices
#print axioms breaks_replacement
end
end ATI.FourScore.ExampleTest
