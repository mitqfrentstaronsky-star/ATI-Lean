import V3.T19WindowWitness

/-!
核对波动扣分在原证明系统中的权限。沿用 Checked 工程的原规则。
本文件可以放在该工程 V3 目录，执行 lake build +V3.T19NoDispersionVeto。
-/
namespace ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open RootAuthority AuthorityUpdate A

/-- 在具体模型中，原计量比较有根目的的正面依据。 -/
theorem amount_license :
    License Example.src Check.noneCalled 0 trial () (.ask risky) (.ask sure) := by
  have e : eventReport trial sure < eventReport trial risky := by
    rw [metering, metering]
    decide +kernel
  exact (Permission.direction Example.src trial Example.open_cut risky sure).mpr e
    _ (at_root Example.src Check.noneCalled 0 trial updated.content.adopted.1)

/-- 没有任何目的能用原系统给出“波动项并未严格推进于确定项”的否决证明。 -/
theorem no_dispersion_veto :
    ¬ ∃ p, Refusal Example.src Check.noneCalled 0 trial p (.ask risky) (.ask sure) := by
  rintro ⟨p,h⟩
  exact no_veto Example.src Check.noneCalled 0 trial Check.original_consistent amount_license h

/-- 对任何候选判断，已有证据的最终裁决只能保留原来的严格方向。 -/
theorem direction_of_record {D : A → A → Prop}
    (h : Recorded Example.src Check.noneCalled 0 trial D risky sure) : D risky sure := by
  rcases h with e | e
  · exact e.1
  · exact (no_dispersion_veto e.2).elim

/-- 物理读数和扣分评分的差异恰在这个有正面根据的严格判断。 -/
theorem unsupported_tie :
    quantity risky - quantity sure = 3/2 ∧ v risky = v sure ∧
    ¬ Recorded Example.src Check.noneCalled 0 trial ((team ()).advances 0) risky sure := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro evidence
  have e : v sure < v risky := direction_of_record evidence
  revert e
  decide +kernel

/-- 两个留存项在数值评分上并列。只有单向许可检查能放过这次判平。 -/
theorem weak_passes_settlement_fails :
    Governance.Updated Example.src Check.noneCalled 0 () trial team actualAt ∧
    AdvanceDefinition.Conforms (team ()) 0 ∧
    ¬ Governance.Conforms Example.src Check.noneCalled 0 () trial team actualAt := by
  refine ⟨updated,(causal 0 rfl).1,?_⟩
  have live (a : A) (h : v a = 9) : Governance.Survivor (team ()) 0 a := by
    refine ⟨True.intro,?_⟩
    rintro ⟨b,_,hb⟩
    change v a < v b at hb
    rw [h] at hb
    revert hb
    cases b <;> decide +kernel
  intro g
  exact no_dispersion_veto (g.settled risky sure
    (live risky (by decide +kernel)) (live sure (by decide +kernel)) (by decide))

#print axioms amount_license
#print axioms no_dispersion_veto
#print axioms direction_of_record
#print axioms unsupported_tie
#print axioms weak_passes_settlement_fails
end ATI.Reconstruction.HistoricalReversal.Process.WindowWitness
