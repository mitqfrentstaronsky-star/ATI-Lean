import V3.T19ValuedPurpose
namespace ATI.Reconstruction.HistoricalReversal.Process.Blend
open ForwardDefinition AdvanceDefinition EquivalenceAttempt NoTruncation
open NormativeDirection T19Closure Coupling NormativeAxis FactualMeans OTransfer
open Self Identity Permission RootAuthority Value
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}

/-- Test rows of the existing meter, not additional available actions. -/
def two (W : Meter) (q : Act → Rat) (a b : Act) (p : Rat) :=
  W.v [(1-p,q a),(p,q b)]

theorem two_eq (W : Meter) (q : Act → Rat) (a b : Act) (p : Rat) :
    two W q a b p = (1-p)*q a+p*q b := by
  unfold two
  rw [lmc]
  change _ + (p*q b+0) = _
  rw [Rat.add_zero]

def Test (W : Meter) (menu : Act → Prop) (q v : Act → Rat) :=
  ∀ a b c, menu a → menu b → menu c → ∀ p : Rat, 0 ≤ p → p ≤ 1 →
    two W q a b p = q c → two W v a b p = v c

def AffineOn (menu : Act → Prop) (q v : Act → Rat) :=
  ∃ k t : Rat, 0 < k ∧ ∀ a, menu a → v a = k*q a+t

variable {W : Meter} {menu : Act → Prop} {q v : Act → Rat}

theorem affine_test (W : Meter) (h : AffineOn menu q v) : Test W menu q v := by
  obtain ⟨k,t,_,e⟩ := h
  intro a b c ha hb hc p _ _ hq
  rw [two_eq] at hq
  rw [two_eq,e a ha,e b hb,e c hc,← hq]
  grind

theorem chord (h : Test W menu q v) {a b c} (ha : menu a) (hb : menu b) (hc : menu c)
    (lt : q a < q b) (l : q a ≤ q c) (u : q c ≤ q b) :
    (v c-v a)*(q b-q a) = (q c-q a)*(v b-v a) := by
  let p := (q c-q a)/(q b-q a)
  have d : 0 < q b-q a := by grind only
  have prod : p*(q b-q a) = q c-q a := Rat.div_mul_cancel (by grind only)
  have lo : 0 ≤ p := by
    apply Classical.byContradiction
    intro n
    have := Rat.mul_lt_mul_of_pos_right (show p < 0 by grind only) d
    rw [Rat.zero_mul,prod] at this
    grind only
  have hi : p ≤ 1 := by
    apply Classical.byContradiction
    intro n
    have := Rat.mul_lt_mul_of_pos_right (show 1 < p by grind only) d
    rw [Rat.one_mul,prod] at this
    grind only
  have f := h a b c ha hb hc p lo hi (by rw [two_eq]; grind)
  rw [two_eq] at f
  have g : v c-v a = p*(v b-v a) := by grind
  rw [g,← prod]
  grind

theorem test_affine (h : Test W menu q v) {a b} (ha : menu a) (hb : menu b)
    (lt : q a < q b) (up : v a < v b) : AffineOn menu q v := by
  let k := (v b-v a)/(q b-q a)
  have d : 0 < q b-q a := by grind only
  have prod : k*(q b-q a) = v b-v a := Rat.div_mul_cancel (by grind only)
  have pos : 0 < k := by
    apply Classical.byContradiction
    intro n
    have := Rat.mul_nonneg (show 0 ≤ -k by grind only) (show 0 ≤ q b-q a by grind only)
    rw [Rat.neg_mul,prod] at this
    grind only
  refine ⟨k,v a-k*q a,pos,?_⟩
  intro c hc
  have e : (v c-v a)*(q b-q a) = (q c-q a)*(v b-v a) := by
    by_cases l : q a ≤ q c
    · by_cases u : q c ≤ q b
      · exact chord h ha hb hc lt l u
      · have := chord h ha hc hb (by grind only) (by grind only) (by grind only)
        grind
    · have := chord h hc hb ha (by grind only) (by grind only) (by grind only)
      grind
  rw [← prod] at e
  have z : (v c-v a-k*(q c-q a))*(q b-q a) = 0 := by grind
  have := (Rat.mul_eq_zero.mp z).resolve_right (by grind only)
  grind

theorem strict_order (h : AffineOn menu q v) {a b} (ha : menu a) (hb : menu b) :
    v a < v b ↔ q a < q b := by
  obtain ⟨k,t,pos,e⟩ := h
  rw [e a ha,e b hb]
  constructor
  · intro lt
    apply Classical.byContradiction
    intro n
    have := Rat.mul_nonneg (show 0 ≤ k by grind only) (show 0 ≤ q a-q b by grind only)
    grind
  · intro lt
    have := Rat.mul_lt_mul_of_pos_left lt pos
    grind only

variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
    (x : S) (star : G) (r : PreviewRound S E B X Act)
    (gs : G → AdvancePurpose M) (read : S → Out)

/-- No stop certificate. A single strict comparison in this menu orients
    the scale. No implication from nonconstancy across different menus. -/
theorem exact_strength (ok : ¬ Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (rep : Represents (gs star) x v)
    (active : ∃ a b, M.present x a ∧ M.present x b ∧ v a < v b) :
    Test r.meter (M.present x) (eventReport r) v ↔
    AffineOn (M.present x) (eventReport r) v := by
  obtain ⟨a,b,ha,hb,lt⟩ := active
  have e := Governance.licensed_step R calls x star r gs read ok u hb ha
    ((rep b a hb ha).mpr lt)
  exact ⟨fun h => test_affine h ha hb e lt,affine_test _⟩

theorem decision (ok : ¬ Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (rep : Represents (gs star) x v)
    (active : ∃ a b, M.present x a ∧ M.present x b ∧ v a < v b)
    (check : Test r.meter (M.present x) (eventReport r) v)
    (d : Conforms (gs star) x) {c} (sel : M.selected x c) :
    Represents (gs star) x (eventReport r) ∧ GeneralChoice.Top r.represented (eventReport r) c := by
  have h := (exact_strength R calls x star r gs read ok u rep active).mp check
  have e : Represents (gs star) x (eventReport r) :=
    fun a b ha hb => (rep a b ha hb).trans (strict_order h hb ha)
  have t := ((conforms_iff e).mp d).2 c sel
  exact ⟨e,(u.menu c).mp t.1,fun a ha => t.2 a ((u.menu a).mpr ha)⟩

namespace Examples
open Verdict.Three Verdict.Three.Act3 WholeWindow

def clip (a : Act3) := min (expected a) (21/2)
def floorScore (a : Act3) := max (expected a) (21/2)
def allThree (_ : Act3) := True

/-- 3/4 of 9 and 1/4 of 15 read 10.5. Clipping first reads 9.375. -/
theorem clip_gap (W : Meter) :
    two W expected sure best (1/4) = expected lottery ∧
    two W clip sure best (1/4) = 75/8 ∧
    clip lottery = 21/2 ∧ ¬ Test W allThree expected clip := by
  have e : two W expected sure best (1/4) = expected lottery := by
    rw [two_eq]; decide +kernel
  have f : two W clip sure best (1/4) = 75/8 := by rw [two_eq]; decide +kernel
  refine ⟨e,f,by decide +kernel,?_⟩
  intro h
  have t := h sure best lottery trivial trivial trivial (1/4) (by decide +kernel) (by decide +kernel) e
  rw [f] at t
  revert t
  decide +kernel

def familyFor (s : Act3 → Rat) := QueryBridge.change Governance.Sparse.team
  (fun _ _ a b => s b < s a)

theorem update_for (W : Meter) (s : Act3 → Rat)
    (mono : ∀ a b, s b < s a → expected b < expected a) :
    Governance.Updated Example.src Check.noneCalled 0 () (trial W) (familyFor s) readCut := by
  have base := (Governance.Sparse.sparse_chain_works W).1.updated
  refine ⟨(QueryBridge.update_invariant _ _ _ _ _ _).mpr base.content,base.menu,?_⟩
  intro a b _ _ d
  refine ⟨(),?_⟩
  apply (direction Example.src (trial W) Example.open_cut a b).mpr _
    _ (at_root Example.src Check.noneCalled 0 (trial W) base.content.adopted.1)
  rw [actual_mean,actual_mean]
  exact mono a b d

theorem top_clip (W : Meter) :
    Governance.Updated Example.src Check.noneCalled 0 () (trial W) (familyFor clip) readCut ∧
    Conforms (familyFor clip ()) 0 ∧
    ¬ Governance.Conforms Example.src Check.noneCalled 0 () (trial W) (familyFor clip) readCut := by
  have u := update_for W clip (by intro a b; cases a <;> cases b <;> decide +kernel)
  have d : Conforms (familyFor clip ()) 0 := by
    intro c sel
    change c = best at sel
    subst c
    refine ⟨True.intro,True.intro,?_⟩
    rintro ⟨a,_,h⟩
    change clip best < clip a at h
    revert h
    cases a <;> decide +kernel
  refine ⟨u,d,?_⟩
  intro h
  have t := (settlement_iff Example.src Check.noneCalled () (trial W) (familyFor clip)
    readCut Check.original_consistent Example.open_cut u (v := clip)
    (fun _ _ _ _ => Iff.rfl) d (c := best) rfl).mp h lottery True.intro (by decide +kernel)
  rw [actual_mean,actual_mean] at t
  revert t
  decide +kernel

/-- Losing distinctions below the winner can pass the old stopping test. -/
theorem lower_tie (W : Meter) :
    Governance.Conforms Example.src Check.noneCalled 0 () (trial W) (familyFor floorScore) readCut ∧
    ¬ Test W allThree expected floorScore := by
  have u := update_for W floorScore (by intro a b; cases a <;> cases b <;> decide +kernel)
  have d : Conforms (familyFor floorScore ()) 0 := by
    intro c sel
    change c = best at sel
    subst c
    refine ⟨True.intro,True.intro,?_⟩
    rintro ⟨a,_,h⟩
    change floorScore best < floorScore a at h
    revert h
    cases a <;> decide +kernel
  refine ⟨(unique_needs_no_settlement Example.src Check.noneCalled () (trial W)
    (familyFor floorScore) readCut Check.original_consistent u (v := floorScore)
    (fun _ _ _ _ => Iff.rfl) d (c := best) rfl ?_).1,?_⟩
  · intro a _
    cases a <;> decide +kernel
  · intro h
    have t := h sure best lottery trivial trivial trivial (1/4) (by decide +kernel) (by decide +kernel) (clip_gap W).1
    rw [two_eq] at t
    revert t
    decide +kernel
end Examples
end
end ATI.Reconstruction.HistoricalReversal.Process.Blend
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.two_eq
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.affine_test
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.chord
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.test_affine
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.strict_order
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.exact_strength
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.decision
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.Examples.clip_gap
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.Examples.update_for
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.Examples.top_clip
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Blend.Examples.lower_tie
