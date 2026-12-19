import V3.T19Governance

namespace ATI.Reconstruction.HistoricalReversal.Process.Value
open ForwardDefinition AdvanceDefinition EquivalenceAttempt
open NoTruncation NormativeDirection T19Closure Coupling NormativeAxis
open FactualMeans OTransfer Self Identity Permission RootAuthority
noncomputable section
variable {S G I P E B X Act Out : Type} {M : PurposeStructure.Model S Act Out}

/-- A numeric purpose carries one evaluator. Its general-purpose projection
    has no independently editable comparison field. -/
structure Valued (M : PurposeStructure.Model S Act Out) where
  purpose : PurposeStructure.Purpose M
  value : S → Act → Rat

def Valued.general (p : Valued M) : AdvancePurpose M :=
  ⟨p.purpose,fun x a b => p.value x b < p.value x a⟩

/-- Representation of an existing general purpose, restricted to its menu. -/
def Represents (p : AdvancePurpose M) (x : S) (v : Act → Rat) :=
  ∀ a b, M.present x a → M.present x b → (p.advances x a b ↔ v b < v a)

theorem included (p : Valued M) (x : S) :
    Represents p.general x (p.value x) := fun _ _ _ _ => Iff.rfl

variable {p : AdvancePurpose M} {x : S} {v : Act → Rat}
theorem transitive (h : Represents p x v) {a b c}
    (ha : M.present x a) (hb : M.present x b) (hc : M.present x c)
    (ab : p.advances x a b) (bc : p.advances x b c) : p.advances x a c := by
  have l := (h a b ha hb).mp ab
  have k := (h b c hb hc).mp bc
  exact (h a c ha hc).mpr (by grind only)

theorem tie_iff (h : Represents p x v) {a b}
    (ha : M.present x a) (hb : M.present x b) :
    (¬p.advances x a b ∧ ¬p.advances x b a) ↔ v a = v b := by
  rw [h a b ha hb,h b a hb ha]
  grind only

theorem permits_iff (h : Represents p x v) (c : Act) :
    Permits p x c ↔ p.purpose.directs x c ∧ GeneralChoice.Top (M.present x) v c := by
  rw [← GeneralChoice.governed_iff_top]
  constructor
  · rintro ⟨hc,d,n⟩
    exact ⟨d,hc,fun ⟨a,ha,lt⟩ => n ⟨a,ha,(h a c ha hc).mpr lt⟩⟩
  · rintro ⟨d,hc,n⟩
    exact ⟨hc,d,fun ⟨a,ha,k⟩ => n ⟨a,ha,(h a c ha hc).mp k⟩⟩

theorem conforms_iff (h : Represents p x v) :
    Conforms p x ↔ PurposeStructure.Governs p.purpose x ∧
      ∀ c, M.selected x c → GeneralChoice.Top (M.present x) v c := by
  constructor
  · intro d
    exact ⟨fun c k => ((permits_iff h c).mp (d c k)).1,
      fun c k => ((permits_iff h c).mp (d c k)).2⟩
  · exact fun ⟨g,t⟩ c k => (permits_iff h c).mpr ⟨g c k,t c k⟩

/-- One rule over the encountered holding situations. The recorded call
    and D7 constrain the very same score table. -/
def GovernsWhile (q : Valued M) (held : S → Prop) (rule : S → (Act → Rat) → Act) :=
  ∀ y, held y → Conforms q.general y ∧
    (∃ c, M.selected y c) ∧
    ∀ c, M.selected y c → GeneralChoice.Uses (rule y) (q.value y) c

theorem rule_iff (q : Valued M) (held : S → Prop) (rule : S → (Act → Rat) → Act) :
    GovernsWhile q held rule ↔ ∀ y, held y →
      (∀ c, M.selected y c ↔ rule y (q.value y) = c) ∧
      q.purpose.directs y (rule y (q.value y)) ∧
      GeneralChoice.Top (M.present y) (q.value y) (rule y (q.value y)) := by
  constructor
  · intro g y hy
    obtain ⟨d,⟨a,ha⟩,use⟩ := g y hy
    have e (c : Act) : M.selected y c ↔ rule y (q.value y) = c := by
      refine ⟨fun hc => (GeneralChoice.same_command (use c hc)).symm,?_⟩
      intro eq
      rw [← eq,← GeneralChoice.same_command (use a ha)]
      exact ha
    exact ⟨e,(permits_iff (included q y) _).mp (d _ ((e _).mpr rfl))⟩
  · intro h y hy
    obtain ⟨e,d⟩ := h y hy
    refine ⟨?_,⟨_,(e _).mpr rfl⟩,?_⟩
    intro c hc
    rw [← (e c).mp hc]
    exact (permits_iff (included q y) _).mpr d
    intro c hc
    rw [← (e c).mp hc]
    exact .applyScore _ rfl

/- A separate existence witness. No use of this scan in the necessity proofs. -/
def scan (xs : List Act) (a : Act) (w : Act → Rat) : Act :=
  match xs with
  | [] => a
  | b::bs => scan bs (if w a < w b then b else a) w

theorem scan_top (xs : List Act) (a : Act) (w : Act → Rat) :
    GeneralChoice.Top (fun m => m ∈ a::xs) w (scan xs a w) := by
  induction xs generalizing a with
  | nil => simp [GeneralChoice.Top,scan]
  | cons b bs ih =>
    rw [scan]
    split
    · obtain ⟨p,k⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ p,?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | h
      · have := k b (by simp); grind only
      · exact k m h
    · obtain ⟨p,k⟩ := ih a
      refine ⟨?_,?_⟩
      · simp only [List.mem_cons] at p ⊢
        grind only
      intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with h|h|h
      · exact k m (by simp [h])
      · have := k a (by simp); subst m; grind only
      · exact k m (List.mem_cons_of_mem _ h)

theorem responsive (xs : List Act) (a : Act) (u w : Act → Rat)
    (different : ¬ ∃ c, GeneralChoice.Top (fun t => t ∈ a::xs) u c ∧
                       GeneralChoice.Top (fun t => t ∈ a::xs) w c) :
    scan xs a u ≠ scan xs a w := by
  intro e
  exact different ⟨_,scan_top xs a u,by rw [e]; exact scan_top xs a w⟩

/-- A concrete finite rule that feeds V to the command. The original
    prerequisite and the link to actual selection remain explicit. -/
theorem scan_governs (q : Valued M) (held : S → Prop) (first : S → Act)
    (rest : S → List Act)
    (menu : ∀ y, held y → ∀ a, M.present y a ↔ a ∈ first y :: rest y)
    (directs : ∀ y, held y → q.purpose.directs y (scan (rest y) (first y) (q.value y)))
    (issued : ∀ y, held y → ∀ c, M.selected y c ↔ scan (rest y) (first y) (q.value y) = c) :
    GovernsWhile q held (fun y => scan (rest y) (first y)) := by
  apply (rule_iff _ _ _).mpr
  intro y hy
  refine ⟨issued y hy,directs y hy,?_⟩
  have t := scan_top (rest y) (first y) (q.value y)
  exact ⟨(menu y hy _).mpr t.1,fun m hm => t.2 m ((menu y hy m).mp hm)⟩

/-- V determines whether a survivor is tied. Identifying that tie with
    a physical tie uses the governance obligations, not just V. -/
theorem survivor_iff (h : Represents p x v) :
    ∀ c, Governance.Survivor p x c ↔ GeneralChoice.Top (M.present x) v c := by
  intro c
  rw [← GeneralChoice.governed_iff_top]
  constructor
  · exact fun ⟨hc,n⟩ => ⟨hc,fun ⟨a,ha,lt⟩ => n ⟨a,ha,(h a c ha hc).mpr lt⟩⟩
  · exact fun ⟨hc,n⟩ => ⟨hc,fun ⟨a,ha,k⟩ => n ⟨a,ha,(h a c ha hc).mp k⟩⟩

variable (R : RootReadout S G I P E) (calls : S → G → G → Prop)
    (star : G) (r : PreviewRound S E B X Act)
    (gs : G → AdvancePurpose M) (read : S → Out)

/-- No finite-menu assumption. The root alone needs a representation. -/
theorem issued_without_finite (ok : ¬ Der R (fun _ => False))
    (h : Governance.Conforms R calls x star r gs read)
    (rep : Represents (gs star) x v) {c} (sel : M.selected x c) :
    GeneralChoice.Top (M.present x) v c ∧ GeneralChoice.Top r.represented (eventReport r) c := by
  obtain ⟨hc,_,no⟩ := h.action c sel
  have sc : Governance.Survivor (gs star) x c := ⟨hc,no⟩
  have t := (survivor_iff rep c).mp sc
  refine ⟨t,(h.updated.menu c).mp hc,?_⟩
  intro m hm
  have a := (h.updated.menu m).mpr hm
  by_cases lt : v m < v c
  · have l := Governance.licensed_step R calls x star r gs read ok h.updated hc a
      ((rep c m hc a).mpr lt)
    grind only
  · have k := t.2 m a
    have eq : v m = v c := by grind only
    have sm := (survivor_iff rep m).mpr ⟨a,fun b hb => by rw [eq]; exact t.2 b hb⟩
    exact Governance.survivor_le R calls x star r gs read ok h sm sc

/-- A strict V winner requires no independent stopping certificate. -/
theorem unique_needs_no_settlement (ok : ¬ Der R (fun _ => False))
    (u : Governance.Updated R calls x star r gs read)
    (rep : Represents (gs star) x v) (d : Conforms (gs star) x)
    {c} (sel : M.selected x c)
    (unique : ∀ m, M.present x m → v m = v c → m = c) :
    Governance.Conforms R calls x star r gs read ∧
    GeneralChoice.Top r.represented (eventReport r) c := by
  have t := (conforms_iff rep).mp d |>.2 c sel
  have only (a : Act) (ha : Governance.Survivor (gs star) x a) : a = c := by
    have l := ((survivor_iff rep a).mp ha).2 c t.1
    have k := t.2 a ha.1
    exact unique a ha.1 (by grind only)
  have h : Governance.Conforms R calls x star r gs read :=
    ⟨u,d,fun a b ha hb ne => (ne ((only a ha).trans (only b hb).symm)).elim⟩
  exact ⟨h,(issued_without_finite R calls star r gs read ok h rep sel).2⟩

/-- The exact residual obligation concerns only the V-maximal level set. -/
theorem settlement_iff (ok : ¬ Der R (fun _ => False)) (op : OpenCut R)
    (u : Governance.Updated R calls x star r gs read)
    (rep : Represents (gs star) x v) (d : Conforms (gs star) x)
    {c} (sel : M.selected x c) :
    Governance.Conforms R calls x star r gs read ↔
      ∀ a, M.present x a → v a = v c → eventReport r a = eventReport r c := by
  rw [Governance.stop_iff R calls x star r gs read ok op u d]
  have t := ((conforms_iff rep).mp d).2 c sel
  have alive (a : Act) : Governance.Survivor (gs star) x a ↔
      M.present x a ∧ v a = v c := by
    rw [survivor_iff rep]
    constructor
    · intro k
      have l := k.2 c t.1
      have j := t.2 a k.1
      exact ⟨k.1,by grind only⟩
    · exact fun ⟨ha,e⟩ => ⟨ha,fun b hb => by rw [e]; exact t.2 b hb⟩
  constructor
  · exact fun f a ha e => f a c ((alive a).mpr ⟨ha,e⟩) ((alive c).mpr ⟨t.1,rfl⟩)
  · intro f a b ha hb
    obtain ⟨pa,ea⟩ := (alive a).mp ha
    obtain ⟨pb,eb⟩ := (alive b).mp hb
    exact (f a pa ea).trans (f b pb eb).symm

open Verdict.Three Verdict.Three.Act3
/-- The previous sparse chain is a possible log, not a scalar preference. -/
theorem sparse_not_valued :
    ¬ ∃ w, Represents (Governance.Sparse.team ()) 0 w := by
  rintro ⟨w,h⟩
  have bad := transitive h (a := best) (b := lottery) (c := sure)
    True.intro True.intro True.intro (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
  change Governance.Sparse.chain best sure at bad
  simp [Governance.Sparse.chain] at bad
end
end ATI.Reconstruction.HistoricalReversal.Process.Value
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.included
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.transitive
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.tie_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.permits_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.conforms_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.rule_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.scan_top
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.responsive
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.scan_governs
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.survivor_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.issued_without_finite
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.unique_needs_no_settlement
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.settlement_iff
#print axioms ATI.Reconstruction.HistoricalReversal.Process.Value.sparse_not_valued
