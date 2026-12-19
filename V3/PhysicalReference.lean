import V3.ExampleRecord
import V3.OTransfer
namespace ATI.Reconstruction.PhysicalReference
open NoTruncation NormativeDirection T19Closure Coupling OTransfer
noncomputable section
variable {X Y C E G T Pt A Ω H I J : Type}

/-- Alternative encoding of the SAME record only. Distinct trials may have different events. Only local data. No score or equality of aggregates. -/
structure Presentation (es : List E) (w : E → Rat) (p : X → E → Bool) (Y C : Type) where
  tokens : List C
  decode : C → E
  encode : X → Y
  amount : C → Rat
  seen : Y → C → Bool
  once : (tokens.map decode).Nodup
  cover : ∀ e, e ∈ tokens.map decode ↔ e ∈ es
  units : ∀ c ∈ tokens, amount c = w (decode c)
  status : ∀ x c, c ∈ tokens → seen (encode x) c = p x (decode c)

variable {es : List E} {w : E → Rat} {p : X → E → Bool}
def reversed (hs : es.Nodup) (w : E → Rat) (p : X → E → Bool) :
    Presentation es w p X E where
  tokens := es.reverse
  decode := id
  encode := id
  amount := w
  seen := p
  once := by simpa using (List.reverse_perm es).nodup_iff.mpr hs
  cover := by simp
  units := by intros; rfl
  status := by intros; rfl

theorem perm_remaining (f : E → Rat) (b : E → Bool) {xs ys : List E}
    (h : xs.Perm ys) : remaining f b xs = remaining f b ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [remaining,ih]
  | swap x y l => simp only [remaining]; grind only
  | trans _ _ ih jh => exact ih.trans jh

theorem decode_remaining (cs : List C) (dec : C → E) (u : C → Rat) (b : C → Bool)
    (f : E → Rat) (a : E → Bool) (hu : ∀ c ∈ cs, u c = f (dec c))
    (hb : ∀ c ∈ cs, b c = a (dec c)) :
    remaining u b cs = remaining f a (cs.map dec) := by
  induction cs with
  | nil => rfl
  | cons c l ih =>
    rw [List.map_cons,remaining,remaining,hu c List.mem_cons_self,hb c List.mem_cons_self,
      ih (fun t ht => hu t (List.mem_cons_of_mem _ ht))
         (fun t ht => hb t (List.mem_cons_of_mem _ ht))]

theorem flip_read (f : E → Rat) (a : E → Bool) (xs : List E) :
    accumulated f a xs = remaining f (fun e => !(a e)) xs := by
  induction xs with
  | nil => rfl
  | cons e l ih => cases h : a e <;> simp [accumulated,remaining,h,ih]

variable (P : Presentation es w p Y C)
def unpaid (y : Y) := remaining P.amount (P.seen y) P.tokens
def counted (y : Y) := accumulated P.amount (P.seen y) P.tokens

theorem remaining_same (hs : es.Nodup) (x : X) :
    unpaid P (P.encode x) = remaining w (p x) es :=
  (decode_remaining _ _ _ _ _ _ P.units (P.status x)).trans
    (perm_remaining _ _ (PaperI.FiniteMeasure.perm_of_same_occurrences _ _ P.once hs P.cover))

theorem accumulated_same (hs : es.Nodup) (x : X) :
    counted P (P.encode x) = accumulated w (p x) es := by
  unfold counted
  rw [flip_read,flip_read]
  exact (decode_remaining _ P.decode _ _ w (fun e => !(p x e)) P.units
    (fun c hc => congrArg Bool.not (P.status x c hc))).trans
    (perm_remaining _ _ (PaperI.FiniteMeasure.perm_of_same_occurrences _ _ P.once hs P.cover))

theorem all_forecasts_iff (V W : Meter) (g : X → Y) (a : X → Rat) (b : Y → Rat) :
    (∀ d : Law X, estimate W b (push d g) = estimate V a d) ↔ ∀ x, b (g x) = a x := by
  simp only [estimate_mean,pushE]
  constructor
  · intro h x
    simpa only [pointE] using h (point x)
  · intro h d
    exact congrArg (mean d) (funext h)

abbrev record (R : RootReadout X G T Pt E) (Y C : Type) :=
  Presentation R.events.events R.weight
    (FiniteClosureContent.present (HistoricalClosure.closureFrame R.context)) Y C

variable (R : RootReadout X G T Pt E) (B : record R Y C)
theorem recoded_ought :
    R.N.ought R.x (fun x => unpaid B (B.encode x) = 0) := by
  simp only [remaining_same B R.events.nodup]
  exact root_norm R

theorem recoded_estimate (V W : Meter) (d : Law X) :
    estimate W (unpaid B) (push d B.encode) = estimate V (rootRemaining R) d :=
  (all_forecasts_iff V W _ _ _).mpr (remaining_same B R.events.nodup) d

theorem reject_wrong_reading (V W : Meter) (f : Y → Rat) (x : X)
    (bad : f (B.encode x) ≠ unpaid B (B.encode x)) :
    estimate W f (push (point x) B.encode) ≠ estimate V (rootRemaining R) (point x) := by
  rw [← recoded_estimate R B V W]
  simpa only [estimate_mean,pushE,pointE] using bad

open NoTruncationTrace
def reweighted : RootReadout Nat Unit Nat Nat Event :=
  { (readout false) with
    weight := fun _ => 9
    positive := fun _ _ => by change (0:Rat) < 9; decide +kernel
    numericalPositive := fun _ _ => by decide +kernel }

theorem same_zero :
    (fun y => rootRemaining reweighted y = 0) =
    (fun y => rootRemaining (readout false) y = 0) := by
  funext y
  unfold rootRemaining
  rw [remaining_zero_iff _ _ _ reweighted.numericalPositive,
      remaining_zero_iff _ _ _ (readout false).numericalPositive]
  rfl

theorem indistinguishable_claim :
    (readout false).N.ought (readout false).x (fun y => rootRemaining reweighted y = 0) ∧
    rootRemaining (readout false) 0 = 6 ∧ rootRemaining reweighted 0 = 9 := by
  rw [same_zero]
  refine ⟨root_norm _,?_⟩
  have hf : FiniteClosureContent.present (HistoricalClosure.closureFrame (context false)) 0 ((),false) = false := by
    cases h : FiniteClosureContent.present (HistoricalClosure.closureFrame (context false)) 0 ((),false)
    · rfl
    · have bad := (FiniteClosureContent.present_iff _ _ _).mp h
      change 1 ≤ 0 at bad
      omega
  let a := FiniteClosureContent.present (HistoricalClosure.closureFrame (context false)) 0
  change remaining weight a [((),false)] = 6 ∧ remaining (fun _ => 9) a [((),false)] = 9
  simp only [a,remaining,hf]
  decide +kernel
end
end ATI.Reconstruction.PhysicalReference
