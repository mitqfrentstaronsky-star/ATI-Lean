import MaxReader
namespace ATI.FourScore.Empirical
open Origin
variable {V : Reader}

/-- Apply the same change of scale and known offset to both amounts
    and to the forecast. No slope for the unit pair is specified. -/
def UnitChange (V : Reader) : Prop :=
  ∀ a d : Rat, 0 ≤ a → 0 ≤ d → pair V a (a+d) = a + d * pair V 0 1

def Noncollapse (V : Reader) : Prop :=
  pair V 0 1 ≠ 0 ∧ pair V 0 1 ≠ 1

theorem exact_atom (c : Audit2 V) (a : Rat) (ha : 0 ≤ a) : V.run (atom a) = a := by
  obtain ⟨⟨_,l⟩,⟨_,u⟩⟩ := c.sure a ha
  grind only

/- Adapted from T19OriginAudit.bracket_above and tie_from_errors,
   with only the masked tests available. -/
theorem upper_bracket (c : Audit2 V) {X Z : Profile} (hx : Simple X) (hz : Simple Z)
    {a : Rat} (ha : V.run X < a) :
    V.run (half X Z) ≤ V.run (half (atom a) Z) ∧
    V.run (half (atom a) Z) ≤ V.run (half X Z) + (a - V.run X) := by
  have pos := V.range X hx
  obtain ⟨⟨⟨s,x⟩,l⟩,⟨⟨t,y⟩,u⟩⟩ :=
    c.masked X Z a hx hz (by grind only) (by grind only)
  constructor
  · cases t with
    | false => rw [shared_error] at u; grind only
    | true => rw [active_error] at u; grind only
  · cases s with
    | false => rw [shared_error] at l; grind only
    | true => rw [active_error] at l; grind only

private theorem tied_le (c : Audit2 V) {X Y Z : Profile} (hx : Simple X)
    (hy : Simple Y) (hz : Simple Z) (eq : V.run X = V.run Y) :
    V.run (half X Z) ≤ V.run (half Y Z) := by
  apply Classical.byContradiction
  intro no
  let a := V.run X + (V.run (half X Z) - V.run (half Y Z))/2
  have ax : V.run X < a := by unfold a; grind
  have ay : V.run Y < a := by grind only
  have l := (upper_bracket c hx hz ax).1
  have u := (upper_bracket c hy hz ay).2
  unfold a at l u
  grind

theorem tie2 (c : Audit2 V) {X Y Z : Profile} (hx : Simple X)
    (hy : Simple Y) (hz : Simple Z) (eq : V.run X = V.run Y) :
    V.run (half X Z) = V.run (half Y Z) := by
  have l := tied_le c hx hy hz eq
  have u := tied_le c hy hx hz eq.symm
  grind only


theorem unit_inside (c : Audit2 V) (ne : Noncollapse V) :
    0 < pair V 0 1 ∧ pair V 0 1 < 1 := by
  have z : (0:Rat) ≤ 1 := by decide
  have e : half (atom 1) (atom 1) = atom 1 := by
    funext t
    unfold half
    grind
  have bound := upper_bracket c (.one 0 Rat.le_refl) (.one 1 z)
    (a := 1) (by rw [exact_atom c 0 Rat.le_refl]; decide)
  rw [e,exact_atom c 1 z,exact_atom c 0 Rat.le_refl] at bound
  unfold Noncollapse pair at ne
  unfold pair
  grind only

/-- No repeated trials. The four-cell regrouping theorem determines the
    unit-pair coefficient, which the two additional tests leave unspecified. -/
theorem finite_audit (c : Audit2 V) (units : UnitChange V) (ne : Noncollapse V) :
    Audit V := by
  apply audit_of_four
  refine ⟨exact_atom c,?_,?_,?_,fun _ _ _ => tie2 c⟩
  · intro a b ha lt
    have hd : 0 < b-a := by grind only
    have h := units a (b-a) ha (by grind only)
    rw [show a+(b-a)=b by grind only] at h
    have inside := unit_inside c ne
    have l := Rat.mul_pos hd inside.1
    have u := Rat.mul_pos hd (show 0 < 1-pair V 0 1 by grind only)
    rw [show (b-a)*(1-pair V 0 1) = (b-a) - (b-a)*pair V 0 1 by grind] at u
    grind only
  · intro a d ha hd
    have h := units 0 d Rat.le_refl hd
    rw [Rat.zero_add,Rat.zero_add] at h
    rw [units a d ha hd,h]
  · intro d hd
    have h := units 0 d Rat.le_refl hd
    have k := units 0 (2*d) Rat.le_refl (by grind only)
    rw [Rat.zero_add,Rat.zero_add] at h k
    rw [h,k,Rat.mul_assoc]

theorem max_pair {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    pair maxReader a b = max a b := by
  unfold pair
  rw [reads_half (.one _ ha) (.one _ hb),exact_atom max_passes _ ha,exact_atom max_passes _ hb]

theorem max_also_covariant : UnitChange maxReader ∧ ¬ Noncollapse maxReader := by
  have eq : pair maxReader 0 1 = 1 := by
    rw [max_pair Rat.le_refl (by decide)]
    decide
  refine ⟨?_,fun n => n.2 eq⟩
  intro a d ha hd
  rw [eq,Rat.mul_one,max_pair ha (by grind only)]
  change (if a ≤ a+d then a+d else a) = a+d
  rw [ite_eq_left (by grind only)]

#print axioms exact_atom
#print axioms upper_bracket
#print axioms tie2
#print axioms unit_inside
#print axioms finite_audit
#print axioms max_pair
#print axioms max_also_covariant
end ATI.FourScore.Empirical
