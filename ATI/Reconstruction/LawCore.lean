import ATI.Reconstruction.NeutralCore
namespace ATI.Reconstruction.Coupling
open T19Closure EstimateFix.Conditional
noncomputable section
open Classical
variable {X Y A B : Type}
abbrev Rows (X : Type) := List (X × Rat)
def E (w : Rows X) (f : X → Rat) : Rat := avg w Prod.snd (fun i => f i.1)
theorem cons (x : X) (p : Rat) (w : Rows X) (f : X → Rat) :
    E ((x,p)::w) f = p * f x + E w f := rfl
theorem cat (v w : Rows X) (f : X → Rat) :
    E (v ++ w) f = E v f + E w f := by
  induction v with
  | nil => change E w f = 0 + E w f; grind
  | cons a v ih => cases a; rw [List.cons_append, cons,cons,ih]; grind
theorem constE (w : Rows X) (c : Rat) :
    E w (fun _ => c) = mass w Prod.snd * c := by
  induction w with
  | nil => change (0:Rat) = 0*c; grind
  | cons a w ih =>
    obtain ⟨x,p⟩ := a
    rw [cons,ih]
    change _ = (p + mass w Prod.snd)*c
    grind

structure Law (X : Type) where
  rows : Rows X
  norm : mass rows Prod.snd = 1
  pos : ∀ i ∈ rows, 0 ≤ i.2

def mean (d : Law X) := E d.rows
theorem fixed (d : Law X) (c : Rat) : mean d (fun _ => c) = c := by
  rw [mean,constE,d.norm]; grind

def mixRows (v : Rows X) (k : X → Law Y) : Rows Y :=
  v.flatMap fun i => (k i.1).rows.map fun j => (j.1, i.2*j.2)

theorem scaled (w : Rows Y) (p : Rat) (f : Y → Rat) :
    E (w.map fun j => (j.1,p*j.2)) f = p * E w f := by
  induction w with
  | nil => change (0:Rat) = p*0; grind
  | cons a w ih => cases a; rw [List.map_cons,cons,cons,ih]; simp; grind

theorem mixE (v : Rows X) (k : X → Law Y) (f : Y → Rat) :
    E (mixRows v k) f = E v (fun x => mean (k x) f) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨x,p⟩ := a
    rw [cons]
    unfold mixRows at *
    rw [List.flatMap_cons,cat,scaled,ih]
    rfl

/-- 两阶段随机过程可展成单表。第二阶段分布允许依赖第一阶段结果。 -/
def mix (d : Law X) (k : X → Law Y) : Law Y where
  rows := mixRows d.rows k
  norm := by
    have h := mixE d.rows k (fun _ => 1)
    simp only [fixed,constE,d.norm] at h
    grind
  pos := by
    intro i hi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact Rat.mul_nonneg (d.pos a ha) ((k a.1).pos b hb)

theorem tower (d : Law X) (k : X → Law Y) (f : Y → Rat) :
    mean (mix d k) f = mean d (fun x => mean (k x) f) := mixE _ _ _

def point (x : X) : Law X := ⟨[(x,1)],by change (1:Rat)+0=1; grind,by
  intro i hi; simp at hi; rw [hi]; change (0:Rat) ≤ 1; decide⟩
theorem pointE (x : X) (f : X → Rat) : mean (point x) f = f x := by
  change 1 * f x + 0 = f x
  grind

def push (d : Law X) (g : X → Y) := mix d (fun x => point (g x))
theorem pushE (d : Law X) (g : X → Y) (f : Y → Rat) :
    mean (push d g) f = mean d (fun x => f (g x)) := by
  unfold push
  rw [tower]
  simp only [pointE]
end
end ATI.Reconstruction.Coupling
