import ATI.PaperI.ReaderIntegrated

/-!
Concrete deletion, residual paths, articulation components, and vertex cuts
for Paper I's finite undirected graph interface. A minimum cut theorem follows
from the actual separation predicate. Menger's disjoint-path equality is not
asserted here; it requires a separate combinatorial proof.
-/
namespace ATI.PaperI.NetworkCuts

open ATI.PaperI.ReaderIntegrated

variable {Vertex : Type}

structure DeletedGraph (G : FiniteGraph Vertex) where
  removed : List Vertex

def Remaining {G : FiniteGraph Vertex} (D : DeletedGraph G) (v : Vertex) : Prop :=
  v ∈ G.vertices ∧ v ∉ D.removed

def Edge {G : FiniteGraph Vertex} (D : DeletedGraph G)
    (u v : Vertex) : Prop :=
  Remaining D u ∧ Remaining D v ∧ v ∈ G.neighbors u

theorem edge_symmetric {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v : Vertex} (h : Edge D u v) : Edge D v u :=
  ⟨h.2.1, h.1, (G.symmetric u v).mp h.2.2⟩

inductive Path {G : FiniteGraph Vertex} (D : DeletedGraph G)
    (start : Vertex) : Vertex → Prop
  | refl (h : Remaining D start) : Path D start start
  | step {middle endpoint : Vertex} :
      Path D start middle → Edge D middle endpoint → Path D start endpoint

def Reachable {G : FiniteGraph Vertex} (D : DeletedGraph G)
    (u v : Vertex) : Prop := Nonempty (Path D u v)

theorem path_end_remaining {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v : Vertex} (path : Path D u v) : Remaining D v := by
  induction path with
  | refl h => exact h
  | step _ edge _ => exact edge.2.1

theorem path_is_original {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v : Vertex} (path : Path D u v) : Walk G u v := by
  induction path with
  | refl _ => exact Walk.refl
  | step earlier edge ih => exact Walk.step ih edge.2.2

theorem path_trans {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v w : Vertex} (left : Path D u v) (right : Path D v w) :
    Path D u w := by
  induction right with
  | refl _ => exact left
  | step earlier edge ih => exact Path.step ih edge

theorem path_symm {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v : Vertex} (path : Path D u v) : Path D v u := by
  induction path with
  | refl h => exact Path.refl h
  | @step middle endpoint earlier edge ih =>
      exact path_trans D (Path.step (Path.refl edge.2.1)
        (edge_symmetric D edge)) ih

def Component {G : FiniteGraph Vertex} (D : DeletedGraph G)
    (representative : Vertex) : Vertex → Prop :=
  fun v => Reachable D representative v

theorem component_self {G : FiniteGraph Vertex} (D : DeletedGraph G)
    (v : Vertex) (hv : Remaining D v) : Component D v v :=
  ⟨Path.refl hv⟩

theorem distinct_components_of_disconnected
    {G : FiniteGraph Vertex} (D : DeletedGraph G)
    {u v : Vertex} (hv : Remaining D v) (h : ¬ Reachable D u v) :
    Component D u ≠ Component D v := by
  intro same
  have self : Component D v v := component_self D v hv
  rw [← same] at self
  exact h self

def DeletionOf (G : FiniteGraph Vertex) (removed : List Vertex) :
    DeletedGraph G := ⟨removed⟩

def Trivialized {G : FiniteGraph Vertex} (D : DeletedGraph G) : Prop :=
  ∀ u v, Remaining D u → Remaining D v → u = v

def Separates {G : FiniteGraph Vertex} (D : DeletedGraph G) : Prop :=
  ∃ u v, Remaining D u ∧ Remaining D v ∧
    ReaderIntegrated.Reachable G u v ∧ ¬ Reachable D u v

def Disconnects {G : FiniteGraph Vertex} (D : DeletedGraph G) : Prop :=
  Trivialized D ∨ Separates D

def IsVertexCut (G : FiniteGraph Vertex) (removed : List Vertex) : Prop :=
  removed.Nodup ∧ (∀ v, v ∈ removed → v ∈ G.vertices) ∧
    Disconnects (DeletionOf G removed)

def MinimumCutSize (G : FiniteGraph Vertex) (κ : Nat) : Prop :=
  (∃ removed, IsVertexCut G removed ∧ removed.length = κ) ∧
  ∀ removed, IsVertexCut G removed → κ ≤ removed.length

theorem T_CON_fewer_than_minimum_do_not_disconnect
    (G : FiniteGraph Vertex) (κ : Nat) (minimum : MinimumCutSize G κ)
    (removed : List Vertex) (nodup : removed.Nodup)
    (inside : ∀ v, v ∈ removed → v ∈ G.vertices)
    (fewer : removed.length < κ) :
    ¬ Disconnects (DeletionOf G removed) := by
  intro disconnects
  have cut : IsVertexCut G removed := ⟨nodup, inside, disconnects⟩
  exact Nat.not_lt_of_ge (minimum.2 removed cut) fewer

def Articulation (G : FiniteGraph Vertex) (cut : Vertex) : Prop :=
  cut ∈ G.vertices ∧ Separates (DeletionOf G [cut])

theorem T_ART_has_two_remaining_components
    (G : FiniteGraph Vertex) (cut : Vertex)
    (articulation : Articulation G cut) :
    ∃ u v, Remaining (DeletionOf G [cut]) u ∧
      Remaining (DeletionOf G [cut]) v ∧
      ReaderIntegrated.Reachable G u v ∧
      Component (DeletionOf G [cut]) u ≠
        Component (DeletionOf G [cut]) v := by
  rcases articulation.2 with ⟨u, v, hu, hv, original, separated⟩
  exact ⟨u, v, hu, hv, original,
    distinct_components_of_disconnected _ hv separated⟩

theorem chain_middle_is_articulation :
    Articulation chainGraph .middle := by
  constructor
  · simp [chainGraph]
  · refine ⟨.left, .right, ?_, ?_,
      ⟨chainGraph_left_to_right⟩, ?_⟩
    · simp [Remaining, DeletionOf, chainGraph]
    · simp [Remaining, DeletionOf, chainGraph]
    · rintro ⟨path⟩
      have stays_left : ∀ {v},
          Path (DeletionOf chainGraph [.middle]) .left v → v = .left := by
        intro v p
        induction p with
        | refl _ => rfl
        | @step mid endpoint earlier edge ih =>
            subst mid
            cases endpoint <;>
              simp [Edge, Remaining, DeletionOf, chainGraph] at edge
      cases stays_left path

theorem chain_middle_leaves_two_components :
    ∃ u v, Remaining (DeletionOf chainGraph [.middle]) u ∧
      Remaining (DeletionOf chainGraph [.middle]) v ∧
      ReaderIntegrated.Reachable chainGraph u v ∧
      Component (DeletionOf chainGraph [.middle]) u ≠
        Component (DeletionOf chainGraph [.middle]) v :=
  T_ART_has_two_remaining_components chainGraph .middle
    chain_middle_is_articulation

theorem walk_survives_empty_deletion
    (G : FiniteGraph Vertex) {u v : Vertex}
    (hu : u ∈ G.vertices) (path : Walk G u v) :
    Path (DeletionOf G []) u v := by
  induction path with
  | refl => exact Path.refl ⟨hu, by simp [DeletionOf]⟩
  | @step middle endpoint earlier edge ih =>
      have middleIn := (path_end_remaining (DeletionOf G []) ih).1
      have endpointIn := G.neighbor_mem middle endpoint edge
      exact Path.step ih ⟨⟨middleIn, by simp [DeletionOf]⟩,
        ⟨endpointIn, by simp [DeletionOf]⟩, edge⟩

theorem empty_deletion_never_separates (G : FiniteGraph Vertex) :
    ¬ Separates (DeletionOf G []) := by
  rintro ⟨u, v, hu, _, ⟨path⟩, disconnected⟩
  exact disconnected ⟨walk_survives_empty_deletion G hu.1 path⟩

theorem chain_empty_deletion_does_not_disconnect :
    ¬ Disconnects (DeletionOf chainGraph []) := by
  intro disconnected
  rcases disconnected with trivial | separated
  · have hleft : Remaining (DeletionOf chainGraph []) .left := by
      simp [Remaining, DeletionOf, chainGraph]
    have hright : Remaining (DeletionOf chainGraph []) .right := by
      simp [Remaining, DeletionOf, chainGraph]
    have bad := trivial .left .right hleft hright
    cases bad
  · exact empty_deletion_never_separates chainGraph separated

theorem chain_middle_is_vertex_cut :
    IsVertexCut chainGraph [.middle] := by
  refine ⟨by simp, ?_, Or.inr chain_middle_is_articulation.2⟩
  intro v hv
  simp only [List.mem_singleton] at hv
  subst v
  simp [chainGraph]

theorem chain_minimum_vertex_cut_size_one :
    MinimumCutSize chainGraph 1 := by
  constructor
  · exact ⟨[.middle], chain_middle_is_vertex_cut, rfl⟩
  · intro removed cut
    cases removed with
    | nil =>
        exact False.elim (chain_empty_deletion_does_not_disconnect cut.2.2)
    | cons v rest =>
        simp

/-! Concrete simple routes and their internal-vertex disjointness. These
    replace the former unstructured `Prop` Menger certificate. The max-flow /
    min-cut equality is a separate combinatorial theorem and is not assumed. -/

def Consecutive (vertices : List Vertex) (u v : Vertex) : Prop :=
  ∃ before after, vertices = before ++ u :: v :: after

structure SimpleRoute (G : FiniteGraph Vertex) (u v : Vertex) where
  vertices : List Vertex
  starts : vertices.head? = some u
  ends : vertices.getLast? = some v
  nodup : vertices.Nodup
  inside : ∀ x, x ∈ vertices → x ∈ G.vertices
  edges : ∀ x y, Consecutive vertices x y → y ∈ G.neighbors x

def InternallyDisjoint {G : FiniteGraph Vertex} {u v : Vertex}
    (left right : SimpleRoute G u v) : Prop :=
  ∀ x, x ≠ u → x ≠ v → x ∈ left.vertices → x ∉ right.vertices

structure DisjointRouteFamily (G : FiniteGraph Vertex) (u v : Vertex) where
  routes : List (SimpleRoute G u v)
  pairwise : ∀ p q, p ∈ routes → q ∈ routes → p ≠ q →
    InternallyDisjoint p q

def routeAvoids {G : FiniteGraph Vertex} {u v : Vertex}
    (route : SimpleRoute G u v) (removed : List Vertex) : Prop :=
  ∀ x, x ∈ route.vertices → x ∉ removed

end ATI.PaperI.NetworkCuts
