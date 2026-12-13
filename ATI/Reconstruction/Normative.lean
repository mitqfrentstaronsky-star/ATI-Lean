/-!
An explicit normative layer. Claims describe configurations; they are not their
already evaluated truth values at the current configuration. No rule converts an
obligation into an actual fact. This is a semantic interface, not a choice of a
complete deontic logic for ATI.
The configuration type is NOT asserted to enumerate counterfactual worlds or
all feasible actions. Extensional Claim is a provisional representation, not a
new requirement that T19 prove equivalence over an independently invented space.
-/
namespace ATI.Reconstruction.Normative
universe u

abbrev Claim (Config : Type u) := Config → Prop

structure Layer (Config : Type u) where
  ought : Config → Claim Config → Prop

variable {Config : Type u}

/-- Equivalent content means equivalence on the entire supplied domain. -/
def Equivalent (p q : Claim Config) : Prop := ∀ x, p x ↔ q x

theorem equivalent_claims_equal (p q : Claim Config) (h : Equivalent p q) : p = q := by
  funext x
  exact propext (h x)

theorem ought_equivalent (N : Layer Config) (x : Config) (p q : Claim Config)
    (h : Equivalent p q) : N.ought x p ↔ N.ought x q := by
  rw [equivalent_claims_equal p q h]

/-- Compliance and obligation are separate conditions, even when both hold. -/
def CompliesWith (N : Layer Config) (x : Config) (p : Claim Config) : Prop :=
  N.ought x p ∧ p x

/-- Author-confirmed T19 rule (2026-09-27): separately binding achievement
requirements can be conjoined. This remains explicit on the chosen layer;
it is not a theorem about arbitrary `ought` relations or a factivity rule. -/
def ConjunctionClosed (N : Layer Config) : Prop :=
  ∀ x p q, N.ought x p → N.ought x q → N.ought x (fun y => p y ∧ q y)

end ATI.Reconstruction.Normative
