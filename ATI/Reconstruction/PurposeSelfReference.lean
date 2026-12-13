import ATI.Reconstruction.PurposeStructure

/-! Actual purpose references, distinct from the referents of conditional
representations (Paper II D21 and L-SRS). A reference points to an existing
full purpose object. Merely representing a sentence does not make it true.
No self-prediction oracle, alternate physical worlds or maximizing rule is used.
-/
namespace ATI.Reconstruction.PurposeSelfReference
open PurposeStructure
universe s t o p q
variable {State : Type s} {Token : Type t} {Outcome : Type o}
variable {Id : Type p} {Reference : Type q} {M : Model State Token Outcome}

structure Registry (M : Model State Token Outcome) (Id : Type p) (Reference : Type q) where
  purpose : Id → Purpose M
  held : State → Id → Prop
  referencePresent : State → Reference → Prop
  denotes : Reference → Id

/-- Epistemic/physical occurrence plus correct reference to an actually held
purpose. No action-outcome occurrence is asserted by this certificate. -/
structure OwnPurpose (R : Registry M Id Reference) (x : State) (reference : Reference) (id : Id) : Prop where
  present : R.referencePresent x reference
  identifies : R.denotes reference = id
  held : R.held x id

def readPurpose (R : Registry M Id Reference) (reference : Reference) : Purpose M :=
  R.purpose (R.denotes reference)

theorem reference_reads_same_full_purpose (R : Registry M Id Reference) (x : State)
    (reference : Reference) (id : Id) (own : OwnPurpose R x reference id) :
    readPurpose R reference = R.purpose id := by
  unfold readPurpose
  rw [own.identifies]

/-- Governance is separately established; it is not inferred from a name or
from holding a representation of the sentence 'I am governed'. -/
theorem reference_preserves_actual_governance (R : Registry M Id Reference) (x : State)
    (reference : Reference) (id : Id) (own : OwnPurpose R x reference id)
    (governs : Governs (R.purpose id) x) : Governs (readPurpose R reference) x := by
  rw [reference_reads_same_full_purpose R x reference id own]
  exact governs

/-- Structural self-inference: evaluate a token under the purpose just read,
then infer it cannot be the system's actual selection. The forbidden verdict
must be proved from that purpose, not assumed as knowledge of the final choice. -/
theorem self_reference_excludes_selection (R : Registry M Id Reference) (x : State)
    (reference : Reference) (id : Id) (own : OwnPurpose R x reference id)
    (governs : Governs (R.purpose id) x) (token : Token)
    (destroys : ¬ (readPurpose R reference).condition x (M.predicts x token)) :
    ¬ M.selected x token :=
  cannot_select_destroying_token _ x
    (reference_preserves_actual_governance R x reference id own governs) token destroys

end ATI.Reconstruction.PurposeSelfReference
