import ATI.Reconstruction.FrontierNonAnticipation

/-!
  Evidence, frontier-safe certificates, and P*-relative preference are kept
  distinct.  No arbitrary score is treated as an ATI preference theorem.
-/
namespace ATI.Reconstruction.FrontierSafeCertificate

structure SafeEvidence (Agent Action Referent : Type) where
  act : Action
  reflect : Action
  issuedAt : Nat
  agent : Agent
  frontier : HistoricalFrontier.Frame Agent Referent
  objectLevelDisc : Agent → Nat → Nat → Prop
  currentResource : Nat
  computationBound : Nat

def FrontierSafeAt {Agent Action Referent : Type}
    (E : SafeEvidence Agent Action Referent) : Prop :=
  ∀ k, HistoricalFrontier.HistoricalFrontier E.frontier E.agent E.issuedAt < k →
    ¬ E.objectLevelDisc E.agent E.issuedAt k

inductive CertificateConclusion (Action : Type) where
  | supportsReflect
  | supportsAct
  | unresolved

structure ReflectionCertificate (Agent Action Referent : Type) where
  evidence : SafeEvidence Agent Action Referent
  conclusion : CertificateConclusion Action
  frontierSafe : FrontierSafeAt evidence

def CertificatePrefers
    {Agent Action Referent : Type}
    (C : ReflectionCertificate Agent Action Referent) (a b : Action) : Prop :=
  match C.conclusion with
  | .supportsReflect => a = C.evidence.reflect ∧ b = C.evidence.act
  | .supportsAct => a = C.evidence.act ∧ b = C.evidence.reflect
  | .unresolved => False

def CertificateUnresolved
    {Agent Action Referent : Type}
    (C : ReflectionCertificate Agent Action Referent) : Prop :=
  C.conclusion = .unresolved

structure CertificateRule (Agent Action Referent : Type) where
  premises : SafeEvidence Agent Action Referent → Prop
  conclusion : SafeEvidence Agent Action Referent → CertificateConclusion Action

def Applies
    {Agent Action Referent : Type}
    (R : CertificateRule Agent Action Referent)
    (E : SafeEvidence Agent Action Referent) : Prop :=
  R.premises E ∧ FrontierSafeAt E

def PStarPreference (Action : Type) := Action → Action → Prop

def SoundForPStar
    {Agent Action Referent : Type}
    (R : CertificateRule Agent Action Referent)
    (pstarPref : PStarPreference Action) : Prop :=
  ∀ E, Applies R E →
    match R.conclusion E with
    | .supportsReflect => pstarPref E.reflect E.act
    | .supportsAct => pstarPref E.act E.reflect
    | .unresolved => True

theorem sound_rule_yields_pstar_preference
    {Agent Action Referent : Type}
    (R : CertificateRule Agent Action Referent)
    (pstarPref : PStarPreference Action)
    (sound : SoundForPStar R pstarPref)
    (E : SafeEvidence Agent Action Referent)
    (applies : Applies R E)
    (h : R.conclusion E = .supportsReflect) :
    pstarPref E.reflect E.act := by
  simpa [h] using sound E applies

theorem sound_rule_yields_act_preference
    {Agent Action Referent : Type}
    (R : CertificateRule Agent Action Referent)
    (pstarPref : PStarPreference Action)
    (sound : SoundForPStar R pstarPref)
    (E : SafeEvidence Agent Action Referent)
    (applies : Applies R E)
    (h : R.conclusion E = .supportsAct) :
    pstarPref E.act E.reflect := by
  simpa [h] using sound E applies

theorem safe_evidence_outside_frontier_not_object_prediction
    {Agent Action Referent : Type}
    (E : SafeEvidence Agent Action Referent) (K : Nat)
    (outside : HistoricalFrontier.HistoricalFrontier E.frontier E.agent E.issuedAt < K)
    (safe : FrontierSafeAt E) :
    ¬ E.objectLevelDisc E.agent E.issuedAt K :=
  safe K outside

theorem object_prediction_breaks_frontier_safety
    {Agent Action Referent : Type}
    (E : SafeEvidence Agent Action Referent) (K : Nat)
    (outside : HistoricalFrontier.HistoricalFrontier E.frontier E.agent E.issuedAt < K)
    (objectPrediction : E.objectLevelDisc E.agent E.issuedAt K) :
    ¬ FrontierSafeAt E := by
  intro safe
  exact (safe K outside) objectPrediction

theorem unresolved_has_no_certificate_preference
    {Agent Action Referent : Type}
    (C : ReflectionCertificate Agent Action Referent)
    (h : CertificateUnresolved C) :
    ¬ CertificatePrefers C C.evidence.reflect C.evidence.act := by
  cases hc : C.conclusion with
  | supportsReflect => simp [CertificateUnresolved, hc] at h
  | supportsAct =>
      have bad : False := by simpa [CertificateUnresolved, hc] using h
      exact bad.elim
  | unresolved => simp [CertificatePrefers, hc]

end ATI.Reconstruction.FrontierSafeCertificate
