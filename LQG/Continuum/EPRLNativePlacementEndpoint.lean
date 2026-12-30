import LQG.Continuum.EPRLNativePlacementCK

namespace LQG.Continuum.EPRLNativePlacementEndpoint
noncomputable section
open LQG.Continuum.EPRLNativePlacementPrincipal
open LQG.Continuum.EPRLNativePlacementCK
open LQG.Continuum.EPRLComplexPlacementQuasisolutions.AnalyticRepair
open MeasureTheory
open scoped Matrix BigOperators

def PlacementSolved (optical geometric:Jet→Matrix (Fin 4) (Fin 4) ℂ)
    (source:Jet→X) (phi:X→X) (U:Set X) : Prop :=
  IsOpen U ∧ 0∈U ∧ AnalyticOnNhd ℂ phi U ∧ jetAt phi 0=initialJet ∧
  (∀ x∈U,x 0=0→phi x=x ∧ first phi x 0=direction 0) ∧
  (∀ x∈U,(cPrincipal optical geometric (jetAt phi x)).det≠0 ∧
    cPrincipal optical geometric (jetAt phi x) *ᵥ second phi x 0 0+source (jetAt phi x)=0)

section Interior
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [HasContDiffBump Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (mu:Measure Y) [IsFiniteMeasureOnCompacts mu] [Measure.IsOpenPosMeasure mu]
variable {S M P K W I : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup K] [AddCommGroup W]

/-- Explicit unresolved analytic interfaces of the archived original
microscopic stationary branch. These are not asserted to have been
kernel constructed. In particular the original shape/optic stationary
variables, coefficient expansion of that ACTUAL force, and compact
metric-test quadrature are separate from abstract CK existence. The
fields are indexed by the already solved physical placement, and the
only target property is proved below, not assumed. -/
structure OriginalBranchData
    (phi:X→X) (L:ℕ) (mu:Measure Y)
    [IsFiniteMeasureOnCompacts mu] [Measure.IsOpenPosMeasure mu]
    (S M P K W I:Type*)
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup K] [AddCommGroup W] where
  startingState:S
  leadingPlacement:S→X→X
  initialLeading:leadingPlacement startingState=phi
  eliminatedOriginalStationarity:S→Prop
  initialEliminated:eliminatedOriginalStationarity startingState
  physicalCompactCoeff:S→ℕ→M
  originalUpdate:S→ℕ→P→K→S
  updateLeading:∀ s n p k,leadingPlacement (originalUpdate s n p k)=leadingPlacement s
  updateEliminated:∀ s n p k,eliminatedOriginalStationarity s→
    eliminatedOriginalStationarity (originalUpdate s n p k)
  ward:M→+W
  placementLinearization:P→+M
  linearizedEinstein:K→+M
  externalLinearPlacementCK:Function.Surjective (ward.comp placementLinearization)
  externalConservedEinsteinSolve:∀ q:M,ward q=0→∃ k:K,linearizedEinstein k=q
  lowerCoeffUnchanged:∀ s n p k j,j<n→
    physicalCompactCoeff (originalUpdate s n p k) j=physicalCompactCoeff s j
  currentCoeffIdentity:∀ s n p k,physicalCompactCoeff (originalUpdate s n p k) n=
    physicalCompactCoeff s n+placementLinearization p+linearizedEinstein k
  nativeMesh:ℝ→Finset (I×Rod)
  physicalSite:ℝ→I→Y
  originalAcousticForce:S→ℝ→I×Rod→ℂ
  localForceCoeff:S→ℕ→Y→Rod→ℂ
  actualStationaryExpansion:∀ s,eliminatedOriginalStationarity s→
    LocalExpansion nativeMesh physicalSite (originalAcousticForce s) (localForceCoeff s) (L+4)
  coeffContinuous:∀ s j a,Continuous (fun y=>localForceCoeff s j y a)
  compactReadout:
    ∀ s,eliminatedOriginalStationarity s→(∀ n≤L,physicalCompactCoeff s n=0)→
      ∀ j≤L+4,(∀ k<j,∀ y a,localForceCoeff s k y a=0)→
      ∀ (y:Y)(a:Rod)(b:ContDiffBump y),
        Nonempty (ReadoutData nativeMesh physicalSite (originalAcousticForce s)
          (localForceCoeff s) j L
          (fun z=>evaluateRods (metricDualTest (localForceCoeff s j) a b z))
          ((∫ z,b z*‖localForceCoeff s j z a‖^2 ∂mu:ℝ):ℂ))

/-- The original finite-order recursion preserves the EXACT eliminated
stationarity and cancels all unrescaled compact variational coefficients
through order L. The archived actual readout theorem then proves, rather
than assumes, the uniform literal acoustic O(h^(L+5)) residual. -/
theorem original_branch_fixed_order_residual
    {phi:X→X} {L:ℕ} (d:OriginalBranchData phi L mu S M P K W I) :
    ∃ s:S,d.eliminatedOriginalStationarity s ∧ d.leadingPlacement s=phi ∧
      (∀ j≤L,d.physicalCompactCoeff s j=0) ∧
      UniformResidual d.nativeMesh (d.originalAcousticForce s) (L+5) := by
  let T:Type _ := {s:S // d.eliminatedOriginalStationarity s ∧ d.leadingPlacement s=phi}
  let F (s:T) (n:ℕ):M := d.physicalCompactCoeff s.1 n
  let update (s:T) (n:ℕ) (p:P) (k:K):T :=
    ⟨d.originalUpdate s.1 n p k,⟨d.updateEliminated _ _ _ _ s.2.1,
      (d.updateLeading _ _ _ _).trans s.2.2⟩⟩
  have hl : ∀ s:T,∀ n p k j,j<n→F (update s n p k) j=F s j := by
    intro s n p k j hj
    exact d.lowerCoeffUnchanged _ _ _ _ _ hj
  have hc : ∀ s:T,∀ n p k,F (update s n p k) n=F s n+d.placementLinearization p+d.linearizedEinstein k := by
    intro s n p k
    exact d.currentCoeffIdentity _ _ _ _
  obtain ⟨s,hs⟩ := finite_order_recursion F update d.ward d.placementLinearization d.linearizedEinstein
    d.externalLinearPlacementCK d.externalConservedEinsteinSolve hl hc
    (⟨d.startingState,⟨d.initialEliminated,d.initialLeading⟩⟩:T) (L+1)
  have hz : ∀ j≤L,d.physicalCompactCoeff s.1 j=0 := by
    intro j hj
    exact hs j (by omega)
  refine ⟨s.1,s.2.1,s.2.2,hz,?_⟩
  exact actual_interior_residual mu L (d.actualStationaryExpansion s.1 s.2.1)
    (d.coeffContinuous s.1) (d.compactReadout s.1 s.2.1 hz)

/-- Combined explicit endpoint for arbitrary FIXED L. The actual
native nonlinear complex placement is constructed using the external
standard CK interface and proved actual noncharacteristic principal.
For every original analytically supplied branch at that placement the
same local exact stationarity is retained and the actual pointwise
acoustic residual follows by the proved finite-order recursion and
actual dual-readout lemma. No existence claim is made for a branch
whose original microscopic coefficient/readout inputs are not supplied. -/
theorem actual_ck_to_fixed_order_residual
    (CK:ComplexAnalyticCK)
    (optical geometric:Jet→Matrix (Fin 4) (Fin 4) ℂ) (source:Jet→X)
    (regge0:Matrix (Fin 4) (Fin 4) ℝ)
    (hOpt:∀ i j,(opticalRect i j).Contains (optical initialJet i j))
    (hReg:∀ i j,|regge0 i j-(reggeMid i j:ℝ)|≤(reggeRad i j:ℝ))
    (hReal:∀ i j,geometric initialJet i j=(regge0 i j:ℂ))
    (hO:∀ i j,AnalyticAt ℂ (fun J=>optical J i j) initialJet)
    (hG:∀ i j,AnalyticAt ℂ (fun J=>geometric J i j) initialJet)
    (hS:∀ i,AnalyticAt ℂ (fun J=>source J i) initialJet) :
    ∃ (phi:X→X) (U:Set X),PlacementSolved optical geometric source phi U ∧
      ∀ (L:ℕ) (d:OriginalBranchData phi L mu S M P K W I),
        ∃ s:S,d.eliminatedOriginalStationarity s ∧ d.leadingPlacement s=phi ∧
          (∀ j≤L,d.physicalCompactCoeff s j=0) ∧
          UniformResidual d.nativeMesh (d.originalAcousticForce s) (L+5) := by
  obtain ⟨phi,U,hU,hzero,hphi,hjet,hdata,heq⟩ :=
    actual_native_complex_placement CK optical geometric source regge0 hOpt hReg hReal hO hG hS
  refine ⟨phi,U,⟨hU,hzero,hphi,hjet,hdata,heq⟩,?_⟩
  intro L d
  exact original_branch_fixed_order_residual mu d

#print axioms original_branch_fixed_order_residual
#print axioms actual_ck_to_fixed_order_residual
end Interior
end
end LQG.Continuum.EPRLNativePlacementEndpoint
