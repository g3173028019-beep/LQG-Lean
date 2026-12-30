import LQG.Continuum.EPRLNativeSewnTetra

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem actual_tetra_vertex_offsets : ∀ t:TetInc,∀ a∈tetVertices t,
    tetBase t≤a ∧ a<16 ∧ tetBase t &&& (a-tetBase t)=0 := by decide +kernel

theorem translated_rod_phase (q:Torus) (i:RodInc) (t:TetInc) (hi:containsRod t i) :
    basePhase q (rodBase i)=basePhase q (tetBase t)*basePhase q (rodBase i-tetBase t) := by
  have ha:=actual_tetra_vertex_offsets t _ hi.2.1
  change tetBase t≤rodBase i ∧ rodBase i<16 ∧ tetBase t&&&(rodBase i-tetBase t)=0 at ha
  rw [←actual_basePhase_add q _ _ (by omega) (by omega) ha.2.2]
  congr 1
  omega

/-- Local six-rod readout is compared in the actual common tetrahedral
basepoint frame. Once equality of its true four areas and five shape
rows gives the six-rod equality, the original physical normalized
rod register has exact seam equality as well. -/
theorem actual_seam_from_intrinsic_readout (q:Torus) (L:Fin 24→Selected→LocalVector)
    (x:RodInc→ℂ) (z:FullVector)
    (hLocal:∀ f,pullback q f*ᵥz=localReadoutArray L x f)
    (tetraInjective:∀ i j t u,sharedRod i j t u→
      tetraLocalReadout q (localReadoutArray L x) t=tetraLocalReadout q (localReadoutArray L x) u→
      x i/basePhase q (tetBase t)=x j/basePhase q (tetBase u)) :
    ∀ i j t u,sharedRod i j t u→normalizedRod q x i=normalizedRod q x j := by
  intro i j t u h
  have hT := actual_translated_tetra_readout_equal q z t u h.2.2.1
  rw [show (fun f=>pullback q f*ᵥz)=localReadoutArray L x from funext hLocal] at hT
  have hs := tetraInjective i j t u h hT
  unfold normalizedRod
  rw [translated_rod_phase q i t h.1,translated_rod_phase q j u h.2.1,h.2.2.2.1]
  rw [←div_div,←div_div,hs]

/-- Final global metric-image endpoint from the actual native local
Schur losses and intrinsic tetrahedron's physical inverse readout.
The phase equality, every shared slot and rod gluing are deduced,
not separate assumptions of a global metric image. -/
theorem actual_global_metric_nullspace_from_tetra (q:Torus) (Q:Fin 24→LocalQ)
    (L:Fin 24→Selected→LocalVector) (z:FullVector)
    (localNonnegative:∀ f u,0≤localLoss (Q f) u)
    (localKernel:∀ f u,localLoss (Q f) u=0→∃ x,u=L f x)
    (tetraInjective:∀ x:RodInc→ℂ,∀ i j t u,sharedRod i j t u→
      tetraLocalReadout q (localReadoutArray L x) t=tetraLocalReadout q (localReadoutArray L x) u→
      x i/basePhase q (tetBase t)=x j/basePhase q (tetBase u))
    (hz:fullNegativeHermitian (sewnHessian q Q) z=0) :
    ∃ y:RodType→ℂ,z=actualGlobalMetric q L y :=
  actual_global_metric_nullspace q Q L z localNonnegative localKernel
    (fun x h=>actual_seam_from_intrinsic_readout q L x z h (tetraInjective x)) hz

#print axioms actual_seam_from_intrinsic_readout
#print axioms actual_global_metric_nullspace_from_tetra
end
end LQG.Continuum.EPRLNativeSewnIncidence
