
import LQG.Continuum.EPRLNativeFiveGramTangentGauge
import LQG.Continuum.EPRLNativeRotationGaugeJet

namespace LQG.Continuum.EPRLNativeFiveGramChart
noncomputable section
open LQG.SpinFoam Filter Matrix
open LQG.Continuum.EPRLNativeMixedGroup (boundary_axis_smooth)
open LQG.Continuum.EPRLNativeFluxGramReadout (SameJet)
open scoped Topology Matrix BigOperators
set_option maxHeartbeats 300000

/-- The two actual four-spinor tetrahedral charts with the same
intrinsic five-Gram derivative can be brought to the SAME original
normal first jet by one compact rest-frame group curve. This is the
shared gauge, not one independent rotation per face. -/
theorem actual_four_spinor_common_gauge (X Y:Fin 4→ℝ→Spinor)
    (hbase:∀ i,X i 0=Y i 0)
    (hX:∀ i,DifferentiableAt ℝ (X i) 0) (hY:∀ i,DifferentiableAt ℝ (Y i) 0)
    (huX:∀ i,∀ᶠ t in 𝓝 0,sizeSq (X i t)=1)
    (huY:∀ i,∀ᶠ t in 𝓝 0,sizeSq (Y i t)=1)
    (hShape:∀ k:Fin 5,SameJet (fun t=>fiveGram (fun i=>bloch (X i t)) k)
      (fun t=>fiveGram (fun i=>bloch (Y i t)) k))
    (hb:0<1-(fiveGram (fun i=>bloch (X i 0)) 0)^2)
    (hz2:toCoord (fun i=>bloch (X i 0)) (bloch (X 2 0)) 2≠0)
    (hz3:toCoord (fun i=>bloch (X i 0)) (bloch (X 3 0)) 2≠0):
    ∃ w:V3,∀ i:Fin 4,∀ j:Fin 3,
      HasDerivAt (fun t=>boundaryAxis j (transport (rotationGaugePath w t) (X i t)))
        (deriv (fun t=>boundaryAxis j (Y i t)) 0) 0 := by
  let N:=fun i:Fin 4=>fun t=>bloch (X i t)
  let M:=fun i:Fin 4=>fun t=>bloch (Y i t)
  let dn:=fun i j=>deriv (fun t=>N i t j) 0
  let dm:=fun i j=>deriv (fun t=>M i t j) 0
  have hN(i:Fin 4)(k:Fin 3):HasDerivAt (fun t=>N i t k) (dn i k) 0:=
    (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 (hX i)).hasDerivAt
  have hM(i:Fin 4)(k:Fin 3):HasDerivAt (fun t=>M i t k) (dm i k) 0:=
    (((boundary_axis_smooth k).differentiable (by norm_num) _).comp 0 (hY i)).hasDerivAt
  have hNu(i:Fin 4):∀ᶠ t in 𝓝 0,d (N i t) (N i t)=1:=by
    filter_upwards [huX i] with t ht
    have h:=pauli_coordinate_norm (X i t)
    rw [ht,one_pow] at h
    simpa [d,N,bloch,dotProduct,Fin.sum_univ_three,pow_two] using h
  have hMu(i:Fin 4):∀ᶠ t in 𝓝 0,d (M i t) (M i t)=1:=by
    filter_upwards [huY i] with t ht
    have h:=pauli_coordinate_norm (Y i t)
    rw [ht,one_pow] at h
    simpa [d,M,bloch,dotProduct,Fin.sum_univ_three,pow_two] using h
  obtain ⟨w,hw⟩:=same_five_gram_first_rotation N M dn dm
    (fun i=>by simp [N,M,hbase i]) hN hM hNu hMu hShape hb hz2 hz3
  refine ⟨-w,?_⟩
  intro i j
  have H:=native_rotation_gauge_jet (-w) (X i) (dn i) (hN i) j
  apply H.congr_deriv
  have h:=congrFun (hw i) j
  change dn i j-dm i j=(w ⨯₃ (bloch (X i 0))) j at h
  rw [show ((-w) ⨯₃ bloch (X i 0)) j= -(w ⨯₃ bloch (X i 0)) j by
    fin_cases j <;> simp [cross_apply] <;> ring]
  change dn i j+ -(w ⨯₃ bloch (X i 0)) j=dm i j
  linarith

#print axioms actual_four_spinor_common_gauge
end
end LQG.Continuum.EPRLNativeFiveGramChart
