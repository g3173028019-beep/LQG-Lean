import LQG.Geometry.HighValenceRealHaar
import LQG.Geometry.ProjectionReflectionDet
import LQG.Geometry.HighValenceFusionPaths
import LQG.Geometry.ActualVolume

namespace LQG.Geometry.PhysicalGaussVolumeKernel
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.HighValenceHaarRank (allProjector fixedSpace fixed_projection)
open LQG.Geometry.HighValenceRealHaar (P_herm P_idem P_real P_commutes)
open LQG.Geometry.VertexJointGaussRank (P_range)
open LQG.Geometry.ProjectionReflectionDet (reflection_det)
open LQG.Geometry.HighValenceFusionPaths (paths labels arbitrary_valence_rank)
variable {ι:Type} [Fintype ι] [LinearOrder ι]

theorem odd_physical_kernel (n:ι→ℕ) (T:ι→V) (hodd:Odd ((paths (labels n)).count 0)) :
    ∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ actualQ n T*ᵥv=0 := by
  let P:=allProjector n
  let Q:=actualQ n T
  let A:=Q*P+(1-P)
  have hP:Pᴴ=P := P_herm n
  have hP2:P*P=P := P_idem n
  have hQ:Qᴴ=Q := actual_herm n T
  have hcomm:Q*P=P*Q := P_commutes n Q hQ (fun v hv=>actual_preserves_gauss n T v hv)
  have hPQP:P*(Q*P)=Q*P := by rw [←mul_assoc,←hcomm,mul_assoc,hP2]
  have hA:Aᴴ=A := by
    unfold A
    rw [conjTranspose_add,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hP,hQ,←hcomm]
  have hAc:cjM A=(1-(2:ℂ) •P)*A := by
    have hcP:cjM P=P := P_real n
    have hcQ:cjM Q=-Q := actual_imaginary n T
    unfold A
    rw [map_add,map_mul,map_sub,map_one,hcP,hcQ,neg_mul,sub_mul,one_mul,smul_mul_assoc,mul_add,hPQP,mul_sub,mul_one,hP2,sub_self,add_zero,two_smul]
    abel
  have hdetReal:star A.det=A.det := by rw [←Matrix.det_conjTranspose,hA]
  have hdetMap:star A.det=(cjM A).det := (starRingEnd ℂ).map_det A
  have hdet:(cjM A).det=A.det := hdetMap.symm.trans hdetReal
  have hr:=reflection_det P (fixedSpace n) (fixed_projection n)
  have ho:Odd (Module.finrank ℂ (fixedSpace n)) := by rwa [arbitrary_valence_rank]
  rw [ho.neg_one_pow] at hr
  have hneg:A.det=-A.det := by
    calc
      _=(cjM A).det:=hdet.symm
      _=_ := by rw [hAc,Matrix.det_mul,hr,neg_one_mul]
  have hzero:A.det=0 := by linear_combination (1/2:ℂ)*hneg
  obtain ⟨v,hv,hAv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hAP:(1-P)*A=1-P := by
    unfold A
    rw [mul_add,sub_mul,one_mul,hPQP,sub_self,zero_add,sub_mul,one_mul,mul_sub,mul_one,hP2,sub_self,sub_zero]
  have hrest:(1-P)*ᵥv=0 := by rw [←hAP,←mulVec_mulVec,hAv,mulVec_zero]
  have hvP:P*ᵥv=v := by have h:=hrest;rw [sub_mulVec,one_mulVec,sub_eq_zero] at h;exact h.symm
  have hvP' : allProjector n*ᵥv=v := hvP
  have hg:gauss (geomLegs n) v := by simpa only [hvP'] using P_range n v
  change (Q*P+(1-P))*ᵥv=0 at hAv
  rw [add_mulVec,←mulVec_mulVec,hvP,hrest,add_zero] at hAv
  exact ⟨v,hv,hg,hAv⟩

theorem odd_physical_volume_zero (κ:ℝ) (n:ι→ℕ) (T:ι→V) (hodd:Odd ((paths (labels n)).count 0)) :
    ∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ Vop κ n T*ᵥv=0 ∧ Vinv κ n T*ᵥv=0 := by
  obtain ⟨v,hv,hg,hq⟩:=odd_physical_kernel n T hodd
  refine ⟨v,hv,hg,?_,inverse_zero κ n T v hq⟩
  have h:=V_eigen κ n T v 0 (by simpa using hq)
  simpa [shape] using h

#print axioms odd_physical_kernel
#print axioms odd_physical_volume_zero
end
end LQG.Geometry.PhysicalGaussVolumeKernel
