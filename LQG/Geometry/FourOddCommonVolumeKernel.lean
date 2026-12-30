import LQG.Geometry.PhysicalGaussVolumeKernel
import LQG.Geometry.FourVolumeRegularizations

namespace LQG.Geometry.FourOddCommonVolumeKernel
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.HighValenceFusionPaths (paths labels)
open LQG.Geometry.PhysicalGaussVolumeKernel (odd_physical_kernel)
open LQG.Geometry.FourVolumeRegularizations

theorem four_odd_common (n:Fin 4→ℕ) (hodd:Odd ((paths (labels n)).count 0)) :
    ∃v:SpinBasis n→ℂ,v≠0 ∧ gauss (geomLegs n) v ∧ g012 n*ᵥv=0 ∧ (∀κ:ℝ,RSvolume κ n*ᵥv=0) ∧ (∀(κ:ℝ) (T:Fin 4→V),Vop κ n T*ᵥv=0) := by
  obtain ⟨v,hv,hg,hQ⟩:=odd_physical_kernel n maximalEmbedding hodd
  rw [Gauss_signed_AL n maximalEmbedding v hg,maximal_sigma] at hQ
  have hq:g012 n*ᵥv=0 := (smul_eq_zero.mp hQ).resolve_left (by norm_num)
  refine ⟨v,hv,hg,hq,?_,?_⟩
  · intro κ
    have h:=RS_four_eigen κ n v 0 hg (by simpa using hq)
    simpa using h
  · intro κ T
    have h:=AL_four_eigen κ n T v 0 hg (by simpa using hq)
    simpa [shape] using h

#print axioms four_odd_common
end
end LQG.Geometry.FourOddCommonVolumeKernel
