import LQG.Geometry.HalfSpinPairCasimir
import LQG.Geometry.AngleSpectral
import LQG.Canonical.HalfGaussCompleteness

namespace LQG.Geometry.HalfSpinAngles
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (K4 C₁₂ cas_as_swap sample basis)
open LQG.Geometry.TetraGrasp (pair eps)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.HalfSpinActual LQG.Geometry.HalfSpinPairCasimir
open LQG.Geometry.AngleMatrix LQG.Geometry.AngleSpectral
open LQG.Canonical.CoarseTetra (pack S Tt physical retained_nonzero)

theorem pair_pack (u v:ℂ) : pairCas (geomLegs n 0) (geomLegs n 1)*ᵥpack u v=pack (-v) (2*v) := by
  unfold pack
  rw [pair_cas_exact]
  funext s
  simp [toState,C₁₂,cas_as_swap,sample,pair,eps]
  ring

theorem pair_S : pairCas (geomLegs n 0) (geomLegs n 1)*ᵥS=(0:ℂ) • S := by
  rw [S,pair_pack]
  funext s
  simp [pack,toState,sample,pair]

theorem pair_Tt : pairCas (geomLegs n 0) (geomLegs n 1)*ᵥTt=(2:ℂ) • Tt := by
  rw [Tt,pair_pack]
  funext s
  simp [pack,toState,sample,pair]
  ring

theorem S_nonzero : S≠0 := by
  intro h
  have he:=congrFun h (![(0:Fin 2),1,0,1]:B)
  norm_num [S,pack,toState,sample,pair,eps,basis,bOf] at he

theorem half_cosValue (z:ℝ) : cosValue 1 1 z=2*z/3-1 := by
  have h : c 1=3/4 := by norm_num [c]
  have hh : 2*Real.sqrt (3/4:ℝ)*Real.sqrt (3/4:ℝ)=3/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤3/4 by norm_num)]
  simp only [cosValue,h,hh]
  ring

def theta : ℝ := Real.arccos (1/3)

theorem angle_S : angle n 0 1*ᵥS=(Real.pi:ℂ) • S := by
  have h := angle_eigen n 0 1 (by decide) (by decide) (by decide) 0 S (by simpa using pair_S)
  simpa [half_cosValue,Real.arccos_neg_one] using h

theorem angle_Tt : angle n 0 1*ᵥTt=(theta:ℂ) • Tt := by
  have h := angle_eigen n 0 1 (by decide) (by decide) (by decide) 2 Tt (by simpa using pair_Tt)
  norm_num [half_cosValue,theta] at h ⊢ <;> exact h

theorem interior_Tt : interior n 0 1*ᵥTt=((Real.pi-theta:ℝ):ℂ) • Tt := by
  have h := interior_eigen n 0 1 (by decide) (by decide) (by decide) 2 Tt (by simpa using pair_Tt)
  norm_num [half_cosValue,theta] at h ⊢ <;> exact h

theorem interior_S : interior n 0 1*ᵥS=0 := by
  simpa [half_cosValue,Real.arccos_neg_one] using
    interior_eigen n 0 1 (by decide) (by decide) (by decide) 0 S (by simpa using pair_S)

/-- All four-half-spin gauge-invariant states decompose into the two angular
 eigenchannels of the actual SU2 pair Casimir, not a selected example. -/
theorem gauss_diagonal (w:B→ℂ) (hw:gauss (geomLegs n) w) :
    ∃ a b:ℂ,w=a • S+b • Tt ∧
      angle n 0 1*ᵥw=((Real.pi:ℂ)*a) • S+((theta:ℂ)*b) • Tt := by
  obtain ⟨u,v,h⟩:=LQG.Canonical.CoarseTetra.Full.spans hw
  have hd : pack u v=(u+v/2) • S+(v/2) • Tt := by
    funext s
    simp [pack,S,Tt,toState,sample,pair]
    ring
  refine ⟨u+v/2,v/2,h.trans hd,?_⟩
  rw [h,hd,mulVec_add,mulVec_smul,mulVec_smul,angle_S,angle_Tt,smul_smul,smul_smul]
  rw [mul_comm (u+v/2) (Real.pi:ℂ),mul_comm (v/2) (theta:ℂ)]

theorem both_channels : S≠0 ∧ Tt≠0 ∧ gauss (geomLegs n) S ∧ gauss (geomLegs n) Tt :=
  ⟨S_nonzero,retained_nonzero,physical.1,physical.2⟩

#print axioms pair_pack
#print axioms angle_S
#print axioms angle_Tt
#print axioms interior_Tt
#print axioms gauss_diagonal
end
end LQG.Geometry.HalfSpinAngles
