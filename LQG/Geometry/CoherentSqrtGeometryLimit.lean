import LQG.Geometry.CoherentGraspMeanSquare
import LQG.Geometry.GaussSpectralTransfer

namespace LQG.Geometry.CoherentSqrtGeometryLimit
noncomputable section
open Matrix Complex Filter
open scoped MatrixOrder ComplexOrder Topology
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentGraspTransition (Q)
open LQG.Geometry.CoherentProjectedIntegral (Q_herm)
open LQG.Geometry.CoherentAreaScale (normalized)
open LQG.Geometry.CoherentGraspMeanSquare
open LQG.Geometry.CFCGeometryEnergy
open LQG.Geometry.CoherentHaarNorm (pairedSpins)

def scaledQ (n:ℕ) : Mat (SpinBasis (pairedSpins n n)) := (((n:ℝ)^3)⁻¹:ℝ) • Q n

theorem scaled_herm (n:ℕ) : (scaledQ n).IsHermitian := by
  unfold scaledQ
  rw [Matrix.IsHermitian,conjTranspose_smul,Q_herm]
  simp

theorem centered_linear (n:ℕ) : qCentered n=(scaledQ n-classical • (1:Mat (SpinBasis (pairedSpins n n))))*ᵥnormalized n := by
  rw [scaledQ,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
  change qCentered n=(((↑(((n:ℝ)^3)⁻¹):ℂ)) • (Q n*ᵥnormalized n)-(classical:ℂ) •normalized n)
  unfold qCentered
  push_cast
  rfl

def sqrtError (n:ℕ) : SpinBasis (pairedSpins n n)→ℂ :=
  cfc (fun x:ℝ=>Real.sqrt |x|) (scaledQ n)*ᵥnormalized n-(Real.sqrt classical:ℂ) •normalized n

theorem sqrt_error_cfc (n:ℕ) : sqrtError n=(scaled_herm n).cfc (fun x=>Real.sqrt |x|-Real.sqrt classical)*ᵥnormalized n := by
  unfold sqrtError
  have hf : Continuous (fun x:ℝ=>Real.sqrt |x|) := by fun_prop
  have hg : Continuous (fun _ : ℝ => Real.sqrt classical) := continuous_const
  rw [←(scaled_herm n).cfc_eq,cfc_sub _ _ (scaledQ n) hf.continuousOn hg.continuousOn,
    cfc_const (Real.sqrt classical) (scaledQ n) (scaled_herm n).isSelfAdjoint]
  rw [sub_mulVec,Algebra.algebraMap_eq_smul_one,smul_mulVec,one_mulVec]
  rfl

theorem linear_cfc (n:ℕ) :
    (scaled_herm n).cfc (fun x=>(x-classical)/Real.sqrt classical)*ᵥnormalized n=((Real.sqrt classical)⁻¹:ℝ) •qCentered n := by
  rw [←(scaled_herm n).cfc_eq]
  have h : (fun x:ℝ=>(x-classical)/Real.sqrt classical)=fun x=>(Real.sqrt classical)⁻¹*(x-classical) := by funext x;ring
  have hf : Continuous (fun x:ℝ=>x-classical) := by fun_prop
  have hself := (scaled_herm n).isSelfAdjoint
  rw [h,cfc_const_mul _ _ (scaledQ n) hf.continuousOn,
    cfc_sub (fun x:ℝ=>x) (fun _=>classical) (scaledQ n) continuous_id.continuousOn continuous_const.continuousOn,
    cfc_id' ℝ (scaledQ n) hself,cfc_const classical (scaledQ n) hself,
    Algebra.algebraMap_eq_smul_one,smul_mulVec,centered_linear]

theorem real_smul_energy {m:Type} [Fintype m] (r:ℝ) (v:m→ℂ) : energy (r •v)=r^2*energy v := by
  change energy ((r:ℂ) •v)=_
  unfold energy
  simp only [star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,dotProduct_smul,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

theorem sqrt_energy_bound (n:ℕ) : energy (sqrtError n)≤ classical⁻¹*energy (qCentered n) := by
  rw [sqrt_error_cfc]
  calc
    _ ≤ energy ((scaled_herm n).cfc (fun x=>(x-classical)/Real.sqrt classical)*ᵥnormalized n) := sqrt_cfc_energy_bound _ _ classical_pos _
    _ = _ := by rw [linear_cfc,real_smul_energy,inv_pow,Real.sq_sqrt classical_pos.le]

theorem sqrt_energy_nonneg (n:ℕ) : 0≤ energy (sqrtError n) := by
  have h:=dotProduct_star_self_nonneg (sqrtError n)
  simpa [energy] using (Complex.le_def.mp h).1

theorem sqrt_limit : Tendsto (fun n:ℕ=>energy (sqrtError (n+2))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n=>sqrt_energy_nonneg _) (fun n=>sqrt_energy_bound _)
  simpa only [mul_zero] using mean_square_limit.const_mul classical⁻¹

#print axioms centered_linear
#print axioms sqrt_energy_bound
#print axioms sqrt_limit
end
end LQG.Geometry.CoherentSqrtGeometryLimit
