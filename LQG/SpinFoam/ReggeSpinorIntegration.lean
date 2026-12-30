import LQG.SpinFoam.StationaryFaceTransfer
import LQG.SpinFoam.FixedStationary

/-! All ten genuine CP¹ integrations at fixed Lorentzian Regge group frames,
including their physical spin dimension prefactors, for common large-spin
scaling. The result is not yet a stationary-phase theorem for integration of
the remaining four noncompact group matrices, even on these data. -/
namespace LQG.SpinFoam.Laplace
open Complex Filter MeasureTheory Finset
open scoped BigOperators Topology
noncomputable section

def fixedIntegrated (γ:ℝ) (D:VertexDatum) (m:ℕ):ℂ:=∫u:Face→ℂ,∏e:Face,
  (coherentPhase γ*(↑(D.twoSpin e*m)+1))*chartDensity γ (D.twoSpin e*m) (D.frame e.1.1) (D.frame e.1.2)
    (D.front e) (D.back e) (u e)
def angularTransfer (γ:ℝ) (D:VertexDatum):ℂ:=∏ e:Face,coherentPhase γ*transmission γ (logRatio D e)

theorem ten_integrated_asymptotic (γ:ℝ) (D:VertexDatum) (hn:∀f,0<D.twoSpin f)
    (hmax:rate D=1) (hg:spinorCritical D) : Tendsto
    (fun m:ℕ=>(vertexKernel γ D m)⁻¹*fixedIntegrated γ D m) atTop (𝓝 (angularTransfer γ D)) := by
  let C (e:Face) (m:ℕ):ℂ:=eprlIntegrand γ (D.twoSpin e*m) (D.frame e.1.1) (D.frame e.1.2) (D.z e) (D.front e) (D.back e)
  let P (e:Face) (m:ℕ):ℂ:=coherentPhase γ*(↑(D.twoSpin e*m)+1)*∫u:ℂ,chartDensity γ (D.twoSpin e*m)
    (D.frame e.1.1) (D.frame e.1.2) (D.front e) (D.back e) u
  have per(e:Face) : Tendsto (fun m:ℕ=>(C e m)⁻¹*P e m) atTop (𝓝 (coherentPhase γ*transmission γ (logRatio D e))) := by
    have sat:= (faceRatio_saturated D e).mpr ((rate_eq_one D).mp hmax e (hn e).ne')
    have along:Tendsto (fun m:ℕ=>D.twoSpin e*m) atTop atTop := by
      apply tendsto_atTop_mono (fun m=>show m≤D.twoSpin e*m from Nat.le_mul_of_pos_left _ (hn e)) tendsto_id
    exact (stationary_face_asymptotic (D.nonzero e) (D.unitFront e) (D.unitBack e) sat (hg e) γ).comp along
  have H:=tendsto_finsetProd Finset.univ (fun e _=>per e)
  apply H.congr'
  exact Eventually.of_forall (fun m=>by
    change (∏e:Face,(C e m)⁻¹*P e m)=(vertexKernel γ D m)⁻¹*fixedIntegrated γ D m
    rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib]
    congr 1
    unfold fixedIntegrated
    rw [integral_fintype_prod_volume_eq_prod (fun e:Face=>fun u:ℂ=>(coherentPhase γ*(↑(D.twoSpin e*m)+1))*
      chartDensity γ (D.twoSpin e*m) (D.frame e.1.1) (D.frame e.1.2) (D.front e) (D.back e) u)]
    simp only [P,integral_const_mul])

theorem transfer_modulus_sq (γ r:ℝ) : ‖coherentPhase γ*transmission γ r‖^2=
    1/(1+(1+γ^2)*Real.sinh r^2) := by
  have den : ‖(↑(Real.cosh r):ℂ)+(γ:ℂ)*↑(Real.sinh r)*I‖^2=1+(1+γ^2)*Real.sinh r^2 := by
    rw [←normSq_eq_norm_sq];simp only [normSq_apply,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      I_re,I_im,mul_zero,zero_mul,mul_one,zero_sub,sub_zero,zero_add,add_zero]
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  simp only [transmission,norm_mul,coherentPhase_norm,norm_div,norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    mul_pow,div_pow,den,inv_pow]
  field_simp [Real.pi_ne_zero]

theorem transfer_nonzero (γ r:ℝ):coherentPhase γ*transmission γ r≠0 := by
  intro H;have hh:=transfer_modulus_sq γ r;rw [H,norm_zero,zero_pow (by decide)] at hh
  have hp:0<1/(1+(1+γ^2)*Real.sinh r^2):=by positivity
  linarith

#print axioms ten_integrated_asymptotic
#print axioms transfer_modulus_sq
#print axioms transfer_nonzero
end
end LQG.SpinFoam.Laplace
