import LQG.Canonical.LorentzianVolumeLimit
/-! On every finite magnetic space the actual (V²+t²ℓ⁶I)⁻¹V converges
as a matrix, not only on some hand-picked eigenvectors, to the true
spectral pseudoinverse. Its positive square root is precisely the
ordered factor previously used in the Lorentzian vertex calculation. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Filter Topology LQG.Geometry.ALFinite LQG.Geometry.HalfSpinActual
open scoped MatrixOrder ComplexOrder
variable {I:Type} [Fintype I] [DecidableEq I]
def pseudo (V:Mat I):Mat I:=cfc (fun x:ℝ=>x⁻¹) V
theorem pseudo_eigen (V:Mat I) (hV:V.IsHermitian) (w:I→ℂ) (s:ℝ) (he:V*ᵥw=(s:ℂ) •w):
    pseudo V*ᵥw=((s⁻¹:ℝ):ℂ) •w:=by
  unfold pseudo;rw [hV.cfc_eq];exact LQG.Geometry.ALVolumeSpectral.function_on_eigen V hV _ w s he
theorem full_matrix_limit (V:Mat I) (hV:V.IsHermitian) {ell:ℝ} (he:0<ell):
    Tendsto (fun t=>trueReg V t ell) (𝓝[>] 0) (𝓝 (pseudo V)):=by
  let U:Mat I:=hV.eigenvectorUnitary
  have hj (j:I):V*ᵥ⇑(hV.eigenvectorBasis j)=((hV.eigenvalues j):ℂ) •⇑(hV.eigenvectorBasis j):=by
    funext k;have hk:=congrFun (hV.mulVec_eigenvectorBasis j) k
    simpa only [Pi.smul_apply,Complex.real_smul,smul_eq_mul] using hk
  have h:Tendsto (fun t=>trueReg V t ell*U) (𝓝[>] 0) (𝓝 (pseudo V*U)):=by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_pi_nhds.mpr;intro j
    change Tendsto (fun t=>(trueReg V t ell*ᵥ⇑(hV.eigenvectorBasis j)) i) _ (𝓝 ((pseudo V*ᵥ⇑(hV.eigenvectorBasis j)) i))
    rw [pseudo_eigen V hV _ _ (hj j)]
    exact tendsto_pi_nhds.mp (true_limit V hV he _ _ (hj j)) i
  have hu:U*star U=1:=Unitary.coe_mul_star_self hV.eigenvectorUnitary
  simpa only [Matrix.mul_assoc,hu,mul_one] using h.mul_const (star U)
theorem root_of_actual_inverse (V:Mat B) (hV:V.IsHermitian):
    cfc Real.sqrt (pseudo V)=invRoot V:=by
  rw [pseudo,←cfc_comp Real.sqrt (fun x:ℝ=>x⁻¹) V hV.isSelfAdjoint
    Real.continuous_sqrt.continuousOn (V.finite_real_spectrum.continuousOn _)]
  rfl
#print axioms full_matrix_limit
#print axioms root_of_actual_inverse
end
end LQG.Canonical.WedgeDynamics
