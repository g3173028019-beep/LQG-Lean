import LQG.SpinFoam.GeometricFace

/-! The two local tetrahedral normals of one Lorentzian stationary face.
The inverse relative frame has eigenvalue r⁻¹ while the boundary target
is antipodal. The two sign changes restore the *same* signed sinh coefficient
at both ends. -/
namespace LQG.SpinFoam
open Complex Matrix
open scoped ComplexConjugate Matrix
noncomputable section

theorem rayMatrix_scale (c : ℂ) (z : Spinor) : rayMatrix (scale c z)=(normSq c:ℂ) • rayMatrix z := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [rayMatrix,scale,normSq_eq_conj_mul_self] <;> ring

theorem blochMatrix_scale (c : ℂ) (hc : c≠0) (z : Spinor) :
    blochMatrix (scale c z)=blochMatrix z := by
  simp only [blochMatrix,rayMatrix_scale,sizeSq_scale,ofReal_mul,smul_smul]
  congr 2
  have hn : ((normSq c:ℝ):ℂ)≠0 := by exact_mod_cast (normSq_pos.mpr hc).ne'
  by_cases h0 : (sizeSq z:ℂ)=0
  · simp [h0]
  · field_simp [hn,h0]

theorem rayMatrix_antipode (z : Spinor) : rayMatrix (antipode z)=(sizeSq z:ℂ) • 1-rayMatrix z := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [rayMatrix,antipode,sizeSq,normSq_eq_conj_mul_self] <;> ring

theorem blochMatrix_antipode {z : Spinor} (hz : z≠(0,0)) :
    blochMatrix (antipode z)= -blochMatrix z := by
  have hn : (sizeSq z:ℂ)≠0 := by exact_mod_cast (sizeSq_pos hz).ne'
  rw [blochMatrix,rayMatrix_antipode,sizeSq_antipode,smul_sub,smul_smul,div_mul_cancel₀ _ hn]
  unfold blochMatrix
  module

theorem blochMatrix_unitRay {z : Spinor} (hz : z≠(0,0)) : blochMatrix (unitRay z)=blochMatrix z :=
  blochMatrix_scale _ (by exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr (sizeSq_pos hz))).ne') z

theorem unit_nonzero {z : Spinor} (h : sizeSq z=1) : z≠(0,0) := by rintro rfl;simp [sizeSq] at h

theorem bloch_aligned {a xi : Spinor} (hxi : sizeSq xi=1) (hx : ∃ c,xi=scale c a) :
    blochMatrix xi=blochMatrix a := by
  obtain ⟨c,hc⟩ := hx
  have hn : c≠0 := by rintro rfl;simp [hc,sizeSq,scale] at hxi
  exact hc ▸ blochMatrix_scale c hn a

def boostC (r : ℝ) : ℂ := ((r:ℂ)+(r:ℂ)⁻¹)/2
def boostS (r : ℝ) : ℂ := ((r:ℂ)-(r:ℂ)⁻¹)/2

theorem matrix_pair_from_wedge (X Y : Frame) {z xi eta : Spinor} (hz : z≠(0,0))
    (ux : sizeSq xi=1) (uy : sizeSq eta=1) (hm : lorentzRatio X Y z xi eta=1)
    (h : ∀ w,tangentGap X Y z w=0) :
    let r := sizeSq (transport Y z)/sizeSq (transport X z)
    (boostGram (X⁻¹*Y)=boostC r • (1:Mat2)+boostS r • blochMatrix xi) ∧
    (boostGram (Y⁻¹*X)=boostC r • (1:Mat2)+boostS r • blochMatrix eta) := by
  obtain ⟨hs,ht⟩ := (saturated_iff_aligned X Y hz ux uy).mp hm
  have hs' := bloch_aligned ux hs
  have ht' := bloch_aligned ((sizeSq_antipode eta).trans uy) ht
  rw [blochMatrix_antipode (unit_nonzero uy)] at ht'
  have Hrev (w : Spinor) : tangentGap Y X z w=0 := by
    unfold tangentGap
    exact sub_eq_zero.mpr (sub_eq_zero.mp (h w)).symm
  constructor
  · rw [hs'];exact frame_normal_from_stationary X Y hz h
  · let r := sizeSq (transport Y z)/sizeSq (transport X z)
    have hr : sizeSq (transport X z)/sizeSq (transport Y z)=r⁻¹ := by simp [r]
    have H := frame_normal_from_stationary Y X hz Hrev
    dsimp only at H
    rw [hr,ofReal_inv,inv_inv,←ht'] at H
    change _=boostC r • (1:Mat2)+boostS r • blochMatrix eta
    rw [H]
    unfold boostC boostS
    module

def normalRead (k : Fin 3) : Mat2 →ₗ[ℝ] ℝ where
  toFun M := (((LightlikePort.pauli k*M).trace)/2).re
  map_add' X Y := by simp [Matrix.mul_add,add_div]
  map_smul' r M := by
    change (((LightlikePort.pauli k * (r • M)).trace / 2).re) = r * ((LightlikePort.pauli k*M).trace/2).re
    rw [Matrix.mul_smul,Matrix.trace_smul]
    change (((r:ℂ)*(LightlikePort.pauli k*M).trace)/2).re=_
    rw [mul_div_assoc];simp [Complex.mul_re]

theorem trace_ray (Q : Mat2) (z : Spinor) : (Q*rayMatrix z).trace=herm z (act Q z) := by
  simp [rayMatrix,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,herm,act]
  ring

theorem read_bloch (k : Fin 3) {z : Spinor} (h : sizeSq z=1) :
    normalRead k (blochMatrix z)=boundaryAxis k z := by
  have ht : (LightlikePort.pauli k).trace=0 := by fin_cases k <;> simp [LightlikePort.pauli,trace_fin_two]
  change (((LightlikePort.pauli k)*blochMatrix z).trace/2).re=_
  rw [blochMatrix,h,ofReal_one,div_one,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_smul,ht,sub_zero,trace_ray]
  change ((2*herm z (axisSpin k z))/2).re=_
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)]
  rfl

#print axioms matrix_pair_from_wedge
#print axioms read_bloch
end
end LQG.SpinFoam
