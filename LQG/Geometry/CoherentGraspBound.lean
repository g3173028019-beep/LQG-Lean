import LQG.Geometry.CoherentGraspCoeff

namespace LQG.Geometry.CoherentGraspBound
noncomputable section
open Matrix Complex
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentGraspTransition LQG.Geometry.CoherentGraspCoeff
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Continuum.MatrixClass (su2HalfTr)

def delta (g:SU2) : ℂ := coeff g-(2/27:ℂ)*base g

theorem radius_le_one (g:SU2) : radius g≤1 := by
  unfold radius
  simpa using Real.sqrt_le_sqrt (loss_le_one g)

theorem radius_sq_le (g:SU2) : radius g^2≤radius g := by
  simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left (radius_le_one g) (radius_nonneg g)

theorem radius_cube_le (g:SU2) : radius g^3≤radius g := by
  rw [pow_succ]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((radius_sq_le g).trans (radius_le_one g)) (radius_nonneg g)

theorem base_re_le_one (g:SU2) : (base g).re≤1 := by
  have h:=kernel_envelope 1 g
  have he : Real.exp (-(10/9)*loss g)≤1 := Real.exp_le_one_iff.mpr (by linarith only [loss_nonneg g])
  exact (Complex.re_le_norm _).trans ((by simpa [base] using h : ‖base g‖≤Real.exp (-(10/9)*loss g)).trans he)

theorem real_component (g:SU2) : |(delta g).re|≤radius g := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  have hxy : |xCoord g*yCoord g|≤radius g^2 := by rw [abs_mul,pow_two];exact mul_le_mul hx hy (abs_nonneg _) (radius_nonneg g)
  have hxz : |xCoord g*zCoord g|≤radius g^2 := by rw [abs_mul,pow_two];exact mul_le_mul hx hz (abs_nonneg _) (radius_nonneg g)
  have hyz : |yCoord g*zCoord g|≤radius g^2 := by rw [abs_mul,pow_two];exact mul_le_mul hy hz (abs_nonneg _) (radius_nonneg g)
  have hR : (2/27:ℝ)-(2/27)*(base g).re≤(2/9)*radius g^2 := by rw [radius_sq];linarith only [real_bound g]
  have hR0 : 0≤(2/27:ℝ)-(2/27)*(base g).re := by linarith only [base_re_le_one g]
  have hs := radius_sq_le g
  have hn := radius_nonneg g
  have hh : (delta g).re=(2/27:ℝ)-(2/27)*(base g).re+(4*xCoord g*yCoord g-5*xCoord g*zCoord g-5*yCoord g*zCoord g)/27 := by
    unfold delta
    simp [Complex.mul_re,Complex.div_re,Complex.div_im,coeff_real]
    ring
  rw [hh]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hxy).1,(abs_le.mp hxy).2,(abs_le.mp hxz).1,(abs_le.mp hxz).2,(abs_le.mp hyz).1,(abs_le.mp hyz).2,hR,hR0,hs,hn]

theorem imag_component (g:SU2) : |(delta g).im|≤radius g := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  have ax : |su2HalfTr g*xCoord g|≤radius g := by rw [abs_mul];simpa only [one_mul] using mul_le_mul ha hx (abs_nonneg _) (by norm_num:(0:ℝ)≤1)
  have ay : |su2HalfTr g*yCoord g|≤radius g := by rw [abs_mul];simpa only [one_mul] using mul_le_mul ha hy (abs_nonneg _) (by norm_num:(0:ℝ)≤1)
  have az : |su2HalfTr g*zCoord g|≤radius g := by rw [abs_mul];simpa only [one_mul] using mul_le_mul ha hz (abs_nonneg _) (by norm_num:(0:ℝ)≤1)
  have hi : |(base g).im|≤2*radius g := (imag_bound g).trans (mul_le_mul_of_nonneg_left (radius_cube_le g) (by norm_num))
  have hh : (delta g).im=(5*(su2HalfTr g*xCoord g)+5*(su2HalfTr g*yCoord g)-16*(su2HalfTr g*zCoord g))/81-(2/27)*(base g).im := by
    unfold delta
    simp [Complex.mul_im,Complex.div_re,Complex.div_im,coeff_imag]
    ring
  rw [hh]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ax).1,(abs_le.mp ax).2,(abs_le.mp ay).1,(abs_le.mp ay).2,(abs_le.mp az).1,(abs_le.mp az).2,(abs_le.mp hi).1,(abs_le.mp hi).2,radius_nonneg g]

theorem delta_bound (g:SU2) : ‖delta g‖≤2*radius g := by
  have h : delta g=((delta g).re:ℂ)+Complex.I*((delta g).im:ℂ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  calc
    _ = ‖((delta g).re:ℂ)+Complex.I*((delta g).im:ℂ)‖ := congrArg norm h
    _ ≤ ‖((delta g).re:ℂ)‖+‖Complex.I*((delta g).im:ℂ)‖ := norm_add_le _ _
    _ = |(delta g).re|+|(delta g).im| := by rw [norm_mul];simp [Real.norm_eq_abs]
    _ ≤ _ := by linarith only [real_component g,imag_component g]

#print axioms real_component
#print axioms imag_component
#print axioms delta_bound
end
end LQG.Geometry.CoherentGraspBound
