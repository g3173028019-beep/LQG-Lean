import LQG.Geometry.CoherentGraspCoeff
import LQG.Geometry.CoherentGraspBound
import LQG.Geometry.CoherentSecondCoeffBound

namespace LQG.Geometry.CoherentDotCenterBounds
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentGraspTransition (T O)
open LQG.Geometry.CoherentGraspCoeff
open LQG.Geometry.CoherentGraspBound (radius_le_one)
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentGraspReadout (axisCoord)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.CoherentSecondCoeffBound (triple_diff)
open LQG.Continuum.MatrixClass (su2HalfTr)

def μ (i:Fin 4) (a:Axis) : ℝ := normal i (axisCoord a)/2

theorem normal_abs (i:Fin 4) (j:Fin 3) : |normal i j|≤1 := by rw [normal_exact];fin_cases i <;> fin_cases j <;> norm_num [expected]

theorem μ_abs (i:Fin 4) (a:Axis) : |μ i a|≤1 := by unfold μ;rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith only [normal_abs i (axisCoord a)]

theorem real_imag_bound (z:ℂ) : ‖z‖≤|z.re|+|z.im| := by
  have h : z=(z.re:ℂ)+Complex.I*(z.im:ℂ) := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  calc
    _=‖(z.re:ℂ)+Complex.I*(z.im:ℂ)‖ := congrArg norm h
    _≤‖(z.re:ℂ)‖+‖Complex.I*(z.im:ℂ)‖ := norm_add_le _ _
    _=_ := by rw [norm_mul];simp [Real.norm_eq_abs]

theorem T_center (g:SU2) (i:Fin 4) (a:Axis) : ‖T g i a-(su2HalfTr g:ℂ)*(μ i a:ℂ)‖≤3*radius g := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  have hmul {r:ℝ} (hr:|r|≤radius g) (k:Fin 3) : |r*normal i k|≤radius g := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hr (normal_abs i k) (abs_nonneg _) (radius_nonneg g)
  have hR : |(T g i a-(su2HalfTr g:ℂ)*(μ i a:ℂ)).re|≤radius g := by
    cases a
    · rw [T_x];unfold tx μ axisCoord
      simp [Complex.mul_re,Complex.sub_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hy 2)).1,(abs_le.mp (hmul hy 2)).2,(abs_le.mp (hmul hz 1)).1,(abs_le.mp (hmul hz 1)).2,radius_nonneg g]
    · rw [T_y];unfold ty μ axisCoord
      simp [Complex.mul_re,Complex.sub_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hz 0)).1,(abs_le.mp (hmul hz 0)).2,(abs_le.mp (hmul hx 2)).1,(abs_le.mp (hmul hx 2)).2,radius_nonneg g]
    · rw [T_z];unfold tz μ axisCoord
      simp [Complex.mul_re,Complex.sub_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hx 1)).1,(abs_le.mp (hmul hx 1)).2,(abs_le.mp (hmul hy 0)).1,(abs_le.mp (hmul hy 0)).2,radius_nonneg g]
  have hI : |(T g i a-(su2HalfTr g:ℂ)*(μ i a:ℂ)).im|≤radius g := by
    cases a
    · rw [T_x];simp [tx,μ,Complex.mul_im,Complex.sub_im,Complex.add_im,abs_div];linarith only [hx,radius_nonneg g]
    · rw [T_y];simp [ty,μ,Complex.mul_im,Complex.sub_im,Complex.add_im,abs_div];linarith only [hy,radius_nonneg g]
    · rw [T_z];simp [tz,μ,Complex.mul_im,Complex.sub_im,Complex.add_im,abs_div];linarith only [hz,radius_nonneg g]
  exact (real_imag_bound _).trans (by linarith only [hR,hI,radius_nonneg g])

theorem O_center (g:SU2) (i:Fin 4) : ‖O g i-(su2HalfTr g:ℂ)‖≤3*radius g := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  have hmul {r:ℝ} (hr:|r|≤radius g) (k:Fin 3) : |r*normal i k|≤radius g := by rw [abs_mul];simpa only [mul_one] using mul_le_mul hr (normal_abs i k) (abs_nonneg _) (radius_nonneg g)
  rw [O_coord]
  have h:(su2HalfTr g:ℂ)+Complex.I*(coord g i:ℂ)-(su2HalfTr g:ℂ)=Complex.I*(coord g i:ℂ) := by ring
  rw [h,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  unfold coord
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp (hmul hx 0)).1,(abs_le.mp (hmul hx 0)).2,(abs_le.mp (hmul hy 1)).1,(abs_le.mp (hmul hy 1)).2,(abs_le.mp (hmul hz 2)).1,(abs_le.mp (hmul hz 2)).2]

theorem four_product_diff (f g:Fin 4→ℂ) {M E:ℝ} (hM:0≤M) (hE:0≤E)
    (hf:∀i,‖f i‖≤M) (hg:∀i,‖g i‖≤M) (hd:∀i,‖f i-g i‖≤E) : ‖(∏i,f i)-(∏i,g i)‖≤4*M^3*E := by
  rw [Fin.prod_univ_four,Fin.prod_univ_four]
  have h : f 0*f 1*f 2*f 3-g 0*g 1*g 2*g 3=(f 0*f 1*f 2-g 0*g 1*g 2)*f 3+(g 0*g 1*g 2)*(f 3-g 3) := by ring
  rw [h]
  have h1 : ‖(f 0*f 1*f 2-g 0*g 1*g 2)*f 3‖≤(3*M^2*E)*M := by
    rw [norm_mul]
    exact mul_le_mul (triple_diff hM hE (hf _) (hf _) (hf _) (hg _) (hg _) (hg _) (hd _) (hd _) (hd _)) (hf _) (norm_nonneg _) (by positivity)
  have h2 : ‖(g 0*g 1*g 2)*(f 3-g 3)‖≤M*M*M*E := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hg _) (hg _) (norm_nonneg _) hM) (hg _) (norm_nonneg _) (mul_nonneg hM hM)) (hd _) (norm_nonneg _) (by positivity)
  calc
    _≤‖(f 0*f 1*f 2-g 0*g 1*g 2)*f 3‖+‖(g 0*g 1*g 2)*(f 3-g 3)‖ := norm_add_le _ _
    _≤_ := by linarith only [h1,h2,show (3*M^2*E)*M+M*M*M*E=4*M^3*E by ring]

#print axioms T_center
#print axioms O_center
#print axioms four_product_diff
end
end LQG.Geometry.CoherentDotCenterBounds
