import LQG.Geometry.CoherentSaddleEnvelope

namespace LQG.Geometry.CoherentSaddlePhase
noncomputable section
open Real Matrix Finset Complex
open scoped BigOperators
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleEnvelope
open LQG.Continuum.MatrixClass (su2HalfTr)

def base (g:SU2) : ℂ := kernel (pairedSpins 1 1) dirs g

theorem kernel_power (n:ℕ) (g:SU2) : kernel (pairedSpins n n) dirs g=base g^n := by
  unfold base
  rw [kernel_overlap,kernel_overlap]
  have hn (i:Fin 4) : pairedSpins n n i=n := by fin_cases i <;> rfl
  have h1 (i:Fin 4) : pairedSpins 1 1 i=1 := by fin_cases i <;> rfl
  simp_rw [hn,h1,pow_one]
  rw [Finset.prod_pow]

def coord (g:SU2) (i:Fin 4) : ℝ := xCoord g*normal i 0+yCoord g*normal i 1+zCoord g*normal i 2

theorem base_expand (g:SU2) : base g=∏ i:Fin 4,((su2HalfTr g:ℂ)+Complex.I*(coord g i:ℂ)) := by
  unfold base
  rw [kernel_overlap]
  apply Finset.prod_congr rfl
  intro i _
  have h1 : pairedSpins 1 1 i=1 := by fin_cases i <;> rfl
  rw [h1,pow_one,ray_mul,overlap_coords g _ (ray_unit (dirs i))]
  rfl

theorem imag_exact (g:SU2) : (base g).im= -(32/27)*su2HalfTr g*xCoord g*yCoord g*zCoord g := by
  rw [base_expand,Fin.prod_univ_four]
  simp only [coord,normal_exact]
  norm_num [expected,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

theorem real_exact (g:SU2) : (base g).re=
    (su2HalfTr g)^4+(8/9)*(su2HalfTr g)^2*(xCoord g)^2+(8/9)*(su2HalfTr g)^2*(yCoord g)^2+
    (2/9)*(su2HalfTr g)^2*(zCoord g)^2+
    (16*(xCoord g)^4+16*(yCoord g)^4+(zCoord g)^4-32*(xCoord g)^2*(yCoord g)^2-
      8*(xCoord g)^2*(zCoord g)^2-8*(yCoord g)^2*(zCoord g)^2)/81 := by
  rw [base_expand,Fin.prod_univ_four]
  simp only [coord,normal_exact]
  norm_num [expected,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

def radius (g:SU2) := Real.sqrt (loss g)

theorem radius_sq (g:SU2) : radius g^2=loss g := Real.sq_sqrt (loss_nonneg g)

theorem radius_nonneg (g:SU2) : 0≤radius g := Real.sqrt_nonneg _

theorem coordinates_bound (g:SU2) : |su2HalfTr g|≤1 ∧ |xCoord g|≤radius g ∧ |yCoord g|≤radius g ∧ |zCoord g|≤radius g := by
  have h:=coords_unit g
  have ha : (su2HalfTr g)^2≤1 := by nlinarith only [h,sq_nonneg (xCoord g),sq_nonneg (yCoord g),sq_nonneg (zCoord g)]
  refine ⟨abs_le_of_sq_le_sq (by simpa using ha) (by norm_num),?_,?_,?_⟩
  · apply Real.abs_le_sqrt
    unfold loss
    nlinarith only [h,sq_nonneg (yCoord g),sq_nonneg (zCoord g)]
  · apply Real.abs_le_sqrt
    unfold loss
    nlinarith only [h,sq_nonneg (xCoord g),sq_nonneg (zCoord g)]
  · apply Real.abs_le_sqrt
    unfold loss
    nlinarith only [h,sq_nonneg (xCoord g),sq_nonneg (yCoord g)]

theorem loss_le_one (g:SU2) : loss g≤1 := by unfold loss;linarith [sq_nonneg (su2HalfTr g)]

theorem imag_bound (g:SU2) : |(base g).im|≤2*radius g^3 := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  rw [imag_exact,abs_mul,abs_mul,abs_mul,abs_mul]
  norm_num
  have h1 : |su2HalfTr g| * |xCoord g|≤radius g := by
    simpa using mul_le_mul ha hx (abs_nonneg _) (by norm_num:(0:ℝ)≤1)
  have h2 : |su2HalfTr g| * |xCoord g| * |yCoord g|≤radius g*radius g :=
    mul_le_mul h1 hy (abs_nonneg _) (radius_nonneg g)
  have h3 := mul_le_mul h2 hz (abs_nonneg _) (mul_nonneg (radius_nonneg g) (radius_nonneg g))
  calc
    _ = (32/27:ℝ)*(|su2HalfTr g| * |xCoord g| * |yCoord g| * |zCoord g|) := by ring
    _ ≤ (32/27:ℝ)*(radius g*radius g*radius g) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ ≤ _ := by rw [show radius g * radius g * radius g = radius g^3 by ring]; exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (radius_nonneg g) 3)

theorem real_bound (g:SU2) : 1-3*loss g≤(base g).re := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  have Hx : (xCoord g)^2≤loss g := by rw [←radius_sq];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have Hy : (yCoord g)^2≤loss g := by rw [←radius_sq];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have Hz : (zCoord g)^2≤loss g := by rw [←radius_sq];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have Hxy : (xCoord g)^2*(yCoord g)^2≤loss g := by simpa using mul_le_mul Hx (Hy.trans (loss_le_one g)) (sq_nonneg _) (loss_nonneg g)
  have Hxz : (xCoord g)^2*(zCoord g)^2≤loss g := by simpa using mul_le_mul Hx (Hz.trans (loss_le_one g)) (sq_nonneg _) (loss_nonneg g)
  have Hyz : (yCoord g)^2*(zCoord g)^2≤loss g := by simpa using mul_le_mul Hy (Hz.trans (loss_le_one g)) (sq_nonneg _) (loss_nonneg g)
  have a4 : 1-2*loss g≤(su2HalfTr g)^4 := by unfold loss; nlinarith only [sq_nonneg (1-(su2HalfTr g)^2)]
  have Mx : 0≤(su2HalfTr g)^2*(xCoord g)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have My : 0≤(su2HalfTr g)^2*(yCoord g)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have Mz : 0≤(su2HalfTr g)^2*(zCoord g)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [real_exact]
  linarith only [Hxy,Hxz,Hyz,a4,Mx,My,Mz,show 0≤(xCoord g)^4 by positivity,show 0≤(yCoord g)^4 by positivity,show 0≤(zCoord g)^4 by positivity,loss_nonneg g]

#print axioms kernel_power
#print axioms real_exact
#print axioms imag_exact
#print axioms imag_bound
#print axioms real_bound
end
end LQG.Geometry.CoherentSaddlePhase
