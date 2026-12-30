import LQG.Geometry.GeneralCoherentInsertions
import LQG.Geometry.CoherentDotCenterBounds
import LQG.Geometry.CoherentSecondIntegralError
namespace LQG.Geometry.GeneralCoherentLocalBounds
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam (herm act sizeSq boundaryAxis axisSpin)
open LQG.SpinFoam.Edge (ray ray_unit ray_mul)
open LQG.Geometry.GeneralCoherentEnvelope (normal sqLength normal_unit overlap weight weight_le_one overlap_formula coord_bound)
open LQG.Geometry.GeneralCoherentInsertions (T)
open LQG.Geometry.CoherentSaddleEnvelope (xCoord yCoord zCoord)
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg coordinates_bound)
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.CoherentDotCenterBounds (real_imag_bound)
open LQG.Geometry.CoherentGraspReadout (axisCoord)
open LQG.Geometry.CoherentFundamentalBounds (column_unit transition_bound half_entry)
open LQG.Geometry.CoherentNormalizedError (entry_cont)
open LQG.Geometry.SpinParity (index)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Continuum.MatrixClass (su2HalfTr su2_apply_one_zero su2_apply_one_one)
variable {ι:Type} [Fintype ι] [DecidableEq ι]
def μ (u:ι→SU2) (i:ι) (a:Axis) : ℝ := normal u i (axisCoord a)/2

theorem normal_abs (u:ι→SU2) (i:ι) (j:Fin 3) : |normal u i j| ≤ 1 := by
  have h:=normal_unit u i
  unfold sqLength at h
  rw [vec3_dotProduct] at h
  apply abs_le_of_sq_le_sq _ (by norm_num)
  fin_cases j
  · change (normal u i 0)^2 ≤ (1:ℝ)^2; nlinarith only [h,sq_nonneg (normal u i 1),sq_nonneg (normal u i 2)]
  · change (normal u i 1)^2 ≤ (1:ℝ)^2; nlinarith only [h,sq_nonneg (normal u i 0),sq_nonneg (normal u i 2)]
  · change (normal u i 2)^2 ≤ (1:ℝ)^2; nlinarith only [h,sq_nonneg (normal u i 0),sq_nonneg (normal u i 1)]

theorem μ_abs (u:ι→SU2) (i:ι) (a:Axis) : |μ u i a| ≤ 1 := by unfold μ;rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))];linarith only [normal_abs u i (axisCoord a)]

theorem T_herm (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) : T u g i a=herm (ray (u i)) (act (half (index a)) (act g.val (ray (u i)))) := by
  rw [←ray_mul]
  simp [T,transition,herm,act,ray,dotProduct,Matrix.mulVec,Fin.sum_univ_two]

def corr (u:ι→SU2) (g:SU2) (i:ι) : Axis→ℂ
  | .x=>(((-yCoord g*normal u i 2+zCoord g*normal u i 1)/2:ℝ):ℂ)+Complex.I*((xCoord g/2:ℝ):ℂ)
  | .y=>(((-zCoord g*normal u i 0+xCoord g*normal u i 2)/2:ℝ):ℂ)+Complex.I*((yCoord g/2:ℝ):ℂ)
  | .z=>(((-xCoord g*normal u i 1+yCoord g*normal u i 0)/2:ℝ):ℂ)+Complex.I*((zCoord g/2:ℝ):ℂ)

theorem T_delta (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) : T u g i a-(su2HalfTr g:ℂ)*(μ u i a:ℂ)=corr u g i a := by
  have hu:=ray_unit (u i)
  have hz:=su2_apply_one_zero g
  have hh:=su2_apply_one_one g
  simp only [sizeSq,normSq_apply] at hu
  rw [T_herm]
  cases a
  · apply Complex.ext
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 1).im/2)*hu
  · apply Complex.ext
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 1).re/2)*hu
  · apply Complex.ext
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring
    · norm_num [corr,μ,axisCoord,normal,index,half,herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> linear_combination ((g.val 0 0).im/2)*hu

theorem T_center (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) : ‖T u g i a-(su2HalfTr g:ℂ)*(μ u i a:ℂ)‖ ≤ 3*radius g := by
  obtain ⟨ha,hx,hy,hz⟩:=coordinates_bound g
  rw [T_delta]
  have hmul {r:ℝ} (hr:|r| ≤ radius g) (j:Fin 3) : |r*normal u i j| ≤ radius g := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hr (normal_abs u i j) (abs_nonneg _) (radius_nonneg g)
  have hR : |(corr u g i a).re| ≤ radius g := by
    cases a
    · simp [corr,Complex.mul_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hy 2)).1,(abs_le.mp (hmul hy 2)).2,(abs_le.mp (hmul hz 1)).1,(abs_le.mp (hmul hz 1)).2,radius_nonneg g]
    · simp [corr,Complex.mul_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hz 0)).1,(abs_le.mp (hmul hz 0)).2,(abs_le.mp (hmul hx 2)).1,(abs_le.mp (hmul hx 2)).2,radius_nonneg g]
    · simp [corr,Complex.mul_re,Complex.add_re]
      apply abs_le.mpr
      constructor <;> linarith only [(abs_le.mp (hmul hx 1)).1,(abs_le.mp (hmul hx 1)).2,(abs_le.mp (hmul hy 0)).1,(abs_le.mp (hmul hy 0)).2,radius_nonneg g]
  have hI : |(corr u g i a).im| ≤ radius g := by
    cases a
    · simp [corr,Complex.mul_im,Complex.add_im,abs_div];linarith only [hx,radius_nonneg g]
    · simp [corr,Complex.mul_im,Complex.add_im,abs_div];linarith only [hy,radius_nonneg g]
    · simp [corr,Complex.mul_im,Complex.add_im,abs_div];linarith only [hz,radius_nonneg g]
  exact (real_imag_bound _).trans (by linarith only [hR,hI,radius_nonneg g])

theorem T_bound (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) : ‖T u g i a‖ ≤ 4 := by
  simpa only [T,mul_one] using transition_bound _ _ (half (index a)) 1 (by norm_num) (column_unit (u i)) (column_unit (g*u i)) (half_entry (index a))

theorem O_bound (u:ι→SU2) (g:SU2) (i:ι) : ‖overlap u g i‖ ≤ 1 := by
  have h:=weight_le_one u g i
  unfold weight at h
  rw [normSq_eq_norm_sq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using h)

theorem O_center (u:ι→SU2) (g:SU2) (i:ι) : ‖overlap u g i-(su2HalfTr g:ℂ)‖ ≤ radius g := by
  rw [overlap_formula]
  rw [show (su2HalfTr g:ℂ)+Complex.I*(LQG.Geometry.GeneralCoherentEnvelope.coord u g i:ℂ)-(su2HalfTr g:ℂ)=Complex.I*(LQG.Geometry.GeneralCoherentEnvelope.coord u g i:ℂ) by ring,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_le_sqrt (coord_bound u g i)

theorem T_relative (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) : ‖T u g i a-(μ u i a:ℂ)*overlap u g i‖ ≤ 4*radius g := by
  have h:T u g i a-(μ u i a:ℂ)*overlap u g i=(T u g i a-(su2HalfTr g:ℂ)*(μ u i a:ℂ))+(μ u i a:ℂ)*((su2HalfTr g:ℂ)-overlap u g i) := by ring
  rw [h]
  calc
    _ ≤ ‖T u g i a-(su2HalfTr g:ℂ)*(μ u i a:ℂ)‖+‖(μ u i a:ℂ)*((su2HalfTr g:ℂ)-overlap u g i)‖ := norm_add_le _ _
    _ ≤ 3*radius g+1*radius g := by
      apply add_le_add (T_center u g i a)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
      exact mul_le_mul (μ_abs u i a) (O_center u g i) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem transition_cont (u:Fin 2→ℂ) (A:Matrix (Fin 2) (Fin 2) ℂ) (r:SU2) : Continuous (fun g:SU2=>transition u (fun j=>(g*r).val j 0) A) := by
  have hv (j:Fin 2) : Continuous (fun g:SU2=>(g*r).val j 0) := (entry_cont j 0).comp (continuous_id.mul continuous_const)
  unfold transition Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro p _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro q _
  exact continuous_const.mul (hv q)

theorem T_cont (u:ι→SU2) (i:ι) (a:Axis) : Continuous (fun g:SU2=>T u g i a) := transition_cont _ _ (u i)

theorem O_cont (u:ι→SU2) (i:ι) : Continuous (fun g:SU2=>overlap u g i) := by
  have h : (fun g:SU2=>overlap u g i)=fun g:SU2=>transition (fun j=>(u i).val j 0) (fun j=>(g*u i).val j 0) 1 := by
    funext g
    simp [overlap,transition,Matrix.one_mulVec,dotProduct,Fin.sum_univ_two,herm,ray]
  rw [h]
  exact transition_cont _ _ (u i)
#print axioms T_relative
#print axioms O_center
#print axioms T_cont
end
end LQG.Geometry.GeneralCoherentLocalBounds
