import LQG.Geometry.NondegenerateCoherentTetra
import LQG.Continuum.MatrixDistribution

namespace LQG.Geometry.CoherentSaddleEnvelope
noncomputable section
open Matrix Finset Complex MeasureTheory
open scoped ComplexConjugate Topology Interval
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge
open LQG.SpinFoam (Spinor herm act sizeSq axisSpin boundaryAxis)
open LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentHaarNorm
open LQG.Continuum.MatrixClass (su2HalfTr su2_apply_one_zero su2_apply_one_one canonical_half_circle continuous_su2HalfTr)

def xCoord (g:SU2) : ℝ := (g.val 0 1).im
def yCoord (g:SU2) : ℝ := (g.val 0 1).re
def zCoord (g:SU2) : ℝ := (g.val 0 0).im

theorem coords_unit (g:SU2) : (su2HalfTr g)^2+(xCoord g)^2+(yCoord g)^2+(zCoord g)^2=1 := by
  have h:=Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.property)
  have hh:=congrArg (fun A:Matrix (Fin 2) (Fin 2) ℂ=>(A 0 0).re) h
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.star_def] at hh
  unfold su2HalfTr xCoord yCoord zCoord
  nlinarith

def loss (g:SU2) : ℝ := 1-(su2HalfTr g)^2

theorem loss_nonneg (g:SU2) : 0≤loss g := by
  unfold loss
  nlinarith [coords_unit g,sq_nonneg (xCoord g),sq_nonneg (yCoord g),sq_nonneg (zCoord g)]

theorem overlap_coords (g:SU2) (u:Spinor) (hu:sizeSq u=1) :
    herm u (act g.val u) = (su2HalfTr g:ℂ)+Complex.I*((xCoord g*boundaryAxis 0 u+yCoord g*boundaryAxis 1 u+zCoord g*boundaryAxis 2 u:ℝ):ℂ) := by
  have hz:=su2_apply_one_zero g
  have hh:=su2_apply_one_one g
  simp only [sizeSq,normSq_apply] at hu
  apply Complex.ext
  · simp [herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im] <;> linear_combination (g.val 0 0).re*hu
  · simp [herm,act,hz,hh,su2HalfTr,xCoord,yCoord,zCoord,boundaryAxis,axisSpin,LQG.SpinFoam.LightlikePort.pauli,Complex.mul_re,Complex.mul_im] <;> ring

def weight (g:SU2) (i:Fin 4) : ℝ := normSq (herm (ray (dirs i)) (ray (g*dirs i)))

theorem weight_coords (g:SU2) (i:Fin 4) : weight g i=(su2HalfTr g)^2+
    (xCoord g*normal i 0+yCoord g*normal i 1+zCoord g*normal i 2)^2 := by
  rw [weight,ray_mul,overlap_coords g _ (ray_unit (dirs i))]
  simp [normal,normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem sum_weight (g:SU2) : (∑ i:Fin 4,weight g i)=4*(su2HalfTr g)^2+
    (16/9)*(xCoord g)^2+(16/9)*(yCoord g)^2+(4/9)*(zCoord g)^2 := by
  simp only [Fin.sum_univ_four,weight_coords,normal_exact]
  norm_num [expected] <;> ring

theorem defects_exact (g:SU2) : 4-(∑ i:Fin 4,weight g i)=(20/9)*loss g+(4/3)*(zCoord g)^2 := by
  rw [sum_weight,loss]
  linear_combination -(16/9:ℝ)*coords_unit g

private theorem prod_exp_bound (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∏ i, w i) ≤ Real.exp ((∑ i, w i)-4) := by
  have he (i:Fin 4) : w i ≤ Real.exp (w i-1) := by linarith only [Real.add_one_le_exp (w i-1)]
  have hprod : (∏ i : Fin 4, w i) ≤ ∏ i : Fin 4, Real.exp (w i-1) :=
    Finset.prod_le_prod₀ (s := Finset.univ) (f := w) (g := fun i => Real.exp (w i-1))
      (fun i _ => hw i) (fun i _ => he i)
  have hsum : (∑ i:Fin 4,(w i-1)) = (∑ i:Fin 4,w i)-4 := by
    simp only [Fin.sum_univ_four]
    ring
  rw [←hsum,Real.exp_sum]
  exact hprod

theorem product_bound (g:SU2) : (∏ i:Fin 4,weight g i)≤Real.exp (-(20/9)*loss g) := by
  have hw (i:Fin 4) : 0 ≤ weight g i := normSq_nonneg _
  apply (prod_exp_bound (weight g) hw).trans
  apply Real.exp_le_exp.mpr
  have hd := defects_exact g
  have hz : 0 ≤ (4/3:ℝ)*(zCoord g)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith only [hd,hz]

theorem kernel_normSq (n:ℕ) (g:SU2) : normSq (kernel (pairedSpins n n) dirs g)=(∏ i:Fin 4,weight g i)^n := by
  rw [kernel_overlap,map_prod]
  have h (i:Fin 4) : pairedSpins n n i=n := by fin_cases i <;> rfl
  simp_rw [h,map_pow]
  rw [←Finset.prod_pow]
  rfl

theorem kernel_envelope (n:ℕ) (g:SU2) : ‖kernel (pairedSpins n n) dirs g‖≤Real.exp (-(10/9)*(n:ℝ)*loss g) := by
  have hp : 0≤∏ i:Fin 4,weight g i := prod_nonneg (fun i _=>normSq_nonneg _)
  have h : normSq (kernel (pairedSpins n n) dirs g)≤Real.exp (-(20/9)*(n:ℝ)*loss g) := by
    rw [kernel_normSq]
    calc
      _ ≤ (Real.exp (-(20/9)*loss g))^n := pow_le_pow_left₀ hp (product_bound g) n
      _ = _ := by rw [←Real.exp_natCast_mul];congr 1;ring
  rw [normSq_eq_norm_sq] at h
  have he : (Real.exp (-(10/9)*(n:ℝ)*loss g))^2=Real.exp (-(20/9)*(n:ℝ)*loss g) := by
    rw [←Real.exp_natCast_mul]; apply congrArg Real.exp; push_cast; ring
  rw [←he] at h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp h

def envelope (n:ℕ) (a:ℝ) := Real.exp (-(10/9)*(n:ℝ)*(1-a^2))

theorem packet_haar_envelope (n:ℕ) :
    (star (packet (pairedSpins n n) dirs) ⬝ᵥpacket (pairedSpins n n) dirs).re≤
      (2/Real.pi)*∫ t in (0:ℝ)..Real.pi,envelope n (Real.cos t)*Real.sin t^2 := by
  let K:=kernel (pairedSpins n n) dirs
  have hK : Integrable K H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC : Continuous (envelope n) := by unfold envelope;fun_prop
  have hI : Integrable (fun g:SU2=>envelope n (su2HalfTr g)) H :=
    (hC.comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [packet_norm_kernel]
  change RCLike.re (∫ g, K g ∂H) ≤ _
  rw [←integral_re hK,←canonical_half_circle (envelope n) hC]
  exact integral_mono hK.re hI (fun g=>(Complex.re_le_norm _).trans (kernel_envelope n g))

#print axioms overlap_coords
#print axioms defects_exact
#print axioms kernel_envelope
#print axioms packet_haar_envelope
end
end LQG.Geometry.CoherentSaddleEnvelope
