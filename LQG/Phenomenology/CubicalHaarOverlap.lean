import LQG.Phenomenology.CubicalGaussWitness
import LQG.Kinematics.SpinLoopCharacters
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # One-loop overlap and Haar projection in the exact holonomy Hilbert space
Conjugation at the unique vertex rotates both endpoint indices of a
highest-highest magnetic state. Schur orthogonality computes its return
amplitude without replacing either end by a U(1) charge. The normalized
return is |D^j_jj(g)|². Its mean is 1/(2j+1).
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Real Matrix MeasureTheory Finset
open scoped Topology ComplexConjugate
noncomputable section

def overlap (n:ℕ) (g:SU2):ℝ:=‖D n g 0 0‖^2

theorem overlap_cont (n:ℕ):Continuous (overlap n):=((Dc n).matrix_elem 0 0).norm.pow 2

theorem overlap_bounds (n:ℕ) (g:SU2):0≤overlap n g ∧ overlap n g≤1:=by
  have hr:=LQG.SpinFoam.Edge.ray_unit g
  change Complex.normSq (g.val 0 0)+Complex.normSq (g.val 1 0)=1 at hr
  have hh:‖g.val 0 0‖≤1:=by nlinarith [Complex.normSq_eq_norm_sq (g.val 0 0),Complex.normSq_nonneg (g.val 1 0),norm_nonneg (g.val 0 0)]
  unfold overlap;constructor
  · positivity
  rw [LQG.SpinFoam.Edge.highest,norm_pow]
  exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hh)

theorem overlap_as_matrix (n:ℕ) (g:SU2):
    (overlap n g:ℂ)=D n g 0 0*star (D n g 0 0):=by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq];rfl

theorem mean_overlap (n:ℕ):(∫g,overlap n g ∂H)=((n:ℝ)+1)⁻¹:=by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal (f:=overlap n)]
  simp_rw [overlap_as_matrix]
  have h:=schur_same (n:=n) 0 0 0 0
  simpa only [moment,and_self,if_true,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using h

def select (n:ℕ) (g:SU2):Matrix (I n) (I n) ℂ:=star (D n g 0 0) • D n g

theorem select_cont (n:ℕ):Continuous (select n):=((Dc n).matrix_elem 0 0).star.smul (Dc n)

theorem select_mean (n:ℕ):mean (select n)=((n+1:ℂ)⁻¹) • Matrix.single 0 0 1:=by
  ext i j
  change (∫g,star (D n g 0 0)*D n g i j ∂H)=_
  simp_rw [mul_comm (star _)]
  have h:=schur_same (n:=n) i j 0 0
  rw [show (∫g,D n g i j*star (D n g 0 0) ∂H)=moment i j (0:I n) 0 from rfl,h]
  by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [hi,hj,Matrix.single_apply,eq_comm]

theorem exact_return (n:ℕ) (g:SU2):
    (∫u,D n (g*u*g⁻¹) 0 0*star (D n u 0 0) ∂H)=
       ((n+1:ℂ)⁻¹)*(overlap n g:ℂ):=by
  have h (u:SU2):D n (g*u*g⁻¹) 0 0*star (D n u 0 0)=
      (D n g*select n u*D n g⁻¹) 0 0:=by
    simp [Dmul,select,mul_comm]
  simp_rw [h]
  change (mean (fun u=>D n g*select n u*D n g⁻¹)) 0 0=_
  rw [mean_right _ (continuous_const.matrix_mul (select_cont n)),mean_left _ (select_cont n),select_mean]
  have hi:D n g⁻¹=(D n g)ᴴ:=by change (Lightlike.SU2.spinRep n g⁻¹).val=_;rw [map_inv];rfl
  rw [hi,Matrix.mul_smul,Matrix.smul_mul,overlap_as_matrix]
  exact congrArg (fun w:ℂ=>(n+1:ℂ)⁻¹*w) (conjugate_single (0:I n) (0:I n) g 0 0)

theorem conjugation_integral {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (F:SU2) (f:SU2→A):(∫u,f (F⁻¹*u*F) ∂H)=∫u,f u ∂H:=by
  calc
    _=∫u,f (u*F) ∂H:=integral_mul_left_eq_self (μ:=H) (fun u:SU2=>f (u*F)) F⁻¹
    _=_:=integral_mul_right_eq_self (μ:=H) f F

theorem aligned_return (n:ℕ) (F g:SU2):
    (∫u,aligned n F (g*u*g⁻¹)*star (aligned n F u) ∂H)=
      ((n+1:ℂ)⁻¹)*(overlap n (F⁻¹*g*F):ℂ):=by
  let h:=F⁻¹*g*F
  have he (u:SU2):F⁻¹*(g*u*g⁻¹)*F=h*(F⁻¹*u*F)*h⁻¹:=by dsimp [h];group
  simp_rw [aligned,he]
  exact (conjugation_integral F (fun u=>D n (h*u*h⁻¹) 0 0*star (D n u 0 0))).trans (exact_return n h)

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.aligned_return
#print axioms LQG.Phenomenology.CubicalReduction.mean_overlap
