import LQG.Phenomenology.CubicalGaussFidelity
import LQG.Phenomenology.CubicalRadialMoments
import LQG.SpinFoam.SecondIntertwiner

/-! # The actual three orthogonal frame return amplitudes
For the Pauli x,y,z coherent rays on a one-vertex bouquet, write an
SU₂ group element using its normalized first column. Each return norm
is a² plus precisely one of the other three quaternion-component squares.
These are Hilbert amplitudes for the non-Abelian diagonal Gauss action. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinAxis
open LQG.SpinFoam.Edge (ray ray_unit highest fundamental_columns)
open Real Finset Matrix Complex
open scoped Topology BigOperators
noncomputable section

def halfC:ℝ:=Real.sqrt 2/2
theorem halfC_sq:halfC^2=1/2:=by
  unfold halfC;rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)];norm_num

def frameX:SU2:=⟨_,pair_mem (halfC:ℂ) (-(halfC:ℂ)) (by
  simp [Complex.normSq_apply];nlinarith [halfC_sq])⟩
def frameY:SU2:=⟨_,pair_mem (halfC:ℂ) (Complex.I*(halfC:ℂ)) (by
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im];nlinarith [halfC_sq])⟩
def frames3 : Fin 3→SU2:=![frameX,frameY,1]

def axisSquare (g:SU2) : Fin 3→ℝ:=![(g.val 1 0).im^2,(g.val 1 0).re^2,(g.val 0 0).im^2]
def radial (g:SU2):ℝ:=scalarPart g^2

theorem sphere_identity (g:SU2):radial g+∑k,axisSquare g k=1:=by
  have h:=ray_unit g
  change Complex.normSq (g.val 0 0)+Complex.normSq (g.val 1 0)=1 at h
  simp [Fin.sum_univ_three,radial,scalarPart,axisSquare,Complex.normSq_apply] at h ⊢
  linarith

theorem columnX (g:SU2):(frameX⁻¹*g*frameX).val 0 0=⟨(g.val 0 0).re,(g.val 1 0).im⟩:=by
  obtain ⟨h01,h11⟩:=fundamental_columns g
  change (frameX.valᴴ*g.val*frameX.val) 0 0=_
  apply Complex.ext <;> simp [frameX,pairMat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    h01,h11,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring_nf <;> rw [halfC_sq] <;> ring

theorem columnY (g:SU2):(frameY⁻¹*g*frameY).val 0 0=⟨(g.val 0 0).re,-(g.val 1 0).re⟩:=by
  obtain ⟨h01,h11⟩:=fundamental_columns g
  change (frameY.valᴴ*g.val*frameY.val) 0 0=_
  apply Complex.ext <;> simp [frameY,pairMat,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    h01,h11,Complex.mul_re,Complex.mul_im,Complex.star_def] <;> ring_nf <;> rw [halfC_sq] <;> ring

theorem orthogonal_overlap (n:ℕ) (g:SU2) (k:Fin 3):
    overlap n ((frames3 k)⁻¹*g*frames3 k)=(radial g+axisSquare g k)^n:=by
  rw [overlap,highest,norm_pow,←pow_mul,Nat.mul_comm n 2,pow_mul,←Complex.normSq_eq_norm_sq]
  congr 1;fin_cases k <;> simp [frames3,axisSquare,radial,scalarPart,columnX,columnY,Complex.normSq_apply] <;> ring

def pattern (g:SU2):ℝ:=∏k:Fin 3,(radial g+axisSquare g k)

theorem determinant_return (n:ℕ) (g:SU2):returnProduct (fun _:Fin 3=>n) frames3 g=pattern g^n:=by
  unfold returnProduct pattern;simp_rw [orthogonal_overlap];rw [Finset.prod_pow]

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.determinant_return
