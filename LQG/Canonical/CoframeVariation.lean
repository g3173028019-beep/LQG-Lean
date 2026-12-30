import LQG.Canonical.ADMSmoothData

/-! # Actual phase-space first variations of the two triad variables
Every coframe tangent v can be written B·e at a nondegenerate coframe. Pulling
back the metric varies it by Bq+qBᵀ; varying the spatial cofactor genuinely
produces (tr B I−Bᵀ)E. Both are derivatives of the same path of coframes.
-/
namespace LQG.Canonical
open Matrix
noncomputable section

def deform (B : M3) (p : FiberForm) (a : Coord) : V3 := ∑ j, B a j • p j
def tangentMatrix (p v : FiberForm) : M3 := Matrix.of fun a b => dualFrame p b ⬝ᵥ v a

theorem deform_spans (p v : FiberForm) (hn : fiberDet p ≠ 0) :
    deform (tangentMatrix p v) p = v := by
  funext a; exact frame_resolution p hn (v a)

def pairVar (p v : FiberForm) (a b : Coord) := (v a ⨯₃ p b) + (p a ⨯₃ v b)
def cofVar (p v : FiberForm) : FiberForm := ![pairVar p v 1 2,pairVar p v 2 0,pairVar p v 0 1]

theorem cof_path (p v : FiberForm) (t : ℝ) (a : Coord) :
    fiberFlux (perturbRows p v t) a = fiberFlux p a + t • cofVar p v a + t^2 • fiberFlux v a := by
  have pair (i j : Coord) : (perturbRows p v t i) ⨯₃ (perturbRows p v t j) =
      p i ⨯₃ p j + t • pairVar p v i j + t^2 • (v i ⨯₃ v j) := by
    simp only [perturbRows,pairVar,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_add,smul_smul,pow_two]
    abel
  fin_cases a
  · exact pair 1 2
  · exact pair 2 0
  · exact pair 0 1

theorem cof_derivative (p v : FiberForm) (a j : Coord) :
    HasDerivAt (fun t => fiberFlux (perturbRows p v t) a j) (cofVar p v a j) 0 := by
  simp_rw [cof_path p v]
  have hd := (((hasDerivAt_const 0 (fiberFlux p a j)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (cofVar p v a j))).fun_add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (fiberFlux v a j)))
  simpa using hd

theorem cof_deform (p : FiberForm) (B : M3) (a : Coord) :
    cofVar p (deform B p) a = B.trace • fiberFlux p a -
      ∑ b, B b a • fiberFlux p b := by
  have e10 := (cross_anticomm (p 0) (p 1)).symm
  have e21 := (cross_anticomm (p 1) (p 2)).symm
  have e02 := (cross_anticomm (p 2) (p 0)).symm
  have ha : a=0 ∨ a=1 ∨ a=2 := by fin_cases a <;> decide
  rcases ha with h|h|h <;> subst a <;> simp only [cofVar,pairVar,deform,fiberFlux,cons_val,
    Matrix.trace,Matrix.diag_apply,Fin.sum_univ_three,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,cross_self,smul_zero,zero_add,add_zero,add_smul,
    e10,e21,e02,smul_neg] <;> abel

theorem metric_tangent (p : FiberForm) (B : M3) (a b : Coord) :
    ((deform B p a) ⬝ᵥ p b)+(p a ⬝ᵥ deform B p b)=
      (B*metricMat p + metricMat p*B.transpose) a b := by
  simp only [deform,sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,
    smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,metricMat_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem metric_path (p v : FiberForm) (a b : Coord) (t : ℝ) :
    metricMat (perturbRows p v t) a b =
      metricMat p a b + t*((v a ⬝ᵥ p b)+(p a ⬝ᵥ v b))+t^2*metricMat v a b := by
  simp only [metricMat_apply,perturbRows,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  ring

theorem metric_derivative (p : FiberForm) (B : M3) (a b : Coord) :
    HasDerivAt (fun t => metricMat (perturbRows p (deform B p) t) a b)
      ((B*metricMat p+metricMat p*B.transpose) a b) 0 := by
  simp_rw [metric_path p (deform B p),metric_tangent]
  have hd := (((hasDerivAt_const 0 (metricMat p a b)).fun_add
    ((hasDerivAt_id' (0:ℝ)).mul_const ((B*metricMat p+metricMat p*B.transpose) a b))).fun_add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (metricMat (deform B p) a b)))
  simpa using hd

#print axioms deform_spans
#print axioms cof_derivative
#print axioms cof_deform
#print axioms metric_derivative
end
end LQG.Canonical
