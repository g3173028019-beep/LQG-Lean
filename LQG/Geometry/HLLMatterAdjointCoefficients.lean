import LQG.Geometry.HLLMatterAngularCovariance
import LQG.Geometry.HLLMatterPauliContraction

/-! Fundamental SU(2) adjoint coefficients for the actual source
angular semiconjugacy of the physical current. No arbitrary rotation
or presumed adjoint-representation matrix enters. -/
namespace LQG.Geometry.HLLMatterAdjointCoefficients
open Matrix Finset
open LQG.Kinematics.Graph.SpinDiff
open LQG.Canonical.HLLGaugeMatrixAlgebra
open scoped Matrix
noncomputable section

def H (a : Fin 3) : Two := if a=0 then half .x else if a=1 then half .y else half .z

theorem H_trace (a : Fin 3) : trace (H a)=0 := by
  fin_cases a <;> norm_num [H,half,trace,diag_apply,Fin.sum_univ_two]

theorem H_basis (X : Two) (hX : trace X=0) :
    ∑ a : Fin 3,(2*trace (H a*X)) • H a=X := by
  have ht : X 0 0+X 1 1=0 := by simpa [trace,diag_apply,Fin.sum_univ_two] using hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,H,half,trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;> (try ring_nf) <;>
    first | linear_combination (1/2:ℂ)*ht | linear_combination (-1/2:ℂ)*ht | rfl

def coeff (g : Two) (a b : Fin 3) : ℂ := 2*trace (H b*(star g*H a*g))

theorem transform_trace (g : Two) (hg : g*star g=1) (a : Fin 3) :
    trace (star g*H a*g)=0 := by
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hg,Matrix.one_mul,H_trace]

theorem lowerBasis (g : Two) (hg : g*star g=1) (a : Fin 3) :
    star g*H a*g = ∑ b : Fin 3, coeff g a b • H b :=
  (H_basis _ (transform_trace g hg a)).symm

theorem transformedCoefficient (g : Two) (a b : Fin 3) :
    coeff g a b = 2*trace (H a*(g*H b*star g)) := by
  unfold coeff
  apply congrArg ((2:ℂ) * ·)
  calc
    trace (H b*(star g*H a*g)) = trace ((H b*star g)*H a*g) := by
      exact congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
    _ = trace (g*((H b*star g)*H a)) := Matrix.trace_mul_comm _ _
    _ = trace ((g*H b*star g)*H a) := by
      exact congrArg Matrix.trace (by simp only [Matrix.mul_assoc])
    _ = _ := Matrix.trace_mul_comm _ _

theorem upperBasis (g : Two) (hg : star g*g=1) (b : Fin 3) :
    g*H b*star g = ∑ a : Fin 3, coeff g a b • H a := by
  have ht : trace (g*H b*star g)=0 := by
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hg,Matrix.one_mul,H_trace]
  symm
  simp_rw [transformedCoefficient]
  exact H_basis _ ht

def eps (a b c : Fin 3) : ℂ :=
  if (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) then 1
  else if (a=1 ∧ b=0 ∧ c=2) ∨ (a=2 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=1) then -1
  else 0

theorem half_pair (a b : Fin 3) :
    2*trace (H a*H b)=if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
  norm_num [H,half,trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

theorem H_bracket (a b : Fin 3) :
    H a*H b-H b*H a=Complex.I • (∑ c : Fin 3,eps a b c • H c) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [H,half,eps,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,smul_eq_mul,Complex.I_sq] <;> ring_nf <;> norm_num [Complex.I_sq]

def extract (a : Fin 3) : Two →ₗ[ℂ] ℂ where
  toFun X := 2*trace (H a*X)
  map_add' X Y := by simp [Matrix.mul_add,Matrix.trace_add,mul_add]
  map_smul' z X := by simp [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_left_comm]

theorem extract_H (a b : Fin 3) :
    extract a (H b)=if a=b then 1 else 0 := half_pair a b

theorem extract_bracket (a b c : Fin 3) :
    extract a (H b*H c-H c*H b)=Complex.I*eps b c a := by
  rw [H_bracket,map_smul,map_sum]
  simp only [map_smul,extract_H,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq']

theorem rotation_cross (g : Two) (hg : star g*g=1) (a d e : Fin 3) :
    (∑ b : Fin 3,∑ c : Fin 3,coeff g b d*coeff g c e*eps b c a) =
      ∑ f : Fin 3,eps d e f*coeff g a f := by
  let U := fun b=>g*H b*star g
  have hU (b : Fin 3) : U b=∑ a : Fin 3,coeff g a b • H a := upperBasis g hg b
  have hb : U d*U e-U e*U d=g*(H d*H e-H e*H d)*star g := by
    unfold U
    rw [Matrix.mul_sub,Matrix.sub_mul]
    have hmul (X Y : Two) : (g*X*star g)*(g*Y*star g)=g*(X*Y)*star g := by
      calc
        _ = g*X*(star g*g)*Y*star g := by noncomm_ring
        _ = _ := by rw [hg,Matrix.mul_one,Matrix.mul_assoc g]
    rw [hmul,hmul]
  have hleft :
      extract a (U d*U e-U e*U d) =
        Complex.I*(∑ b : Fin 3,∑ c : Fin 3,coeff g b d*coeff g c e*eps b c a) := by
    rw [hU d,hU e,Finset.sum_mul_sum,Finset.sum_mul_sum]
    rw [Finset.sum_comm (f:=fun c b=>(coeff g c e • H c)*(coeff g b d • H b))]
    simp only [←Finset.sum_sub_distrib,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp_rw [mul_comm (coeff g _ e) (coeff g _ d),←smul_sub]
    simp only [map_sum,map_smul,extract_bracket,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hright :
      extract a (g*(H d*H e-H e*H d)*star g) =
        Complex.I*(∑ f : Fin 3,eps d e f*coeff g a f) := by
    rw [H_bracket,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,map_smul,map_sum]
    simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,smul_eq_mul,coeff]
    have ha (f : Fin 3) : extract a (U f)=coeff g a f := by
      rw [hU,map_sum]
      simp only [map_smul,extract_H,smul_eq_mul,mul_ite,mul_one,mul_zero]
      simp [Finset.sum_ite_eq']
    change Complex.I*(∑ f : Fin 3,eps d e f*extract a (U f)) =
      Complex.I*(∑ f : Fin 3,eps d e f*coeff g a f)
    simp only [ha]
  have hh := congrArg (extract a) hb
  rw [hleft,hright] at hh
  exact mul_left_cancel₀ Complex.I_ne_zero hh

#print axioms H_basis
#print axioms lowerBasis
#print axioms upperBasis
#print axioms rotation_cross
end
end LQG.Geometry.HLLMatterAdjointCoefficients
