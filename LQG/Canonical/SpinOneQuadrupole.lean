import LQG.Canonical.HigherSpinHolonomy
/-! Actual j=1 example and its missing rank-two magnetic tensor.
The vector trace (III.60) is zero at this rotation, though the
holonomy itself is noncentral and its identity projection is not unitary.
The exact decomposition for a toral rotation includes Jz². -/
namespace LQG.Canonical.HigherSpinHolonomy
noncomputable section
open Matrix Complex
open LQG.Kinematics.Graph.SpinDiff
open LQG.Continuum.BoostJet (longitudinal_generator)
open Lightlike.SU2 (spinMat spinMat_diagonal torus)
def unitI : Complex.I*star Complex.I=1:=by simp
def Dpi:=rotation 2 Complex.I unitI
theorem pi_matrix:Dpi=diagonal ![(-1:ℂ),1,-1]:=by
  unfold Dpi rotation
  rw [torus,spinMat_diagonal]
  congr 1;funext k;fin_cases k <;> norm_num [Complex.I_sq]
theorem scalar_projection:Dpi.trace/3=(-1/3:ℂ):=by
  rw [pi_matrix,trace_diagonal]; change (∑ k:Fin 3,![-1,1,-1] k)/(3:ℂ)=_; norm_num [Fin.sum_univ_three,map_ofNat]
theorem vector_projection (a:Cartesian):(Dpi*((-Complex.I) • J 2 a)).trace=0:=by
  rw [pi_matrix];simp only [trace,diag,diagonal_mul,smul_apply,smul_eq_mul]; change (∑ k:Fin 3,_)=(0:ℂ);rw [Fin.sum_univ_three]
  cases a with
  | x=>simp [(xy_diagonal 2 _).1]
  | y=>simp [(xy_diagonal 2 _).2]
  | z=>norm_num [longitudinal_generator]
def residual : LQG.Kinematics.Graph.SpinDiff.Small 2:=Dpi-(Dpi.trace/3) •(1:_)
theorem missing_quadrupole:residual=diagonal ![(-2/3:ℂ),4/3,-2/3]:=by
  rw [residual,scalar_projection,pi_matrix,←diagonal_one,←diagonal_smul,diagonal_sub]
  congr 1;funext k;fin_cases k <;>norm_num
theorem lost_weight:(residualᴴ*residual).trace=(8/3:ℂ):=by
  rw [missing_quadrupole,diagonal_conjTranspose,diagonal_mul_diagonal,trace_diagonal]
  change (∑ k:Fin 3,_)=_; norm_num [Fin.sum_univ_three,map_ofNat]
theorem torus_rodrigues (z:ℂ) (h:z*star z=1):
    rotation 2 z h=(1:_)+((z^2-star z^2)/2) • J 2 .z+
      ((z^2+star z^2)/2-1) • (J 2 .z)^2:=by
  unfold rotation;rw [torus,spinMat_diagonal,longitudinal_generator,pow_two (diagonal _),
    diagonal_mul_diagonal,←diagonal_one,←diagonal_smul,←diagonal_smul,diagonal_add,diagonal_add]
  congr 1;funext k;fin_cases k <;> norm_num [h] <;> first|exact h|ring
#print axioms pi_matrix
#print axioms vector_projection
#print axioms lost_weight
#print axioms torus_rodrigues
end
end LQG.Canonical.HigherSpinHolonomy
