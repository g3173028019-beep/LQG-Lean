import LQG.Canonical.ADMLinearScalar

/-! The momentum derivative of the transferred ADM Hamiltonian density
at the Euclidean spatial metric. The supermetric trace term and factor 2
are obtained by varying spatial momentum itself, not put into a bracket
formula. Geometrized units 16πG=1. -/
namespace LQG.Canonical.ADMVariation
open Matrix Vendor.Lightlike
noncomputable section
set_option backward.isDefEq.respectTransparency false

def kinetic (q p:M3) : ℝ := ((q*p*q*p).trace - (1/2:ℝ)*((q*p).trace)^2)/Real.sqrt q.det
def flatK (p:M3) := (p*p).trace-(1/2:ℝ)*p.trace^2
def superVelocity (P:M3) : M3 := (2:ℝ) • P-P.trace • 1
def innerTensor (A B:M3) := ∑i,∑j,A i j*B i j

theorem kinetic_physical (g π:Tensor) (x:V3) : Vendor.Lightlike.Canonical.kineticDensity g π x=kinetic (g x) (π x) := by
  simp [Vendor.Lightlike.Canonical.kineticDensity,kinetic]; norm_num

theorem at_flat (p:M3) : kinetic 1 p=flatK p := by simp [kinetic,flatK]

theorem vary_pi (p z:M3) (s:ℝ) : flatK (p+s • z)=flatK p+
    s*(2*(p*z).trace-p.trace*z.trace)+s^2*flatK z := by
  simp only [flatK,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,smul_smul,smul_eq_mul,Matrix.trace_mul_comm z p]
  ring

theorem pair_trace (p z:M3) : innerTensor (superVelocity p) z=2*(pᵀ*z).trace-p.trace*z.trace := by
  simp [innerTensor,superVelocity,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]
  ring

theorem momentum_direction (p z:M3) (hs:pᵀ=p) :
    HasDerivAt (fun s:ℝ=>kinetic 1 (p+s • z)) (innerTensor (superVelocity p) z) 0 := by
  simp_rw [at_flat,vary_pi]
  rw [pair_trace,hs]
  have h:=((hasDerivAt_const (0:ℝ) (flatK p)).fun_add
      ((hasDerivAt_id' (0:ℝ)).mul_const (2*(p*z).trace-p.trace*z.trace))).fun_add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (flatK z))
  simpa using h

theorem metric_kinetic_diff (p b:M3) :
    DifferentiableAt ℝ (fun s:ℝ=>kinetic (1+s • b) p) 0 := by
  let Q := fun s:ℝ=>(1:M3)+s • b
  have h (i j:Coord) : Differentiable ℝ (fun s:ℝ=>Q s i j) := by change Differentiable ℝ (fun s:ℝ=>(1:M3) i j+s*b i j); fun_prop
  have d : Differentiable ℝ (fun s=>(Q s).det) := by simp only [Matrix.det_fin_three];fun_prop
  have hd : (Q 0).det ≠ 0 := by simp [Q]
  have num : Differentiable ℝ (fun s=>(Q s*p*Q s*p).trace-(1/2:ℝ)*((Q s*p).trace)^2) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_three]; fun_prop
  exact (num 0).div ((d 0).sqrt hd) (by simp [Q])

#print axioms momentum_direction
#print axioms metric_kinetic_diff
end
end LQG.Canonical.ADMVariation
