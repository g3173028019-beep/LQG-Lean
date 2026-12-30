import LQG.Phenomenology.QuantumDensityAction
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summable squared defect from the constant hopping lattice
The normalized off-diagonal coefficient is *larger* than 1/4, so a
naive row-sum positivity bound gives the wrong critical density. Its
squared excess nevertheless has a telescoping upper majorant 1/64,
which controls long oscillatory volume-lattice packets uniformly.
-/
namespace LQG.Phenomenology.QuantumDensity
open Real Finset Filter
open scoped BigOperators Topology
noncomputable section

def defect (j:ℕ):=hopping j-1/4
def tailBudget (j:ℕ):ℝ:=(1/64:ℝ)/((j:ℝ)+1)
theorem hopping_square (j:ℕ):hopping j^2=1/16+1/(64*((j:ℝ)+1)*((j:ℝ)+2)):=by
  unfold hopping edge;rw [div_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  push_cast;field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity];ring

theorem defect_bounds (j:ℕ):0≤defect j ∧ defect j^2≤tailBudget j-tailBudget (j+1):=by
  have hp:0≤hopping j:=by unfold hopping;positivity [edge_pos (j+1)]
  have hq:0<1/(64*((j:ℝ)+1)*((j:ℝ)+2)):=by positivity
  have hh:=hopping_square j
  have hL:1/4≤hopping j:=by
    by_contra! hz
    nlinarith [mul_pos (sub_pos.mpr hz) (show 0<(1/4:ℝ)+hopping j by positivity)]
  have he:tailBudget j-tailBudget (j+1)=1/(64*((j:ℝ)+1)*((j:ℝ)+2)):=by
    unfold tailBudget;push_cast
    rw [show (j:ℝ)+1+1=(j:ℝ)+2 by ring]
    field_simp [show (j:ℝ)+1≠0 by positivity,show (j:ℝ)+2≠0 by positivity];ring
  rw [he];unfold defect;constructor <;> nlinarith

theorem defect_sum_le (N:ℕ):(∑j∈range N,defect j^2)≤1/64-tailBudget N:=by
  induction N with
  | zero=>simp [tailBudget]
  | succ n ih=>rw [sum_range_succ];linarith [(defect_bounds n).2]

theorem defect_summable : Summable (fun j=>defect j^2):=summable_of_sum_range_le
  (c:=(1/64:ℝ)) (fun j=>sq_nonneg _) (fun N=>(defect_sum_le N).trans
    (sub_le_self _ (by unfold tailBudget;positivity)))

theorem defect_total : (∑'j:ℕ,defect j^2)≤1/64:=by
  apply le_of_tendsto defect_summable.hasSum.tendsto_sum_nat
  exact Eventually.of_forall (fun N=>(defect_sum_le N).trans (sub_le_self _ (by unfold tailBudget;positivity)))

theorem boundary_row (f:Hilb):dimensionlessDensity f 0=(1/2:ℂ)*f 0-(hopping 0:ℂ)*f 1:=by
  have h0:diffusionOp f 0=(lower 0:ℂ)*f 0:=by
    change derivativeAmp f 0=_;simp [derivativeAmp,fromScaled,amp,lower]
  rw [adjoint_row,h0,derivative_succ]
  have h₁ : (lower 0:ℂ)^2+(upper 0:ℂ)^2=1/2:=by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg Complex.ofReal (row_coeff 0).1
  have h₂ : (upper 0:ℂ)*(lower 1:ℂ)=(hopping 0:ℂ):=by exact_mod_cast (row_coeff 0).2
  linear_combination f 0*h₁-f 1*h₂

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.boundary_row
#print axioms LQG.Phenomenology.QuantumDensity.defect_total
