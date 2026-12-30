import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/-! The oscillatory integral over the unique flat 4→2 bulk perturbation is
interpreted as an Abel limit, NOT a Lebesgue integral of the undamped phase.
This leaf independently obtains both branches of the one-loop factor. -/
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace LQG.Continuum.Pachner42
def axis (up:Bool):ℂ:=if up then I else -I
def coef (a:ℝ)(up:Bool)(ε:ℝ):ℂ:=(ε:ℂ)-(a:ℂ)/2*axis up
def regulated (a:ℝ)(up:Bool)(ε:ℝ):ℂ:=∫x:ℝ, Complex.exp (-coef a up ε*(x:ℂ)^2)
theorem abel_pivot (a:ℝ)(A:0<a)(up:Bool):coef a up 0≠0:=by
  have h:(a:ℂ)≠0:=by exact_mod_cast A.ne'
  cases up <;>simp [coef,axis,h]
theorem pivot_ratio (a:ℝ)(A:0<a)(up:Bool):
 (Real.pi:ℂ)/coef a up 0=↑(2*Real.pi/a)*axis up:=by
  apply (div_eq_iff (abel_pivot a A up)).mpr
  have h:(a:ℂ)≠0:=by exact_mod_cast A.ne'
  have j:axis up*axis up= -1:=by cases up <;>simp [axis,Complex.I_mul_I]
  push_cast;unfold coef;push_cast
  calc
    _ = -(Real.pi:ℂ)*(axis up*axis up):=by rw [j];ring
    _ = (2*↑Real.pi/↑a)*axis up*(0-↑a/2*axis up):=by
      field_simp [h];ring
def tendstoAux (a:ℝ)(up:Bool):Prop:=Tendsto (regulated a up) (𝓝[>] (0:ℝ)) (𝓝 (((Real.pi:ℂ)/coef a up 0)^(1/2:ℂ)))
theorem abel_phase (a:ℝ)(A:0<a)(up:Bool):
  Tendsto (regulated a up) (𝓝[>] (0:ℝ))
    (𝓝 ((Real.sqrt (2*Real.pi/a):ℂ)*Complex.exp ((Real.pi:ℂ)/4*axis up))):=by
  let b:=coef a up
  have N:=abel_pivot a A up
  have C:ContinuousAt (fun ε:ℝ=>(Real.pi:ℂ)/b ε) 0:=by
    apply continuousAt_const.div _ N
    change ContinuousAt (fun ε:ℝ=>(ε:ℂ)-(a:ℂ)/2*axis up) 0;fun_prop
  have q:0<2*Real.pi/a:=by positivity
  have cut:(Real.pi:ℂ)/b 0∈Complex.slitPlane:=by
    rw [show (Real.pi:ℂ)/b 0=_ from pivot_ratio a A up]
    apply Complex.mem_slitPlane_iff.mpr;right
    cases up <;>simp [axis,q.ne']
  have t:ContinuousAt (fun ε:ℝ=>((Real.pi:ℂ)/b ε)^(1/2:ℂ)) 0:=
    Filter.Tendsto.comp (g:=fun z:ℂ=>z^(1/2:ℂ)) (f:=fun ε:ℝ=>(Real.pi:ℂ)/b ε) (continuousAt_cpow_const cut).tendsto C.tendsto
  have F:tendstoAux a up := by
    dsimp [tendstoAux]
    apply t.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm;apply integral_gaussian_complex
    cases up <;>simpa [coef,axis] using hε
  have V: ((Real.pi:ℂ)/coef a up 0)^(1/2:ℂ)=
    (Real.sqrt (2*Real.pi/a):ℂ)*Complex.exp ((Real.pi:ℂ)/4*axis up):=by
    rw [pivot_ratio a A up,Complex.ofReal_mul_cpow q.le]
    have x:((2*Real.pi/a:ℝ):ℂ)^(1/2:ℂ)=↑(Real.sqrt (2*Real.pi/a)):=by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow q.le];push_cast;rfl
    rw [x];congr 1
    cases up <;>simp only [axis,Bool.false_eq_true,↓reduceIte,Complex.cpow_def_of_ne_zero Complex.I_ne_zero,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_I,Complex.log_neg_I] <;>congr 1 <;>ring
  exact V ▸ F
#print axioms abel_phase
end LQG.Continuum.Pachner42
