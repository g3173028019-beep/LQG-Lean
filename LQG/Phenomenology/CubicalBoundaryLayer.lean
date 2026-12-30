import LQG.Phenomenology.CubicalSmallHolonomy
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A nonuniform boundary layer in the unprojected large-spin limit
The raw gauge-fixed constraint response can decay at each fixed real
link without tending to zero uniformly. A sequence of links approaching
the identity at angles of order 1/√n leaves a nonzero limiting absolute
response. No graph-refinement or continuum-Hamiltonian inference follows.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.SpinDiff
open Filter Real Set
open scoped Topology
noncomputable section

def scaleInv (m:ℕ):ℝ:=1/((m:ℝ)+1)
def closeA (m:ℕ):ℝ:=Real.exp (-scaleInv m)
def closeB (m:ℕ):ℝ:=Real.sqrt (1-closeA m^2)
theorem scale_pos (m:ℕ):0<scaleInv m:=by unfold scaleInv;positivity
theorem scale_limit:Tendsto scaleInv atTop (𝓝 0):=by
  have h:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact h.const_div_atTop 1

theorem closeA_bounds (m:ℕ):0<closeA m ∧ closeA m≤1:=by
  constructor
  · exact exp_pos _
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (scale_pos m).le)

theorem closeB_sq (m:ℕ):closeB m^2=1-closeA m^2:=by
  apply sq_sqrt; nlinarith [mul_nonneg (sub_nonneg.mpr (closeA_bounds m).2) (show 0≤1+closeA m by positivity [(closeA_bounds m).1])]

def smallLink (m:ℕ):SU2:=meridian (closeA m) (closeB m) (by rw [closeB_sq];ring)

theorem scale_power (m:ℕ):closeA m^(m+1)=exp (-1):=by
  unfold closeA;rw [←exp_natCast_mul];congr 1
  push_cast;unfold scaleInv;field_simp [show (m:ℝ)+1≠0 by positivity]

theorem transverse_layer:Tendsto (fun m:ℕ=>((m:ℝ)+1)*closeB m^2) atTop (𝓝 2):=by
  have hx:Tendsto scaleInv atTop (𝓝[≠] 0):=tendsto_nhdsWithin_iff.mpr ⟨scale_limit,Eventually.of_forall (fun m=>(scale_pos m).ne')⟩
  have hd:HasDerivAt (fun x:ℝ=>1-exp (-2*x)) 2 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-2)).exp.const_sub 1)
  have hh:=(hasDerivAt_iff_tendsto_slope.mp hd).comp hx
  refine hh.congr (fun m=>?_);rw [Function.comp_apply,slope_def_field]
  rw [closeB_sq,closeA,←exp_natCast_mul];norm_num
  unfold scaleInv;field_simp [show (m:ℝ)+1≠0 by positivity]

theorem smallLink_limit:Tendsto smallLink atTop (𝓝 1):=by
  have hA:Tendsto closeA atTop (𝓝 1):=by
    change Tendsto (fun m=>exp (-scaleInv m)) atTop (𝓝 1)
    simpa only [Function.comp_def,neg_zero,exp_zero] using (continuous_exp.tendsto _).comp scale_limit.neg
  have hB:Tendsto closeB atTop (𝓝 0):=by
    change Tendsto (fun m=>sqrt (1-closeA m^2)) atTop (𝓝 0)
    simpa only [one_pow,sub_self,sqrt_zero] using ((hA.pow 2).const_sub 1).sqrt
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun m=>(smallLink m).val) atTop (𝓝 (1:Two))
  apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
  have hAc:Tendsto (fun m=>(closeA m:ℂ)) atTop (𝓝 1):=by simpa only [Function.comp_def,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto 1).comp hA
  have hBc:Tendsto (fun m=>(closeB m:ℂ)) atTop (𝓝 0):=by simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hB
  simp only [smallLink,meridian_mat]
  fin_cases i <;> fin_cases j <;> first
    | simpa [Function.comp_apply,Matrix.one_apply] using hAc
    | simpa [Function.comp_apply,Matrix.one_apply] using hBc
    | simpa [Function.comp_apply,Matrix.one_apply] using hBc.neg

theorem nonuniform_flux_limit (Fx Fy:SU2):
    Tendsto (fun m:ℕ=>fullZ 1 (rawThree (m+1) (m+1) (m+1) Fx Fy) (testTriple (smallLink m)))
      atTop (𝓝 (-(4:ℂ)*Complex.I*(Real.exp (-1):ℂ))):=by
  have hcomp:Tendsto (fun m:ℕ=>((((m:ℝ)+1)*closeB m^2:ℝ):ℂ)) atTop (𝓝 2):=by
    simpa only [Function.comp_def,Complex.ofReal_ofNat] using (Complex.continuous_ofReal.tendsto 2).comp transverse_layer
  rw [show -(4:ℂ)*Complex.I*(Real.exp (-1):ℂ)=(-2*Complex.I*(Real.exp (-1):ℂ))*2 by ring]
  apply (hcomp.const_mul (-2*Complex.I*(Real.exp (-1):ℂ))).congr;intro m
  rw [show fullZ 1 (rawThree (m+1) (m+1) (m+1) Fx Fy) (testTriple (smallLink m))=
        (1:ℂ)*(-2*Complex.I*((m+1:ℕ):ℂ)*(closeA m:ℂ)^(m+1)*(closeB m:ℂ)^2) from meridian_divergence _ _ _ (by omega) _ _ _ _ _ _]
  rw [←Complex.ofReal_pow (closeA m),scale_power];push_cast;ring

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.nonuniform_flux_limit
#print axioms LQG.Phenomenology.CubicalReduction.smallLink_limit
