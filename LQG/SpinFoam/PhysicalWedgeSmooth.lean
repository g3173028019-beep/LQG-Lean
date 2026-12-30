import LQG.SpinFoam.HessianContact
import LQG.SpinFoam.PhysicalHessianPath

/-! Smoothness and local maximality of the real attenuation of the true
two-end EPRL kernel as a function of the *two transported spinors*.
These ambient functions allow contact comparisons without treating
the node matrices or the shared projective ray as independent in the
actual integration. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Real Filter
open scoped Topology ComplexConjugate
noncomputable section
abbrev Ends:=Spinor×Spinor
def fieldK(n:ℕ)(p:ℝ)(ξ η:Spinor)(x:Ends):ℂ:=coherentKernel n p x.1 x.2 ξ η
def fieldReal(n:ℕ)(ξ η:Spinor)(x:Ends):ℝ:=(n:ℝ)/2*Real.log (wedgeRatio x.1 x.2 ξ η)

theorem normSq_smooth :ContDiff ℝ 2 Complex.normSq:=by
  have r:=Complex.reCLM.contDiff (n:=2);have i:=Complex.imCLM.contDiff (n:=2)
  exact (r.mul r).add (i.mul i)
theorem size_smooth :ContDiff ℝ 2 sizeSq:=(normSq_smooth.comp contDiff_fst).add (normSq_smooth.comp contDiff_snd)
theorem herm_smooth (ξ:Spinor):ContDiff ℝ 2 (fun z=>herm z ξ):=by
  have c:ContDiff ℝ 2 (fun t:ℂ=>conj t):=Complex.conjCLE.contDiff
  change ContDiff ℝ 2 (fun z:Spinor=>conj z.1*ξ.1+conj z.2*ξ.2)
  exact ((c.comp contDiff_fst).mul contDiff_const).add ((c.comp contDiff_snd).mul contDiff_const)
theorem projection_smooth (ξ:Spinor){z:Spinor}(nz:z≠(0,0)):
    ContDiffAt ℝ 2 (fun x=>projection x ξ) z:=
  ((normSq_smooth.comp (herm_smooth ξ)).contDiffAt.div size_smooth.contDiffAt (sizeSq_pos nz).ne')
theorem rate_smooth {x:Ends}(a:x.1≠(0,0))(b:x.2≠(0,0))(ξ η:Spinor):
    ContDiffAt ℝ 2 (fun y:Ends=>wedgeRatio y.1 y.2 ξ η) x:=
  ((projection_smooth ξ a).comp x contDiffAt_fst).mul ((projection_smooth (antipode η) b).comp x contDiffAt_snd)
theorem real_peak_smooth(n:ℕ){x:Ends}(a:x.1≠(0,0))(b:x.2≠(0,0)){ξ η:Spinor}
    (f:sizeSq ξ=1)(g:sizeSq η=1)(sat:wedgeRatio x.1 x.2 ξ η=1):
   ContDiffAt ℝ 2 (fieldReal n ξ η) x ∧ IsLocalMax (fieldReal n ξ η) x:=by
  constructor
  · exact (contDiffAt_const.mul ((rate_smooth a b ξ η).log (by rw [sat];norm_num)))
  · change ∀ᶠ y in 𝓝 x,fieldReal n ξ η y≤fieldReal n ξ η x
    filter_upwards [continuous_fst.continuousAt.eventually_ne a,continuous_snd.continuousAt.eventually_ne b] with y ya yb
    simp only [fieldReal,sat,Real.log_one,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (mul_nonneg (projection_nonneg ..) (projection_nonneg ..)) (wedgeRatio_le_one ya yb f g))

theorem kernel_smooth(n:ℕ)(p:ℝ)(ξ η:Spinor){x:Ends}(a:x.1≠(0,0))(b:x.2≠(0,0)):
    ContDiffAt ℝ 2 (fieldK n p ξ η) x:=by
  let u(y:Ends):=sizeSq y.1;let v(y:Ends):=sizeSq y.2
  have U:ContDiffAt ℝ 2 u x:=(size_smooth.comp contDiff_fst).contDiffAt
  have V:ContDiffAt ℝ 2 v x:=(size_smooth.comp contDiff_snd).contDiffAt
  have A:0<u x:=sizeSq_pos a;have B:0<v x:=sizeSq_pos b
  have T:ContDiffAt ℝ 2 (fun y=>Real.log (v y/u y)) x:=(V.div U A.ne').log (div_pos B A).ne'
  have phase:ContDiffAt ℝ 2 (fun y=>Complex.exp (↑(p*Real.log (v y/u y))*I)) x:=
     ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul T)).mul contDiffAt_const).cexp
  have den:ContDiffAt ℝ 2 (fun y=>((Real.sqrt (u y*v y):ℝ):ℂ)) x:=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((U.mul V).sqrt (mul_pos A B).ne')
  have d0:((Real.sqrt (u x*v x):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos A B)).ne'
  have left:ContDiffAt ℝ 2 (fun y:Ends=>herm y.1 ξ) x:=(herm_smooth ξ).contDiffAt.comp x contDiffAt_fst
  have right:ContDiffAt ℝ 2 (fun y:Ends=>herm (antipode η) y.2) x:=by
    simp_rw [herm_swap (antipode η)]
    exact Complex.conjCLE.contDiff.contDiffAt.comp x ((herm_smooth (antipode η)).contDiffAt.comp x contDiffAt_snd)
  have ang:ContDiffAt ℝ 2 (fun y:Ends=>angular y.1 y.2 ξ η) x:=by
    simp only [angular,div_eq_mul_inv]
    exact (left.mul right).mul ((contDiffAt_inv (𝕜:=ℝ) d0).comp x den)
  exact phase.mul (ang.pow n)

#print axioms real_peak_smooth
#print axioms kernel_smooth
end
end LQG.SpinFoam.GroupHessian
