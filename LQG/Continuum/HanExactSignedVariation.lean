import LQG.Continuum.HanNoncompactGramMoments
/-! Exact total variation of a signed microscopic density after normalizing
it and its absolute value *separately*. Applies to signed real weights on
infinite Haar measure spaces, without compactness or bounded total Haar. -/
noncomputable section
open MeasureTheory
namespace LQG.Continuum.Pocket
variable {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
private theorem point_variation (x:ℝ){a z d:ℝ}(ha:0<a)(hz:0<z)(hd:0≤ d)(h1:d≤1)(h:z/a=d):
 |x/z-|x|/a|=(|x|-d*x)/z:=by
  have E:x/z-|x|/a=(x-d*|x|)/z:=by rw [←h];field_simp <;> ring
  rw [E,abs_div,abs_of_pos hz];congr 1
  by_cases p:0≤x
  · rw [abs_of_nonneg p,abs_of_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) p]:0≤x-d*x)]
  · have n:=lt_of_not_ge p
    rw [abs_of_neg n,abs_of_nonpos (by nlinarith only [n.le,mul_nonpos_of_nonneg_of_nonpos hd n.le]:x-d*(-x)≤0)]
    ring
theorem true_density_distance {f:Ω→ℝ}(I:Integrable f μ)(ha:0<∫x,|f x| ∂μ)(hz:0<∫x,f x ∂μ):
 let a:=∫x,|f x| ∂μ;let z:=∫x,f x ∂μ;let d:=z/a
 (∫x,abs (f x/z-|f x|/a) ∂μ)=(1-d^2)/d:=by
  let a:=∫x,|f x| ∂μ;let z:=∫x,f x ∂μ;let d:=z/a
  change (∫x,abs (f x/z-|f x|/a) ∂μ)=(1-d^2)/d
  have d0:0<d:=div_pos hz ha
  have d1:d≤1:=(div_le_one ha).mpr (integral_mono I I.abs (fun x=>le_abs_self _))
  have F:(fun x=>abs (f x/z-|f x|/a))=fun x=>(|f x|-d*f x)/z:=
    funext (fun x=>point_variation _ ha hz d0.le d1 rfl)
  rw [F,integral_div,integral_sub I.abs (I.const_mul d),integral_const_mul]
  change (a-d*z)/z=(1-d^2)/d
  have an:a≠0:=ha.ne';have zn:z≠0:=hz.ne'
  change (a-(z/a)*z)/z=(1-(z/a)^2)/(z/a);field_simp [an,zn] <;>ring
theorem bounded_probe_distance {f h:Ω→ℝ}(I:Integrable f μ)(J:Integrable h μ)
 {O:Ω→ℝ}(M:Measurable O)(B:∀x,|O x|≤1):
 abs ((∫x,O x*f x ∂μ)-(∫x,O x*h x ∂μ))≤∫x,abs (f x-h x) ∂μ:=by
  have bounded {g:Ω→ℝ}(G:Integrable g μ):Integrable (fun x=>O x*g x) μ:=by
    apply G.norm.mono' (M.aestronglyMeasurable.mul G.aestronglyMeasurable)
    exact ae_of_all _ fun x=>by simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,one_mul] using mul_le_mul_of_nonneg_right (B x) (abs_nonneg (g x))
  rw [←integral_sub (bounded I) (bounded J)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((bounded I).sub (bounded J)).abs (I.sub J).abs
  intro x;change abs (O x*f x-O x*h x)≤abs (f x-h x);rw [←mul_sub,abs_mul];simpa using mul_le_mul_of_nonneg_right (B x) (abs_nonneg (f x-h x))
#print axioms true_density_distance
#print axioms bounded_probe_distance
end LQG.Continuum.Pocket
