import LQG.Continuum.BoostGaussian
/-! Two slowly varying same-color field strengths in *different* planes
sharing one lattice direction, Han 2612.40411v1 App.B (43),(45). Y1 is a
common Gaussian vector, so a product of the two known one-plane averages
would be invalid. Compute the common three-coordinate integral exactly
and keep higher powers explicitly restricted to this Gaussian truncation. -/
noncomputable section
open Real MeasureTheory
namespace LQG.Continuum.BoostGaussian
def lineGauss (b u x:ℝ):ℝ:=exp (-b*x^2+u*x)
theorem shifted_line {b:ℝ}(hb:0<b)(u:ℝ):
 (∫x:ℝ,lineGauss b u x)=exp (u^2/(4*b))*sqrt (π/b):=by
  have E(x:ℝ):lineGauss b u x=exp (u^2/(4*b))*exp (-b*(x-u/(2*b))^2):=by
    rw [←exp_add];unfold lineGauss;congr 1;field_simp;ring
  simp_rw [E];rw [integral_const_mul,integral_sub_right_eq_self (fun x:ℝ=>exp (-b*x^2)),integral_gaussian]
def threeSite (b t s:ℝ):ℝ:=∫x:ℝ,∫y:ℝ,∫z:ℝ,exp (-b*(x^2+y^2+z^2)+t*x*y+s*x*z)
theorem three_fixed {b:ℝ}(hb:0<b)(t s x:ℝ):
 (∫y:ℝ,∫z:ℝ,exp (-b*(x^2+y^2+z^2)+t*x*y+s*x*z))=
 (sqrt (π/b))^2*exp (-(b-(t^2+s^2)/(4*b))*x^2):=by
  have E(y z:ℝ):exp (-b*(x^2+y^2+z^2)+t*x*y+s*x*z)=
     (exp (-b*x^2)*lineGauss b (t*x) y)*lineGauss b (s*x) z:=by
    unfold lineGauss;rw [←exp_add,←exp_add];congr 1;ring
  simp_rw [E,integral_const_mul,shifted_line hb]
  rw [integral_mul_const,integral_const_mul,shifted_line hb]
  calc exp (-b*x^2)*(exp ((t*x)^2/(4*b))*sqrt (π/b))*(exp ((s*x)^2/(4*b))*sqrt (π/b))=
    (sqrt (π/b))^2*(exp (-b*x^2)*exp ((t*x)^2/(4*b))*exp ((s*x)^2/(4*b))):=by ring
       _=_:=by rw [←exp_add,←exp_add];congr 2;ring
theorem three_eval {b:ℝ}(hb:0<b)(t s:ℝ):
 threeSite b t s=(π/b)*sqrt (π/(b-(t^2+s^2)/(4*b))):=by
  unfold threeSite;simp_rw [three_fixed hb,integral_const_mul,integral_gaussian]
  rw [Real.sq_sqrt (div_nonneg pi_pos.le hb.le)]
/-- Two triples: (Y1^1,Y2^2,Y3^2) with signs ++, (Y1^2,Y2^1,Y3^1)
with signs --; the three longitudinal independent spectator Gaussians cancel. -/
def sharedInsertion (b t s:ℝ):ℝ:=threeSite b t s*threeSite b (-t) (-s)/(threeSite b 0 0)^2
theorem shared_ratio {b t s:ℝ}(hb:0<b)(h:t^2+s^2<4*b^2):
 sharedInsertion b t s=4*b^2/(4*b^2-t^2-s^2):=by
  have z:0<b-(t^2+s^2)/(4*b):=by apply sub_pos.mpr;apply (div_lt_iff₀ (by positivity)).mpr;linarith
  unfold sharedInsertion;rw [three_eval hb,three_eval hb,three_eval hb]
  simp only [neg_sq,zero_pow (by decide : 2≠0),zero_add,zero_div,sub_zero]
  rw [←sq,mul_pow,mul_pow,Real.sq_sqrt (div_nonneg pi_pos.le z.le),Real.sq_sqrt (div_nonneg pi_pos.le hb.le)]
  field_simp [hb.ne',z.ne',Real.pi_ne_zero,show 4*b^2-t^2-s^2≠0 by linarith];ring
theorem overlapping_planes {m g θ η:ℝ}(hm:0<m)(h:θ^2+η^2<144):
 sharedInsertion (precision m g) (vertex m g θ) (vertex m g η)=1/(1-(θ^2+η^2)/144):=by
  let b:=precision m g
  have hb:0<b:=by unfold b precision;positivity
  have V(x:ℝ):vertex m g x=b*x/6:=by unfold b vertex precision;ring
  have H:(b*θ/6)^2+(b*η/6)^2<4*b^2:=by nlinarith [mul_pos (sq_pos_of_pos hb) (sub_pos.mpr h)]
  rw [V,V,shared_ratio hb H]
  apply (div_eq_div_iff (show 4*b^2-(b*θ/6)^2-(b*η/6)^2≠0 by linarith) (show 1-(θ^2+η^2)/144≠0 by linarith)).mpr;ring
#print axioms three_eval
#print axioms overlapping_planes
end LQG.Continuum.BoostGaussian
