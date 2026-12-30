import LQG.Continuum.SharedPlaneGaussian
/-! Three color-noncommuting slowly varying strengths in the 12,23,31
planes, within *only* the Gaussian boost sector of Han (43),(45). Positive
terms in the oriented scalar triple couple (Y1^1,Y2^2,Y3^3) in a triangle;
the other three terms couple disjoint pairs. This produces a mixed cubic
term despite every off-diagonal quadratic covariance being zero. -/
noncomputable section
open Real MeasureTheory
namespace LQG.Continuum.BoostGaussian
def triangle (b a:ℝ):ℝ:=∫x:ℝ,∫y:ℝ,∫z:ℝ,exp (-b*(x^2+y^2+z^2)-2*b*a*(x*y+y*z+z*x))
theorem triangle_pair {b:ℝ}(hb:0<b)(a:ℝ):
 triangle b a=sqrt (π/b)*paired (b*(1-a^2)) (-2*b*a*(1-a)):=by
  have inner (x y:ℝ):(∫z:ℝ,exp (-b*(x^2+y^2+z^2)-2*b*a*(x*y+y*z+z*x)))=
     sqrt (π/b)*exp (-(b*(1-a^2))*(x^2+y^2)+(-2*b*a*(1-a))*x*y):=by
    have E(z:ℝ):exp (-b*(x^2+y^2+z^2)-2*b*a*(x*y+y*z+z*x))=
      exp (-b*(x^2+y^2)-2*b*a*x*y)*lineGauss b (-2*b*a*(x+y)) z:=by
      unfold lineGauss;rw [←exp_add];congr 1;ring
    simp_rw [E,integral_const_mul,shifted_line hb]
    rw [←mul_assoc,←exp_add,mul_comm (exp _)]
    congr 2;field_simp [hb.ne'];ring
  unfold triangle paired;simp_rw [inner,integral_const_mul]
theorem pair_square {b:ℝ}(hb:0<b){a:ℝ}(ha:a^2<1):
 (paired b (2*b*a)/paired b 0)^2=1/(1-a^2):=by
  have E:paired b (-(2*b*a))=paired b (2*b*a):=by simp only [paired_eval hb,neg_sq]
  have h:(2*b*a)^2<4*b^2:=by nlinarith [mul_pos (sq_pos_of_pos hb) (sub_pos.mpr ha)]
  have R:=ratio_eval hb h
  unfold ratio at R;rw [E,←sq] at R
  rw [div_pow,R];apply (div_eq_div_iff (show 4*b^2-(2*b*a)^2≠0 by linarith) (sub_ne_zero.mpr ha.ne')).mpr;ring
theorem triangle_square {b a:ℝ}(hb:0<b)(lo: -(1/2:ℝ)<a)(hi:a<1):
 (triangle b a/triangle b 0)^2=1/((1+2*a)*(1-a)^2):=by
  have hp:0<1+a:=by linarith
  have hn:0<1-a:=by linarith
  have hz:0<1+2*a:=by linarith
  have t:0<1-a^2:=by nlinarith [mul_pos hn hp]
  let c:=b*(1-a^2)
  let d:=b*(1-a)*(1+2*a)/(1+a)
  have cp:0<c:=mul_pos hb t
  have dp:0<d:=by dsimp [d];positivity
  have eq:c-(-2*b*a*(1-a))^2/(4*c)=d:=by
    dsimp [c,d];field_simp [hb.ne',t.ne',hp.ne'];ring
  have T:triangle b a=sqrt (π/b)*(sqrt (π/c)*sqrt (π/d)):=by rw [triangle_pair hb,paired_eval cp,eq]
  have Z:triangle b 0=sqrt (π/b)*(sqrt (π/b)*sqrt (π/b)):=by
    rw [triangle_pair hb];simp [paired_eval hb]
  rw [T,Z,div_pow,mul_pow,mul_pow,mul_pow,mul_pow,
     Real.sq_sqrt (div_nonneg pi_pos.le hb.le),Real.sq_sqrt (div_nonneg pi_pos.le cp.le),Real.sq_sqrt (div_nonneg pi_pos.le dp.le)]
  have K: c*d=b^2*(1+2*a)*(1-a)^2:=by dsimp [c,d];field_simp [hp.ne'];ring
  field_simp [hb.ne',cp.ne',dp.ne',Real.pi_ne_zero,hz.ne',hn.ne'];nlinarith [K]
def cyclicFactor (b a:ℝ):ℝ:=(triangle b a/triangle b 0)*(paired b (2*b*a)/paired b 0)^3
theorem three_colors {b a:ℝ}(hb:0<b)(lo: -(1/2:ℝ)<a)(hi:a<1):
 (cyclicFactor b a)^2=1/((1+2*a)*(1-a)^2*(1-a^2)^3):=by
  have hs:a^2<1:=by nlinarith [mul_pos (show 0<1-a by linarith) (show 0<1+a by linarith)]
  unfold cyclicFactor;rw [mul_pow,show ∀x:ℝ,(x^3)^2=(x^2)^3 by intro x;ring,triangle_square hb lo hi,pair_square hb hs]
  simp only [one_div,mul_inv_rev,inv_pow];ring
#print axioms triangle_pair
#print axioms three_colors
end LQG.Continuum.BoostGaussian
