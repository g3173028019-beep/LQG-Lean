import LQG.Canonical.SphereOnShell
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Lapses both vanish at the interval endpoints; no surface term
supports the result. In the units {p,a}={K,b}={φ,Π}=1 and δ=1, the
actual antisymmetrized gravitational plus massless-scalar bracket
integrates to −1/30 on data satisfying both total constraints
everywhere. The open constraint algebra here is the unmodified matter
coupling, not vacuum spherical LQG or the full theory. -/
namespace LQG.Canonical.Sphere.Matter.Example
noncomputable section
open MeasureTheory Set
open scoped ContDiff
def N:Fld:=⟨fun x=>x*(1-x),by fun_prop⟩
def ratio:Fld:=⟨fun x=> -Real.exp (-3*x)/6-Real.exp (-x)+Real.exp x/2,by fun_prop⟩
def M:Fld:=⟨fun x=>N x*ratio x,by unfold N ratio;fun_prop⟩
theorem dRatio (x:ℝ):ratio.dx x=Real.exp (-3*x)/2+Real.exp (-x)+Real.exp x/2:=by
  have ha:=(((hasDerivAt_id' x).const_mul (-3:ℝ)).exp.neg.div_const 6)
  have hb:=((hasDerivAt_id' x).neg.exp)
  have h:=(ha.sub hb).add ((Real.hasDerivAt_exp x).div_const 2)
  have h':HasDerivAt ratio.val (Real.exp (-3*x)/2+Real.exp (-x)+Real.exp x/2) x:=by
    apply HasDerivAt.congr_deriv h
    simp only [Pi.neg_apply];ring
  exact h'.deriv
theorem W_square (x:ℝ):W N M x=(N x)^2*ratio.dx x:=by
  have h:M.dx x=N.dx x*ratio x+N x*ratio.dx x:=((N.hd x).mul (ratio.hd x)).deriv
  unfold W;rw [h];change N x*(N.dx x*ratio x+N x*ratio.dx x)-N x*ratio x*N.dx x=_;ring
theorem weighted (x:ℝ):W N M x*(radialD data x+matterD x)= -(N x)^2:=by
  rw [W_square,nonzero_density,dRatio]
  have h3:Real.exp (-3*x)=(Real.exp x)⁻¹^3:=by
    rw [show -3*x= -(x+x+x) by ring,Real.exp_neg,Real.exp_add,Real.exp_add];ring
  rw [h3,Real.exp_neg]
  have h:=Real.exp_pos x;have h1:0<1+(Real.exp x)^2:=by positivity
  field_simp [h.ne',h1.ne'];ring
def matterTerm (x:ℝ):ℝ:=PB (N x) (N.dx x) (M x) (M.dx x) 1 1 (-vv x) 1 0 0
theorem actual_matter (x:ℝ):matterTerm x=W N M x*matterD x:=by
  unfold matterTerm;rw [scalar_bracket _ _ _ _ _ _ _ _ _ _ one_ne_zero one_ne_zero]
  simp [W,matterD]
theorem no_defect (x:ℝ):anomaly data x=0:=by
  change defect 1 1 (unit.dx x) _ _=0
  simp [defect,unit_dx]
theorem boundary_zero (x:ℝ) (hn:N x=0):flux data N M x=0:=by
  unfold flux current;rw [W_square,hn];ring
theorem N_integral:(∫x in (0:ℝ)..1, -(N x)^2)= -1/30:=by
  let F (x:ℝ):ℝ:= -x^3/3+x^4/2-x^5/5
  have h (x:ℝ):HasDerivAt F (-(N x)^2) x:=by
    apply HasDerivAt.congr_deriv (((((hasDerivAt_id' x).pow 3).neg.div_const 3).add
      (((hasDerivAt_id' x).pow 4).div_const 2)).sub (((hasDerivAt_id' x).pow 5).div_const 5))
    unfold N;norm_num;ring
  have hc:Continuous (fun x=> -(N x)^2):=(N.cont.pow 2).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>h x) (hc.intervalIntegrable ..)]
  norm_num [F]
theorem surface_obstruction:
    (∀x,gravH x+matterH x=0 ∧ gravD x+matterD x=0) ∧
    (∫x in (0:ℝ)..1,localPB data N M x+matterTerm x)= -1/30:=by
  refine ⟨full_surface,?_⟩
  have hj:Continuous (localPB data N M):=by
    convert (spatial_cont data N M).sub (fluxDx_cont data N M) using 1
    funext x;change localPB data N M x=W N M x*(radialD data x+anomaly data x)-fluxDx data N M x;linarith [density_identity data N M x]
  have hs:Continuous (fun x=>W N M x*matterD x):=by
    unfold W matterD vv;fun_prop (disch:=intro x;positivity)
  have hg:=integrated data N M 0 1
  rw [boundary_zero 0 (by simp [N]),boundary_zero 1 (by simp [N])] at hg
  simp only [sub_self,add_zero,no_defect] at hg
  simp_rw [actual_matter]
  rw [intervalIntegral.integral_add (hj.intervalIntegrable ..) (hs.intervalIntegrable ..),hg]
  have hd:Continuous (fun x=>W N M x*radialD data x):=by
    simpa only [no_defect,add_zero] using spatial_cont data N M
  rw [←intervalIntegral.integral_add (hd.intervalIntegrable ..) (hs.intervalIntegrable ..)]
  simp_rw [←mul_add,weighted]
  exact N_integral
#print axioms weighted
#print axioms surface_obstruction
end
end LQG.Canonical.Sphere.Matter.Example
