import LQG.Canonical.ADMConformalGreen

/-! On actual conformally flat charts the Yamabe transformation follows
from the Christoffel scalar curvature, not from assigning it as a formal
weight. For negative constant scalar curvature the maximum/minimum test
eliminates every nontrivial positive conformal multiplier. The existence
of a closed asymmetric hyperbolic quotient is an external theorem. -/
namespace LQG.Canonical.VarTetra.Metric
noncomputable section
open Matrix LQG.Canonical.ADMVariation LQG.Canonical.ADMVariation.Conformal
open LQG.Canonical.Vendor.Lightlike
def lapG (a u:V3→ℝ) (x:V3):ℝ:=lap u x/(a x)^4+
  2*(∑i,pd i a x*pd i u x)/(a x)^5
theorem yamabe (a u:V3→ℝ) (ha:ContDiff ℝ 2 a) (hu:ContDiff ℝ 2 u) {x:V3}
    (hn:a x≠0) (hm:u x≠0):
    scalarCurvature (spatial (fun y=>a y*u y)) x*(u x)^5=
      u x*scalarCurvature (spatial a) x-8*lapG a u x:=by
  rw [scalar_curvature _ (ha.mul hu) (mul_ne_zero hn hm),scalar_curvature _ ha hn,lap_product ha hu]
  unfold lapG;field_simp [hn,hm];ring
theorem negative_equation (a u:V3→ℝ) (ha:ContDiff ℝ 2 a) (hu:ContDiff ℝ 2 u) {x:V3}
    (hn:a x≠0) (hm:u x≠0) (hg:scalarCurvature (spatial a) x= -6)
    (hg':scalarCurvature (spatial (fun y=>a y*u y)) x= -6):
    8*lapG a u x=6*((u x)^5-u x):=by
  have e:=yamabe a u ha hu hn hm;rw [hg,hg'] at e;linarith
theorem sign_factor (r:ℝ):r^5-r=(r-1)*r*(r+1)*(r^2+1):=by ring
theorem upper {u lu:ℝ} (h:0<u) (hm:lu≤0) (e:8*lu=6*(u^5-u)):u≤1:=by
  by_contra! bad;rw [sign_factor] at e
  have H:0<(u-1)*u*(u+1)*(u^2+1):=by positivity
  linarith
theorem lower {u lu:ℝ} (h:0<u) (hm:0≤lu) (e:8*lu=6*(u^5-u)):1≤u:=by
  by_contra! bad;rw [sign_factor] at e
  have H:0<(1-u)*u*(u+1)*(u^2+1):=by positivity
  nlinarith
theorem rigidity {X:Type*} (u laplacian:X→ℝ) (hu:∀x,0<u x)
    (eqn:∀x,8*laplacian x=6*((u x)^5-u x)) (lo hi:X)
    (range:∀x,u lo≤u x ∧ u x≤u hi) (min_test:0≤laplacian lo) (max_test:laplacian hi≤0):
    u=fun _=>1:=by
  funext x;exact le_antisymm ((range x).2.trans (upper (hu hi) max_test (eqn hi)))
    ((lower (hu lo) min_test (eqn lo)).trans (range x).1)
#print axioms yamabe
#print axioms negative_equation
#print axioms rigidity
end
end LQG.Canonical.VarTetra.Metric
