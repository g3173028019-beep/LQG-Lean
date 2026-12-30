import LQG.Canonical.AOSHybridJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
open Real
def sigma (e q k x:ℝ):=w e x*sumF k (w e x)/(u q x)^2
def delta (e q k x:ℝ):=w e x*gapF k (w e x)/(u q x)^2
def tort (e q:ℝ)(f:ℝ→ℝ)(x:ℝ):=w e x/u q x*deriv f x
theorem dressed_jet {e q k x:ℝ}(he:1+e≠0)(hu:u q x≠0)(hd:den k (w e x)≠0)
 (hg:gapF k (w e x)≠0):Z e q k x*delta e q k x=tort e q (sigma e q k) x := by
 have hw:=w_slope e x he
 have hs:HasDerivAt (fun y=>sumF k (w e y)) (sum1 k (w e x)*w1 e x) x :=(sum_slope k _ hd).comp x hw
 have H:=(hw.fun_mul hs).fun_div ((u_slope q x).pow 2) (pow_ne_zero 2 hu)
 change Z e q k x*delta e q k x= w e x/u q x*deriv (fun y=>w e y*sumF k (w e y)/(u q y)^2) x
 have h := H.deriv
 simp only [Pi.pow_apply] at h
 rw [h];unfold Z regJ delta;field_simp [hu,hg] <;> ring
theorem Z_smooth {e q k x:ℝ}(he:1+e≠0)(hu:u q x≠0)(hd:den k (w e x)≠0)
 (hg:gapF k (w e x)≠0): ContDiffAt ℝ 1 (Z e q k) x := by
 have hw : ContDiffAt ℝ 1 (w e) x := by unfold w;fun_prop (disch:=positivity)
 have hV : ContDiffAt ℝ 1 (w1 e) x := by unfold w1;fun_prop (disch:=positivity)
 have hU : ContDiffAt ℝ 1 (u q) x := by unfold u;fun_prop
 have hdU : ContDiffAt ℝ 1 (u1 q) x := by unfold u1;fun_prop
 have hn : ContDiffAt ℝ 1 (num k) (w e x) := by unfold num;fun_prop
 have hD : ContDiffAt ℝ 1 (den k) (w e x) := by unfold den;fun_prop
 have hg0 : ContDiffAt ℝ 1 (gapF k) (w e x) := by unfold gapF;fun_prop (disch:=exact pow_ne_zero _ hd)
 have hG : ContDiffAt ℝ 1 (fun y=>gapF k (w e y)) x := hg0.comp x hw
 have hS0 : ContDiffAt ℝ 1 (sumF k) (w e x) := by unfold sumF;fun_prop
 have hS : ContDiffAt ℝ 1 (fun y=>sumF k (w e y)) x := hS0.comp x hw
 have h1 : ContDiffAt ℝ 1 (sum1 k) (w e x) := by unfold sum1 gap1;fun_prop (disch:=exact pow_ne_zero _ hd)
 have hS1 : ContDiffAt ℝ 1 (fun y=>sum1 k (w e y)) x := h1.comp x hw
 unfold Z regJ;fun_prop (disch:=first | exact hu | exact mul_ne_zero hu hg)
#print axioms dressed_jet
#print axioms Z_smooth
end
end LQG.Canonical.AOS.Hybrid
