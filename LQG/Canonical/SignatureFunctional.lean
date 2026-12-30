import LQG.Canonical.SignatureDensity
import LQG.Canonical.ADMConformalAction
/-! Independent momentum and metric derivatives of the signed Hamiltonian.
No canonical direction is guessed: arbitrary (including traceless) momentum
variations of the full density fix its metric velocity. Both smeared metric
variations use compact support and the actual Christoffel-based action. -/
namespace LQG.Canonical.Signature
noncomputable section
open Matrix MeasureTheory ADMVariation ADMVariation.Conformal
def S (s:ℝ) (μ:Measure V3) (N:V3→ℝ) (g P:Tensor):ℝ:=s*action μ N g P+(1-s)*action μ N g 0
theorem smear (s:ℝ) (μ:Measure V3) (N:V3→ℝ) (g P:Tensor)
    (hP:Integrable (fun x=>N x*H g P x) μ) (h0:Integrable (fun x=>N x*H g 0 x) μ):
    S s μ N g P=∫x,N x*Hs s g P x ∂μ:=by
  unfold S action
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hP.const_mul s) (h0.const_mul (1-s))]
  apply integral_congr_ae;filter_upwards with x;unfold Hs;ring
theorem zero_mom:momentum (fun _:V3=>0)=0:=by funext x;simp [momentum,iso]
theorem momentum_jet (s:ℝ) (a p N:V3→ℝ) (Z:Tensor) (x:V3) (hz:0<a x):
    HasDerivAt (fun t:ℝ=>N x*Hs s (spatial a) (fun y=>momentum p y+t •Z y) x)
      (innerTensor (s •iso (-N x*(a x)^2*p x)) (Z x)) 0:=by
  have d:=((full_pi_direction a p N Z x hz).const_mul s).add_const ((1-s)*N x*H (spatial a) 0 x)
  convert d using 1
  · funext t;unfold Hs;ring
  · simp [innerTensor,Finset.mul_sum,mul_assoc]
theorem path_jet (s:ℝ) (a p N:V3→ℝ) (x:V3) (hz:0<a x) (i j:Coord):
    HasDerivAt (fun t:ℝ=>qPath a p N (s*t) x i j)
      ((s •iso (-N x*(a x)^2*p x)) i j) 0:=by
  have u:=velocity_match a p N x hz i j
  have v:HasDerivAt (fun t:ℝ=>s*t) s 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul s
  have U:HasDerivAt (fun t=>qPath a p N t x i j) (iso (-N x*(a x)^2*p x) i j) (s*0):=by simpa only [qPath,mul_zero] using u
  have w:=U.comp 0 v
  rw [mul_comm (iso _ i j) s] at w;exact w
def J (μ:Measure V3) (a b p N:V3→ℝ):ℝ:=∫x,N x*jet a p b x ∂μ
theorem rate (s:ℝ) (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a b p N:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hb:ContDiff ℝ 3 b) (hp:ContDiff ℝ 1 p) (hn:ContDiff ℝ 1 N)
    (hz:∀x,0<a x) (cn:HasCompactSupport N):
    HasDerivAt (fun t=>S s μ N (spatial (path a b (s*t))) (momentum p))
      (s*(s*J μ a b p N+(1-s)*J μ a b (fun _=>0) N)) 0:=by
  have d:=action_jet μ ha hb hp hn hz cn
  have z:=action_jet μ (p:=fun _=>0) ha hb contDiff_const hn hz cn
  rw [zero_mom] at z
  have h:= (d.const_mul s).fun_add (z.const_mul (1-s))
  have v:HasDerivAt (fun t:ℝ=>s*t) s 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul s
  have k:= (show HasDerivAt _ _ (s*0) by simpa using h).comp 0 v
  simpa only [S,J,Function.comp_def,mul_comm s] using k
#print axioms momentum_jet
#print axioms path_jet
#print axioms rate
end
end LQG.Canonical.Signature
