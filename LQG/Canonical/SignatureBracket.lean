import LQG.Canonical.SignatureFunctional
import LQG.Canonical.ADMNonzeroBracket
/-! For arbitrary compact smooth lapses on curved conformal canonical
data, the Euclidean and Lorentzian density-one Poisson brackets differ
by −γ², including their sign. The off-shell nonzero witness below
compares the signs on the very same unreduced tangent directions and
curved metric; not a statement about density 4/3 quantum regulators. -/
namespace LQG.Canonical.Signature
noncomputable section
open Matrix MeasureTheory ADMVariation ADMVariation.Conformal
def PB (s:ℝ) (μ:Measure V3) (a p N M:V3→ℝ):ℝ:=
  deriv (fun t=>S s μ N (qPath a p M (s*t)) (momentum p)) 0-
  deriv (fun t=>S s μ M (qPath a p N (s*t)) (momentum p)) 0
theorem signature_factor (s:ℝ) (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a p N M:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hp:ContDiff ℝ 3 p) (hn:ContDiff ℝ 3 N) (hm:ContDiff ℝ 3 M)
    (hz:∀x,0<a x) (cn:HasCompactSupport N) (cm:HasCompactSupport M):
    PB s μ a p N M=s*physicalBracket μ a p N M:=by
  let V:=fun y=>N y*c a p y;let U:=fun y=>M y*c a p y
  have hk:=c_reg hp ha hz
  have hV:ContDiff ℝ 3 V:=hn.mul hk
  have hU:ContDiff ℝ 3 U:=hm.mul hk
  have ap:ContDiff ℝ 1 p:=hp.of_le (by norm_num)
  have n1:ContDiff ℝ 1 N:=hn.of_le (by norm_num)
  have m1:ContDiff ℝ 1 M:=hm.of_le (by norm_num)
  have inte {b r L:V3→ℝ} (hb:ContDiff ℝ 3 b) (hr:Continuous r) (hL:Continuous L) (cs:HasCompactSupport L):
      Integrable (fun y=>L y*jet a r b y) μ:=
    test_integ μ hL (jreg (ha.of_le (by norm_num)) (hb.of_le (by norm_num)) hr) cs
  have van:J μ a U p N-J μ a V p M=J μ a U (fun _=>0) N-J μ a V (fun _=>0) M:=by
    unfold J
    rw [←integral_sub (inte hU hp.continuous hn.continuous cn) (inte hV hp.continuous hm.continuous cm),
      ←integral_sub (inte hU continuous_const hn.continuous cn) (inte hV continuous_const hm.continuous cm)]
    apply integral_congr_ae;filter_upwards with x;dsimp [jet,U,V];ring
  have n:= (action_jet μ ha hU ap n1 hz cn).deriv
  have m:= (action_jet μ ha hV ap m1 hz cm).deriv
  change deriv (fun t=>S s μ N (spatial (path a U (s*t))) (momentum p)) 0-
    deriv (fun t=>S s μ M (spatial (path a V (s*t))) (momentum p)) 0=
    s*(deriv (fun t=>action μ N (spatial (path a U t)) (momentum p)) 0-
       deriv (fun t=>action μ M (spatial (path a V t)) (momentum p)) 0)
  rw [(rate s μ ha hU ap n1 hz cn).deriv,(rate s μ ha hV ap m1 hz cm).deriv,n,m]
  change s*(s*J μ a U p N+_)-s*(s*J μ a V p M+_)=s*(J μ a U p N-J μ a V p M)
  linear_combination (norm:=ring) (-s*(1-s))*van
theorem euclidean_shift (γ:ℝ) (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {a p N M:V3→ℝ}
    (ha:ContDiff ℝ 3 a) (hp:ContDiff ℝ 3 p) (hn:ContDiff ℝ 3 N) (hm:ContDiff ℝ 3 M)
    (hz:∀x,0<a x) (cn:HasCompactSupport N) (cm:HasCompactSupport M):
    PB (-γ^2) μ a p N M= -γ^2*(∫x,shiftConstraint (spatial a) (momentum p) (upperShift (spatial a) N M) x ∂μ):=by
  rw [signature_factor _ μ ha hp hn hm hz cn cm,normal_normal_curved μ ha hp hn hm hz cn cm]
theorem opposite_off_shell (γ:ℝ) (hg:γ≠0) (μ:Measure V3) [Measure.IsAddHaarMeasure μ] {N:V3→ℝ}
    (hn:ContDiff ℝ 3 N) (cn:HasCompactSupport N) (x:V3) (hx:N x≠0):
    let M:=fun y=>first y*N y
    0<PB 1 μ warp (fun _=>1) N M ∧
    PB (-γ^2) μ warp (fun _=>1) N M= -4*γ^2*(∫y,N y^2 ∂μ) ∧
    PB (-γ^2) μ warp (fun _=>1) N M<0:=by
  dsimp only
  have h1:ContDiff ℝ 3 first:=by unfold first;fun_prop
  have hm:=h1.mul hn
  have cm:HasCompactSupport (fun y=>first y*N y):=cn.mul_left
  have ha:ContDiff ℝ 3 warp:=by unfold warp;fun_prop
  have hz:∀y,0<warp y:=fun y=>Real.exp_pos _
  simp only [signature_factor _ μ ha contDiff_const hn hm hz cn cm,one_mul]
  have z:=nonzero_curved_bracket μ hn cn x hx
  rw [positive_bracket_formula μ hn cn] at z ⊢
  exact ⟨z,by ring,mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hg)) z⟩
#print axioms signature_factor
#print axioms opposite_off_shell
end
end LQG.Canonical.Signature
