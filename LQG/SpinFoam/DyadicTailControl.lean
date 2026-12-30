import LQG.SpinFoam.DyadicCore

/-! Finite exact dyadic telescoping up to the radius containing the whole
physical cutoff. O((m r²)^-1) per normalized shell implies O(R^-2)
outside R/sqrt(m), simultaneous in m. -/
namespace LQG.SpinFoam.KernelIBP.CoreCut
open GroupHessian MeasureTheory Set Filter Function Metric Finset
open scoped Topology ContDiff BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
variable (μ:Measure E)[μ.IsAddHaarMeasure] (B:CoreCut E)
theorem step{f A:E→ℂ}(fc:Continuous f)(a:Continuous A)(ac:HasCompactSupport A)(m:ℕ)(r:ℝ):
    B.core μ f A m (2*r)-B.core μ f A m r=B.outer μ f A m r:=by
  have ii(t:ℝ):Integrable (fun x=>f x^m*(B.cut (t⁻¹ • x)*A x)) μ:=
    ((fc.pow m).mul ((B.smooth.continuous.comp (continuous_const.smul continuous_id)).mul a)).integrable_of_hasCompactSupport ac.mul_left.mul_left
  rw [core,core,outer,moment,moment,moment,←integral_sub (ii _) (ii _)]
  apply integral_congr_ae;apply ae_of_all;intro x;dsimp only;rw [shell,smul_smul,mul_inv];ring
theorem full_core{f A:E→ℂ}{d r:ℝ}(rp:0<r)(rd:d≤r)(sub:tsupport A⊆closedBall 0 d)(m:ℕ):
    B.core μ f A m r=moment μ f A m:=by
  unfold core moment;apply integral_congr_ae;apply ae_of_all;intro x;dsimp only
  by_cases hx:x∈tsupport A
  · have n:‖x‖≤d:=by simpa [mem_closedBall,dist_zero_right] using sub hx
    have tiny:‖r⁻¹ • x‖≤1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),←div_eq_inv_mul,div_le_one rp];exact n.trans rd
    rw [B.one _ tiny,one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]
def radius(m:ℕ)(R:ℝ)(j:ℕ):ℝ:=(zoom m*R)*2^j
theorem radius_pos{m:ℕ}(hm:0 < m){R:ℝ}(rp:0<R)(j:ℕ):0<radius m R j:=by
  have M:0<(m:ℝ):=Nat.cast_pos.mpr hm;unfold radius zoom;positivity
theorem radius_key{m:ℕ}(hm:0 < m)(R:ℝ)(j:ℕ):(m:ℝ)*(radius m R j)^2=R^2*4^j:=by
  have M:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr hm.ne'
  unfold radius
  rw [mul_pow,mul_pow,zoom_square,←pow_mul,Nat.mul_comm j 2,pow_mul,show (2:ℝ)^2=4 by norm_num];field_simp
theorem radius_succ(m:ℕ)(R:ℝ)(j:ℕ):radius m R (j+1)=2*radius m R j:=by rw [radius,radius,pow_succ];ring
theorem outside_core{f A:E→ℂ}(fc:Continuous f)(a:Continuous A)(ac:HasCompactSupport A){d C:ℝ}
    (sub:tsupport A⊆closedBall 0 d)(c0:0≤C)(m:ℕ)(hm:0 < m)(R:ℝ)(rp:0<R)
    (est:∀r:ℝ,0<r→((m:ℝ)*r^2)*‖(m:ℂ)^22*B.outer μ f A m r‖≤C):
    ‖(m:ℂ)^22*(moment μ f A m-B.core μ f A m (zoom m*R))‖≤(2*C)/R^2:=by
  let t:=radius m R
  have tp(j:ℕ):0 < t j:=radius_pos hm rp j
  have init:t 0=zoom m*R:=by simp [t,radius]
  have rs:0<R^2:=sq_pos_of_pos rp
  have piece(j:ℕ):‖(m:ℂ)^22*B.outer μ f A m (t j)‖≤(C/R^2)*(1/4:ℝ)^j:=by
    have h:=est (t j) (tp j);rw [show (m:ℝ)*(t j)^2=R^2*4^j from radius_key hm R j] at h
    calc _≤C/(R^2*4^j):=(le_div_iff₀ (mul_pos rs (by positivity))).mpr (by linarith only [h])
         _=_:=by rw [div_pow,one_pow];field_simp
  have geo(k:ℕ):∑j∈range k,(1/4:ℝ)^j≤2:=by
    have e:=geom_sum_mul (1/4:ℝ) k
    have p:0≤(1/4:ℝ)^k:=by positivity
    linarith
  obtain ⟨J,jp⟩:=pow_unbounded_of_one_lt (d/(zoom m*R)) (by norm_num : (1:ℝ)<2)
  have s0:0<zoom m*R:=init ▸ tp 0
  have cap:d ≤ t J:=by dsimp [t,radius];linarith only [(div_lt_iff₀ s0).mp jp]
  let V(j:ℕ):ℂ:=(m:ℂ)^22*B.core μ f A m (t j)
  have diff(j:ℕ):V (j+1)-V j=(m:ℂ)^22*B.outer μ f A m (t j):=by
    unfold V;rw [←mul_sub,show t (j+1)=2*t j from radius_succ m R j,B.step μ fc a ac]
  have telescope(k:ℕ):V k-V 0=∑j∈range k,(m:ℂ)^22*B.outer μ f A m (t j):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [sum_range_succ,←ih,←diff];ring
  have vJ:V J=(m:ℂ)^22*moment μ f A m:=by change (m:ℂ)^22*B.core μ f A m (t J)=_;rw [B.full_core μ (tp J) cap sub]
  rw [←init,mul_sub,←vJ,show (m:ℂ)^22*B.core μ f A m (t 0)=V 0 from rfl,telescope]
  calc _≤∑j∈range J,‖(m:ℂ)^22*B.outer μ f A m (t j)‖:=norm_sum_le ..
       _≤∑j∈range J,(C/R^2)*(1/4:ℝ)^j:=sum_le_sum (fun j _=>piece j)
       _≤ _:=by rw [←mul_sum];convert mul_le_mul_of_nonneg_left (geo J) (div_nonneg c0 rs.le) using 1 <;>ring
#print axioms outside_core
end
end LQG.SpinFoam.KernelIBP.CoreCut
