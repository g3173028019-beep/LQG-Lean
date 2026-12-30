import LQG.Continuum.HanUniformPocket
import LQG.Continuum.PhysicalCenterBalance
/-! Finite-row stability near **both** SU(2) centers on the true
noncompact spin rows. The excited-sector ratio differs little from its
signed central value uniformly in m. Only a finite number of low-spin
rows is constrained; the rest is controlled by the actual tilted
occupation law, not assumed positive. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue
theorem ratio_deviation {m L:ℕ}{N:Occupation (3*m+1)}(hn:N∈states (3*m+1)){z:ℕ→ℝ}
 (hz:∀i,|z i|≤1)(hx:100/101≤ z 0){b ε:ℝ}(hb:0<b)(b1:b≤1)(ep:0<ε)
 (rows:∀i:ℕ,i≤3*L+1→b≤ z i)(near:1≤(1+ε)*b^(3*L+1)):
 |ratio z N-1|≤ε+2*tiltRatio^L*tilt^(loss N):=by
  let q:=loss N
  have x0:0<z 0:=by linarith
  have x1:z 0≤1:=(le_abs_self _).trans (hz 0)
  have hpow:0<(z 0)^q:=pow_pos x0 _
  have dt:0≤2*tiltRatio^L*tilt^q:=by unfold tiltRatio tilt;positivity
  have prod:=product_bound N hz
  by_cases h:q≤ L
  · have good:=good_product hn h hb.le b1 rows
    have qp:(b^(3*L+1))≤(z 0)^q:=by
      apply (pow_le_pow_of_le_one hb.le b1 (show q≤3*L+1 by omega)).trans;exact pow_le_pow_left₀ hb.le (rows 0 (by omega)) _
    have denom:(z 0)^q≤1:=pow_le_one₀ x0.le x1
    have a:1-ε≤ b^(3*L+1):=by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr (pow_le_one₀ hb.le b1 (n:=3*L+1)))]
    have low:b^(3*L+1)≤ ratio z N:=(le_div_iff₀ hpow).mpr ((mul_le_of_le_one_right (pow_nonneg hb.le _) denom).trans good)
    have high:ratio z N≤1+ε:=(div_le_iff₀ hpow).mpr ((le_abs_self _).trans (prod.trans (near.trans (mul_le_mul_of_nonneg_left qp (by linarith)))))
    apply (abs_le.mpr ⟨by linarith,by linarith⟩).trans (show ε≤ε+2*tiltRatio^L*tilt^q by linarith)
  · have fact:(101/100:ℝ)^q≤ tiltRatio^L*tilt^q:=by
      calc _=(tiltRatio:ℝ)^q*tilt^q:=by rw [←mul_pow];norm_num [tiltRatio,tilt]
           _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num [tiltRatio]) (by norm_num [tiltRatio]) (by omega)) (by unfold tilt;positivity)
    have zinv:1≤(101/100:ℝ)*(z 0):=by linarith
    have cap:=one_le_pow₀ zinv (n:=q);rw [mul_pow] at cap
    have M:|ratio z N|≤(101/100:ℝ)^q:=by
      unfold ratio;rw [abs_div,abs_of_pos hpow];exact (div_le_iff₀ hpow).mpr (prod.trans cap)
    have J:1≤(101/100:ℝ)^q:=one_le_pow₀ (by norm_num)
    have A:=abs_sub_le (ratio z N) 0 1;rw [sub_zero,zero_sub,abs_neg,abs_one] at A
    change _≤ε+2*tiltRatio^L*tilt^q;linarith
theorem signed_ratio_stable {t:ℝ}(ht:t∈band){m L:ℕ}(hm:1≤ m)(tag:Occupation (3*m+1)→ℝ)(unit:∀N,|tag N|=1)
 {z:ℕ→ℝ}(hz:∀i,|z i|≤1)(hx:100/101≤ z 0){b ε:ℝ}(hb:0<b)(b1:b≤1)(ep:0<ε)
 (rows:∀i:ℕ,i≤3*L+1→b≤ z i)(near:1≤(1+ε)*b^(3*L+1)):
 |mean (t^3/4) (3*m+1) (fun N=>tag N*ratio z N)-mean (t^3/4) (3*m+1) tag|≤ε+2*tiltRatio^L*momentBound:=by
  have ha:3≤ 3*m+1:=by omega
  have hl:0<t^3/4:=(band_switch ht).1
  rw [←mean_sub];apply (abs_mean ha hl _).trans
  have bound(N:Occupation (3*m+1))(h:N∈states (3*m+1)):|tag N*ratio z N-tag N|≤ε+(2*tiltRatio^L)*tilt^loss N:=by
    rw [show tag N*ratio z N-tag N=tag N*(ratio z N-1) by ring,abs_mul,unit,one_mul]
    exact ratio_deviation h hz hx hb b1 ep rows near
  have U:=mean_mono_on ha hl bound
  rw [mean_add,mean_const ha hl,mean_scale] at U
  exact U.trans (add_le_add_right (mul_le_mul_of_nonneg_left (loss_moment hm ht) (by unfold tiltRatio;positivity)) ε)
#print axioms signed_ratio_stable
end LQG.Continuum.Pocket
