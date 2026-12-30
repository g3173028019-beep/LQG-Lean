import LQG.Continuum.BoostStrictWord
import LQG.Continuum.BoostStackMean
import LQG.Continuum.GlobalAngle
/-! Global in rapidity: a distinguished physical corner with a nonzero
boost forces exponential suppression of the full normalized face as m
increases. High spins, fugacity and the rest of the noncommuting word
are not set to their saddle values. Constants in the exponent hold
uniformly when this corner's rapidity stays outside any fixed window. -/
noncomputable section
open Finset Real
open scoped BigOperators
namespace LQG.Continuum.BoostJet
open HanFace CenterResidue Transfer
def dampingWord (R:ℝ):ℝ:=max (capR R) rate
theorem damping_lt_one {R:ℝ}(h:R≠0):dampingWord R<1:=max_lt (cap_strict h) (by norm_num [rate,tilt])
theorem packet_half_bound {m:ℕ}(n:Occupation (3*m+1))(g r:ℝ)(xs:List Insertion):
    ‖packet n g xs r‖  ≤  ‖strandShape 0 g xs r‖^(n 0).val:=by
  unfold packet;rw [Fin.prod_univ_succ,norm_mul,norm_pow,norm_prod]
  simp only [Fin.val_zero]
  apply mul_le_of_le_one_right (by positivity)
  apply Finset.prod_le_one₀ (fun i _=>norm_nonneg _);intro i _
  rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (word_bound (by omega) r g xs)
theorem lorentzian_envelope {t:ℝ}(ht:t∈band){m:ℕ}(hm:1 ≤ m)(s:Insertion)(hb:s.boost=true)(g r:ℝ)(xs:List Insertion)(hs:s∈xs):
    ‖(normalized (3*m+1) (t^3/4) g xs).val r‖  ≤  Angular.momentBound*(dampingWord (s.x*r))^m:=by
  let c:=dampingWord (s.x*r)
  have hpos:0  ≤  c:=(cap_range _).1.le.trans (le_max_left ..)
  have h:‖strandShape 0 g xs r‖  ≤  c:=(strict_strand s hb r g xs hs).trans (le_max_left ..)
  have H:1  ≤  c*tilt:=by
    have e:=mul_le_mul_of_nonneg_right (le_max_right (capR (s.x*r)) rate) (show 0 ≤ tilt by norm_num [tilt])
    simpa [c,dampingWord,rate,tilt] using e
  have A:3 ≤ 3*m+1:=by omega
  have T:=normalized_mean_error A (band_switch ht).1 r g xs 0
  simp only [sub_zero] at T
  apply T.trans
  calc _  ≤  mean (t^3/4) (3*m+1) (fun n=>c^m*tilt^(Angular.loss n)):=by
           apply mean_mono_on A (band_switch ht).1;intro n hn
           apply (packet_half_bound n _ _ _).trans
           apply (pow_le_pow_left₀ (norm_nonneg _) h _).trans
           have e:(n 0).val+Angular.loss n=m:=Nat.add_sub_of_le (Angular.half_cap hn)
           calc _  ≤  c^(n 0).val*(c*tilt)^(Angular.loss n):=le_mul_of_one_le_right (pow_nonneg hpos _) (one_le_pow₀ H)
                _ = _:=by rw [mul_pow,←mul_assoc,←pow_add,e]
       _  ≤  _:=by rw [mean_scale,mul_comm Angular.momentBound];exact mul_le_mul_of_nonneg_left (Angular.loss_moment hm ht) (pow_nonneg hpos _)
#print axioms lorentzian_envelope
end LQG.Continuum.BoostJet
