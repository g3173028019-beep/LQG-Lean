import LQG.Phenomenology.SolvableClockPropagationFront

/-! # Detector histogram in the log-volume front
For the normalized sine-filtered state, sum the exact probability over
all volumes strictly above the detector threshold M. At s=log(4M)+u
the tail tends to the Gamma(2) survival at 2 exp(−u). This *is* a
measurement on the stated preparation; the Gumbel law instead came
from integrating the positive impulse trace at a fixed volume in time. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site Real Filter Set
open scoped Topology
noncomputable section

def above (M:ℕ)(s:ℝ):ℝ:=∑'j:ℕ,detectorProb s (j+M)

theorem exact_survival {s:ℝ}(hs:s≠0)(M:ℕ):above M s=(rapid s^4)^M*(1+(M:ℝ)*(1-rapid s^4)):=by
  let r:=rapid s^4;have hr:=spiral_range s
  have hz:1-r≠0:=sub_ne_zero.mpr fun h=>by rw [show rapid s^4=1 from h.symm] at hr;norm_num at hr
  have H:=((geometric_packet hr).add ((hasSum_geometric_of_norm_lt_one hr).mul_left (M:ℝ))).mul_left ((1-r)^2*r^M)
  have hh:HasSum (fun j:ℕ=>detectorProb s (j+M)) (((1-r)^2*r^M)*(1/(1-r)^2+(M:ℝ)*(1-r)⁻¹)):=by
    apply H.congr_fun;intro j;rw [negative_binomial hs]
    change (((j+M:ℕ):ℝ)+1)*(1-r)^2*r^(j+M)=(1-r)^2*r^M*(((j:ℝ)+1)*r^j+(M:ℝ)*r^j)
    push_cast;rw [pow_add];ring
  rw [above,hh.tsum_eq];change _=r^M*(1+(M:ℝ)*(1-r));field_simp [hz]

theorem front_gap (u:ℝ):Tendsto (fun n:ℕ=>((n:ℝ)+1)*(1-(rapid (centerTime n+u))^4)) atTop (𝓝 (2*exp (-u))):=by
  let a:=exp (-u)/4
  let q:=fun n:ℕ=>a/((n:ℝ)+1)
  have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hq:Tendsto q atTop (𝓝 0):=tendsto_const_nhds.div_atTop ht
  have h:Tendsto (fun n=>8*a*(1+(q n)^2)/(1+q n)^4) atTop (𝓝 (2*exp (-u))):=by
    have hf:ContinuousAt (fun x:ℝ=>8*a*(1+x^2)/(1+x)^4) 0:=by fun_prop (disch:=norm_num)
    convert! hf.tendsto.comp hq using 2
    unfold a;ring
  apply h.congr;intro n
  have hN:0<(n:ℝ)+1:=by positivity
  have ha:0<a:=by dsimp [a];positivity
  have hq':0<q n:=div_pos ha hN
  have hqn:((n:ℝ)+1)*q n=a:=by dsimp [q];field_simp [hN.ne']
  have he:exp (-(centerTime n+u))=q n:=by
    rw [neg_add,exp_add,exp_neg,centerTime,exp_log (by positivity)];unfold q a;field_simp [hN.ne']
  rw [rapid,he,←hqn];field_simp [show 1+q n≠0 by positivity];ring

theorem volume_front (u:ℝ):Tendsto (fun n:ℕ=>above (n+1) (centerTime n+u)) atTop
    (𝓝 (exp (-(2*exp (-u)))*(1+2*exp (-u)))):=by
  have ht:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht':Tendsto (fun n:ℕ=>centerTime n+u) atTop atTop:=(tendsto_log_atTop.comp (ht.const_mul_atTop (by norm_num:0<(4:ℝ)))).atTop_add tendsto_const_nhds
  have H:=((gumbel_front u).pow 2).mul ((front_gap u).const_add 1)
  rw [show (exp (-exp (-u)))^2=exp (-(2*exp (-u))) by rw [sq,←exp_add];congr 1;ring] at H
  apply H.congr';filter_upwards [ht'.eventually_gt_atTop 0] with n hn
  rw [exact_survival hn.ne',collected_exact];push_cast;ring

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.volume_front
