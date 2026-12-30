import LQG.Continuum.HanTwoCenterStability
/-! At either exact central sign, uniform tilted-tail control gives a
fixed, open low-spin neighbourhood for every cap. The only large-m sign
input is the independently evaluated central residue η(t). -/
noncomputable section
open Finset Real Filter
open scoped Topology
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue
def stamp (b:Bool)(i:ℕ):ℝ:=(orient b 1)^(i+1)
def marked (b:Bool)(z:ℕ→ℝ)(i:ℕ):ℝ:=stamp b i*z i
theorem stamp_unit (b:Bool)(i:ℕ):|stamp b i|=1:=by cases b <;>simp [stamp,orient,abs_pow]
theorem stamp_sq (b:Bool)(i:ℕ):stamp b i*stamp b i=1:=by rw [←sq,←sq_abs,stamp_unit];norm_num
theorem marked_twice (b:Bool)(z:ℕ→ℝ):marked b (marked b z)=z:=by funext i;simp only [marked,←mul_assoc,stamp_sq,one_mul]
theorem packet_products {m:ℕ}(N:Occupation (3*m+1))(b:Bool)(z:ℕ→ℝ):
 realPacket (marked b z) N=realPacket (stamp b) N*realPacket z N:=by simp only [marked,realPacket,mul_pow,Finset.prod_mul_distrib]
theorem tag_abs {m:ℕ}(N:Occupation (3*m+1))(b:Bool):|realPacket (stamp b) N|=1:=by simp [realPacket,abs_prod,abs_pow,stamp_unit]
theorem marker_factor (b:Bool)(i:ℕ):Angular.factor (i+1) (orient b 1)=stamp b i:=by
  have h(n:ℕ):Angular.factor n 1=1:=by simp [Angular.factor,show (n:ℝ)+1≠0 by positivity]
  cases b <;>simp [orient,stamp,factor_center,center_cas_parity,h]
theorem center_mean (m:ℕ)(l:ℝ)(b:Bool):
 mean l (3*m+1) (realPacket (stamp b))=(face l (3*m+1)).eval (orient b 1)/(face l (3*m+1)).eval 1:=by
  rw [face_as_mean];apply congrArg (mean l (3*m+1));funext N;simp only [realPacket,Angular.packet,marker_factor]
theorem full_near_ratio {t:ℝ}(ht:t∈band){m L:ℕ}(hm:1 ≤ m)(sg:Bool)(z:ℕ→ℝ)(hz:∀i,|z i|≤1)
 {b ε:ℝ}(hb:0<b)(b1:b≤1)(ep:0<ε)(h0:100/101≤ marked sg z 0)
 (hrows:∀i:ℕ,i≤3*L+1→b≤ marked sg z i)(near:1≤(1+ε)*b^(3*L+1)):
 |mean (t^3/4) (3*m+1) (realPacket z)/(marked sg z 0)^m-
   mean (t^3/4) (3*m+1) (realPacket (stamp sg))|≤ ε+2*tiltRatio^L*momentBound:=by
  let x:=marked sg z
  have h0':0<x 0:=by dsimp [x];linarith
  have reg:∀i,|x i|≤1:=by intro i;simp only [x,marked,abs_mul,stamp_unit,one_mul];exact hz i
  let l:=t^3/4;let A:=3*m+1
  have E:mean l A (realPacket z)=mean l A (fun N=>(x 0)^m*(realPacket (stamp sg) N*ratio x N)):=by
    unfold mean moment;congr 1;apply sum_congr rfl;intro N hn
    have E:realPacket z N=realPacket (stamp sg) N*realPacket x N:=by
      rw [←packet_products];change realPacket z N=realPacket (marked sg (marked sg z)) N;rw [marked_twice]
    rw [E,real_factor hn x h0'];ring
  rw [show mean (t^3/4) (3*m+1) (realPacket z)=_ from E,mean_scale]
  change |(x 0)^m*_/((x 0)^m)-_|≤_
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ h0'.ne')]
  exact signed_ratio_stable ht hm _ (fun N=>tag_abs N sg) reg h0 hb b1 ep hrows near
theorem near_parameters {ε:ℝ}(ep:0<ε):∃L:ℕ,∃b:ℝ,100/101<b ∧ b<1 ∧ 1≤(1+ε)*b^(3*L+1) ∧ 2*tiltRatio^L*momentBound≤ ε:=by
  have h:Tendsto (fun k:ℕ=>2*tiltRatio^k*momentBound) atTop (𝓝 0):=by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [tiltRatio]:0≤ tiltRatio) (by norm_num [tiltRatio]:tiltRatio<1)).const_mul (2:ℝ)).mul_const momentBound
  obtain ⟨L,H⟩:=(h.eventually_lt_const ep).exists
  have c:Continuous (fun x:ℝ=>(1+ε)*x^(3*L+1)) := (continuous_pow (3*L+1)).const_mul (1+ε)
  have J:=c.continuousAt.tendsto (x:=1)
  have V:∀ᶠ x:ℝ in 𝓝[<] 1,1<(1+ε)*x^(3*L+1):=(J.eventually_const_lt (by simpa using ep)).filter_mono nhdsWithin_le_nhds
  have U:∀ᶠ x:ℝ in 𝓝[<] 1,100/101<x:=(eventually_gt_nhds (by norm_num: (100:ℝ)/101<1)).filter_mono nhdsWithin_le_nhds
  have Jlt:∀ᶠ x:ℝ in 𝓝[<] 1,x<1:=self_mem_nhdsWithin
  obtain ⟨b,lo,hi,q⟩:=(U.and (Jlt.and V)).exists
  exact ⟨L,b,lo,hi,q.le,H.le⟩
#print axioms full_near_ratio
#print axioms near_parameters
end LQG.Continuum.Pocket
