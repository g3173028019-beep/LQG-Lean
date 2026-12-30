import LQG.Continuum.RelativeWindow
import LQG.Continuum.SimultaneousCorners
/-! Large-cap microscopic lower bound without assuming positive high-spin
coefficients. On the good occupations their entire support lies among a
fixed number of rows; only these rows need to stay near the unit weight.
All other occupations are treated as signed and absorbed in a uniform
exponential moment of the genuine finite-cap ensemble. -/
noncomputable section
open Finset Real Filter
namespace LQG.Continuum.Pocket
open Angular Transfer HanFace CenterResidue
def energyEx {m:ℕ}(N:Occupation (3*m+1)):=totalEnergy (grades (3*m)) (spec N)
def smallProduct {m:ℕ}(z:ℕ→ℝ)(N:Occupation (3*m+1)):=∏i:Fin (3*m),(z (i.val+1))^(spec N i)
def ratio {m:ℕ}(z:ℕ→ℝ)(N:Occupation (3*m+1)):=smallProduct z N/(z 0)^loss N
def tiltRatio:ℝ:=101/102
theorem capacity {m:ℕ}{N:Occupation (3*m+1)}(hn:N∈states (3*m+1)):energyEx N ≤ 3*loss N+1:=by
  have E:energy N ≤ 3*m+1:=(mem_filter.mp hn).2.2
  have k:=(Nat.add_sub_of_le (half_cap hn))
  rw [split_cost] at E;unfold energyEx loss;omega
theorem product_bound {m:ℕ}(N:Occupation (3*m+1)){z:ℕ→ℝ}(hz:∀k,|z k| ≤ 1):|smallProduct z N| ≤ 1:=by
  unfold smallProduct;rw [abs_prod];apply prod_le_one₀ (fun i _=>abs_nonneg _);intro i _
  rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (hz _)
theorem good_product {m L:ℕ}{N:Occupation (3*m+1)}(hn:N∈states (3*m+1))(q:loss N ≤ L)
 {z:ℕ→ℝ}{b:ℝ}(hb:0 ≤ b)(h1:b ≤ 1)(hrows:∀i:ℕ,i ≤ 3*L+1→b ≤ z i):
 b^(3*L+1) ≤ smallProduct z N:=by
  have E:energyEx N ≤ 3*L+1:=(capacity hn).trans (by omega)
  apply (pow_le_pow_of_le_one hb h1 E).trans
  unfold energyEx totalEnergy smallProduct
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro i _;exact pow_nonneg hb _
  · intro i _
    rw [pow_mul]
    by_cases h:spec N i=0
    · simp [h]
    have K:grades (3*m) i*spec N i ≤ energyEx N:=Finset.single_le_sum (f:=fun x:Fin (3*m)=>grades (3*m) x*spec N x) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have bound:grades (3*m) i ≤ 3*L+1:=(Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (K.trans E)
    have pos:1 ≤ grades (3*m) i:=by change 1 ≤ (i.val+2)*(i.val+4);nlinarith
    have ix:i.val+1 ≤ grades (3*m) i:=by change i.val+1 ≤ (i.val+2)*(i.val+4);nlinarith
    apply pow_le_pow_left₀ (pow_nonneg hb _)
    exact (pow_le_pow_of_le_one hb h1 pos).trans (by simpa using hrows (i.val+1) (ix.trans bound))
theorem loss_estimate {m L:ℕ}{N:Occupation (3*m+1)}(hn:N∈states (3*m+1))
 {z:ℕ→ℝ}(hz:∀k,|z k| ≤ 1)(hx:100/101 ≤ z 0){b:ℝ}(hb:0 ≤ b)(h1:b ≤ 1)
 (hrows:∀i:ℕ,i ≤ 3*L+1→b ≤ z i)(hpow:1/2 ≤ b^(3*L+1)):
 1/2-2*tiltRatio^L*tilt^(loss N) ≤ ratio z N:=by
  let q:=loss N
  have xpos:0<z 0:=by linarith
  have xone:z 0 ≤ 1:=(le_abs_self _).trans (hz _)
  have d:0<(z 0)^q:=pow_pos xpos _
  have positive:0 ≤ tiltRatio^L*tilt^q:=by unfold tiltRatio tilt;positivity
  by_cases h:q ≤ L
  · have S:1/2 ≤ smallProduct z N:=hpow.trans (good_product hn h hb h1 hrows)
    have e:1/2 ≤ ratio z N:=by
      apply (le_div_iff₀ d).mpr
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/2) (pow_le_one₀ xpos.le xone)).trans S
    dsimp only [q] at positive;linarith
  · have fact:(101/100:ℝ)^q ≤ tiltRatio^L*tilt^q:=by
      calc _=(tiltRatio:ℝ)^q*tilt^q:=by rw [←mul_pow];norm_num [tiltRatio,tilt]
           _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num [tiltRatio]) (by norm_num [tiltRatio]) (by omega)) (by unfold tilt;positivity)
    have xl:1 ≤ (101/100:ℝ)*(z 0):=by linarith
    have un:1 ≤ (101/100:ℝ)^q:=one_le_pow₀ (by norm_num)
    have lower: -(101/100:ℝ)^q ≤ ratio z N:=by
      apply (le_div_iff₀ d).mpr
      have l:=neg_abs_le (smallProduct z N)
      have t:=product_bound N hz
      have p:=one_le_pow₀ xl (n:=q)
      rw [mul_pow] at p
      nlinarith only [p,l,t]
    change 1/2-2*tiltRatio^L*tilt^q ≤ ratio z N;linarith
theorem pocket_cut:∃L:ℕ,2*tiltRatio^L*momentBound ≤ 1/4:=by
  have h:Tendsto (fun n:ℕ=>2*tiltRatio^n*momentBound) atTop (nhds 0):=by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [tiltRatio]:0 ≤ tiltRatio) (by norm_num [tiltRatio]:tiltRatio<1)).const_mul (2:ℝ)).mul_const momentBound
  exact ((h.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).mono (fun n p=>p.le)).exists
#print axioms good_product
#print axioms loss_estimate
#print axioms pocket_cut
end LQG.Continuum.Pocket

