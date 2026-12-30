import LQG.Continuum.HaarBoostGaussian
/-! The global bump has a Haar cost of at most O(m⁻³ᐟ²) per independent
boost, with explicit constants. The seventh power per four-dimensional site
is inherited from genuinely coupled edge-disjoint trees, not independent
plaquette integrals. No matching lower bound is assumed. -/
noncomputable section
open Real MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam LQG.SpinFoam.LightlikePort
theorem discount_split {u:ℝ}(hu:1 ≤ u):halfEnvelope u ≤ floorQ ∨
 (u ≤ 2 ∧ halfEnvelope u ≤ exp (-(2/9)*(u-1))):=by
  let b:=1-(2/3)*(u-1)/(u+1)
  by_cases h:b ≤ floorQ
  · exact Or.inl (max_le h le_rfl)
  · have lt:floorQ<b:=lt_of_not_ge h
    have shape:halfEnvelope u=b:=max_eq_left lt.le
    have den:0<u+1:=by linarith
    have mid:u ≤ 2:=by
      by_contra! hh
      have K:1/3 ≤ (u-1)/(u+1):=(le_div_iff₀ den).mpr (by linarith)
      have E:b ≤ 7/9:=by dsimp [b];rw [mul_div_assoc];linarith
      norm_num [floorQ] at lt;nlinarith
    have K:(u-1)/3 ≤ (u-1)/(u+1):=by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hu) den;linarith
    refine Or.inr ⟨mid,?_⟩;rw [shape]
    have E:b ≤ -(2/9)*(u-1)+1:=by dsimp [b];rw [mul_div_assoc];linarith
    exact E.trans (add_one_le_exp _)
def cubeBudget:ℝ≥0∞:=∫⁻G,(kernel G)^3 ∂haarC
theorem split_power (p:ℕ)(G:Frame):
 (kernel G)^3*(ENNReal.ofReal (halfEnvelope (coshDist G)))^p  ≤ 
 (kernel G)^3*(ENNReal.ofReal floorQ)^p + nearExp ((2/9)*(p:ℝ)) (coshDist G):=by
  obtain h|⟨hu,h⟩:=discount_split (coshDist_at_least_one G)
  · exact (mul_le_mul' le_rfl (pow_le_pow_left (ENNReal.ofReal_le_ofReal h) _)).trans le_self_add
  · have k:kernel G ≤ 1:=by
      change ENNReal.ofReal (min 1 _) ≤ 1;exact_mod_cast ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (32/(1+coshDist G)))
    apply le_add_self.trans' 
    rw [nearExp,if_pos hu]
    calc _ ≤ 1*(ENNReal.ofReal (exp (-(2/9)*(coshDist G-1))))^p:=mul_le_mul' (pow_le_one k 3) (pow_le_pow_left (ENNReal.ofReal_le_ofReal h) _)
         _=_:=by rw [one_mul,←ENNReal.ofReal_pow (exp_pos _).le,←exp_natCast_mul];congr 2;ring
def rateBudget (m:ℕ):ℝ≥0∞:=
 cubeBudget*(ENNReal.ofReal floorQ)^(3*m)+
 ENNReal.ofReal (4*π^3)*(2*ENNReal.ofReal (((3:ℝ)/(2*(m:ℝ)))^(3/2:ℝ)*Gamma (3/2)))
theorem one_radial_rate {m:ℕ}(hm:1  ≤  m):oneRadialCost m ≤ rateBudget m:=by
  let b:ℝ:=(2/9)*(3*m:ℕ)
  have bm:0<(m:ℝ):=by exact_mod_cast (by omega : 0 < m)
  have bp:0<b:=by dsimp [b];positivity
  have Q(G:Frame):(kth m G)^3=(kernel G)^3*(ENNReal.ofReal (halfEnvelope (coshDist G)))^(3*m):=by
    rw [kth,mul_pow,←pow_mul,mul_comm m 3]
  unfold oneRadialCost
  simp_rw [Q]
  apply (lintegral_mono (split_power (3*m))).trans
  have K:Measurable (fun G:Frame=>(kernel G)^3*(ENNReal.ofReal floorQ)^(3*m)):=(kernel_meas.pow_const 3).mul_const _
  rw [lintegral_add_left K,lintegral_mul_const _ (kernel_meas.pow_const 3)]
  unfold rateBudget cubeBudget
  apply add_le_add le_rfl
  have T:=compact_gaussian bp
  have E:1/b=(3:ℝ)/(2*m):=by dsimp [b];push_cast;field_simp;ring
  simpa only [E] using T
theorem absolute_rate {V:Type*}[AddCommGroup V][Fintype V]{t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1  ≤  m):
 (∫⁻x,‖amplitude δ (3*m+1) (t^3/4) g x‖ₑ ∂siteMeasure V) ≤ 
 (prefactor^6*(3*(rateBudget m)^7))^(Fintype.card V):=by
  apply (all_volume_radial ht δ g hm).trans
  gcongr;exact one_radial_rate hm
#print axioms one_radial_rate
#print axioms absolute_rate
end LQG.Continuum.CubeStar
