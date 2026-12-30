import LQG.Continuum.HanVolumeUniformVacuum
import LQG.Continuum.HanMeasuredDefectDensity
/-! A uniform large-deviation bound for the original noncompact finite
spin-foam *absolute* integral, valid even in Han's fixed physical
box regime. This constrains a positive density of bad faces, NOT the
probability that there is any bad face, nor the subextensive pressure
remainder. There is no independence assumption on link/boost fields. -/
noncomputable section
open Finset Set MeasureTheory Filter
open scoped ENNReal Topology
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket Angular CenterResidue BoostRadial
private theorem absorb {K r s:ℝ}(rp:0≤r)(sp:0<s)(rs:r<s):∀ᶠm:ℕ in atTop,K*r^m ≤ s^m:=by
  have A:Tendsto (fun m:ℕ=>K*(r/s)^m) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg rp sp.le) ((div_lt_one sp).mpr rs)).const_mul K
  filter_upwards [A.eventually_lt_const (by norm_num:(0:ℝ)<1)] with m a
  rw [div_pow,←mul_div_assoc] at a;simpa only [one_mul] using ((div_lt_iff₀ (pow_pos sp _)).mp a).le
def oneCap:ℝ:=(∫⁻X,star kernel X ∂starHaar).toReal
theorem cap_per_site (V:Type*)[Fintype V]:(capCost V).toReal=oneCap^Fintype.card V:=by
  unfold capCost majorant siteMeasure oneCap
  rw [repeated_sites starHaar (star kernel) star_meas,ENNReal.toReal_pow]
theorem uniform_extensive_defects {t:ℝ}(ht:t∈band)(g:ℝ){c:ℝ}(c1:c<1)(k:ℕ):
 ∃ρ:ℝ,0<ρ ∧ ρ<1 ∧ ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V),
 absProbability δ t g m (populated δ g c k) ≤ ρ^(m*Fintype.card V):=by
  let q:=max rate c
  have qp:0<q:=(by norm_num [rate,tilt]:0<rate).trans_le (le_max_left ..)
  have q1:q<1:=max_lt (by norm_num [rate,tilt]) c1
  obtain ⟨s,sp,s1,qs⟩:=near_unit_rate qp q1 k
  obtain ⟨x,sx,x1⟩:=exists_between s1;have xp:=sp.trans sx
  obtain ⟨D,dp,denom⟩:=uniform_vacuum.{u} ht g xp x1
  have sq:0<s/x:=div_pos sp xp;have sq1:s/x<1:=(div_lt_one xp).mpr sx
  obtain ⟨ρ,sρ,ρ1⟩:=exists_between sq1;have ρp:=sq.trans sρ
  have I:=absorb (K:=2*momentBound) qp.le (pow_pos sp k) qs
  have J:=absorb (K:=oneCap/D) sq.le ρp sρ
  refine ⟨ρ,ρp,ρ1,?_⟩
  filter_upwards [I,J,eventually_ge_atTop (1:ℕ)] with m fee eat hm;intro V _ _ δ
  let v:=Fintype.card V
  have cond:2*momentBound*q^m≤(s^m)^k:=by simpa only [←pow_mul,Nat.mul_comm k m] using fee
  have B:=populated_mass ht δ g (le_max_left rate c) hm (pow_nonneg sp.le m) (pow_le_one₀ sp.le s1.le) k cond
  have F:ENNReal.ofReal ((s^m)^v)*capCost V≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top capCost_lt.ne
  have U:=ENNReal.toReal_mono F B
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg sp.le _) _),cap_per_site V] at U
  have Z:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (denom V δ m hm)
  rw [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg dp.le (pow_nonneg xp.le _)) _)] at Z
  have sub:populated δ g c k⊆populated δ g q k:=by
    intro X X0;obtain ⟨M,all⟩:=Set.mem_iUnion.mp X0
    refine Set.mem_iUnion.mpr ⟨M,Set.mem_iInter.mpr (fun p=>?_)⟩
    exact (show |rows δ g p.val.1 p.val.2 X 0|≤c from Set.mem_iInter.mp all p).trans (le_max_right ..)
  apply (subset_probability ht δ g hm sub).trans;unfold absProbability
  have cost:0≤oneCap:=ENNReal.toReal_nonneg
  calc _≤ ((s^m)^v*oneCap^v)/(D*x^m)^v:=
        div_le_div₀ (mul_nonneg (pow_nonneg (pow_nonneg sp.le _) _) (pow_nonneg cost _)) U (pow_pos (mul_pos dp (pow_pos xp _)) _) Z
       _= (oneCap/D*(s/x)^m)^v:=by rw [div_pow,mul_pow];simp only [div_pow,mul_pow];ring
       _≤ (ρ^m)^v:=pow_le_pow_left₀ (mul_nonneg (div_nonneg cost dp.le) (pow_nonneg sq.le _)) eat v
       _= ρ^(m*v):=(pow_mul ..).symm
#print axioms uniform_extensive_defects
end LQG.Continuum.HanBulk
