import LQG.Continuum.HanPhysicalBoxDefectDensity
import LQG.Continuum.HanTwoSliceSpectralFloor
/-! Leading absolute bulk free energy of the true finite Lorentzian
stack vanishes after the face normalization, uniformly in all four
periods. No claim about the subextensive pressure-subtracted box. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology ENNReal
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem uniform_absolute_bulk {t:ℝ}(ht:t∈band)(g:ℝ){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V),
 |log (absMass δ t g m).toReal|≤ε*(m:ℝ)*(Fintype.card V:ℝ):=by
  let s:=exp (-(ε/2))
  have sp:0<s:=exp_pos _
  have s1:s<1:=Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨D,dp,floor⟩:=uniform_vacuum.{u} ht g sp s1
  let U:=max 1 oneCap;have up:0<U:=(by norm_num:(0:ℝ)<1).trans_le (le_max_left ..)
  have lim(c:ℝ):Tendsto (fun m:ℕ=>c/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hD:∀ᶠm:ℕ in atTop,abs (log D)/(m:ℝ)<ε/2:=(lim _).eventually_lt_const (by linarith)
  have hU:∀ᶠm:ℕ in atTop,log U/(m:ℝ)<ε:=(lim _).eventually_lt_const ep
  filter_upwards [hD,hU,eventually_ge_atTop (1:ℕ)] with m a b hm;intro V _ _ δ
  let v:=Fintype.card V;have vp:0≤(v:ℝ):=by positivity
  have mp:0<(m:ℝ):=by exact_mod_cast (by omega : 0 < m)
  let Z:=(absMass δ t g m).toReal
  have zp:0<Z:=absMass_real_pos ht δ g hm
  have F:=ENNReal.toReal_mono (mass_finite ht δ g hm).ne (floor V δ m hm)
  have FP:=mul_pos dp (pow_pos sp m)
  rw [ENNReal.toReal_ofReal (pow_nonneg FP.le _)] at F
  have lower:(v:ℝ)*(log D+(m:ℝ)*(-(ε/2)))≤log Z:=by
    have a:=Real.log_le_log (pow_pos FP _) F
    simpa only [Real.log_pow,Real.log_mul dp.ne' (pow_pos sp _).ne',s,Real.log_exp] using a
  have H:=uniform_absolute_ceiling ht δ g hm
  rw [cap_per_site V] at H
  have cu:Z≤U^v:=H.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right ..) v)
  have upper:log Z≤(v:ℝ)*log U:=by simpa only [Real.log_pow] using Real.log_le_log zp cu
  have d:= (div_lt_iff₀ mp).mp a
  have d0:-ε*(m:ℝ)≤log D+(m:ℝ)*(-(ε/2)):=by linarith only [(abs_le.mp d.le).1]
  have u:= (div_lt_iff₀ mp).mp b
  apply abs_le.mpr;constructor
  · calc -(ε*(m:ℝ)*(v:ℝ))=(v:ℝ)*(-ε*(m:ℝ)):=by ring
         _≤_ := mul_le_mul_of_nonneg_left d0 vp
         _≤_ :=lower
  · calc log Z≤(v:ℝ)*log U:=upper
         _≤ (v:ℝ)*(ε*(m:ℝ)):=mul_le_mul_of_nonneg_left u.le vp
         _=_:=by ring
#print axioms uniform_absolute_bulk
end LQG.Continuum.HanBulk
