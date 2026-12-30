import LQG.Continuum.HanTrueEvenVolumeFloor
import LQG.Continuum.HanPhysicalRawLeadingPressure
/-! Leading SIGNED bulk pressure, uniform on all four simultaneous even
periods, including exponential physical-size boxes. The actual subextensive
Eq.(29) remainder is not determined by the leading pressure. -/
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem four_card (a b c d:ℕ):Fintype.card (Four a b c d)=vbox a b c d:=by
  simp only [Four,Fintype.card_prod,Span,ZMod.card,vbox];ring
theorem rectangle_ceiling {t:ℝ}(ht:t∈band)(a b c d:ℕ)(g:ℝ){m:ℕ}(hm : 1 ≤ m):
 rectangle a b c d m t g ≤ stretchCost^(vbox a b c d):=by
  let δ:=generators a b c d;let f:=fullModel δ (3*m+1) (t^3/4) g
  have h:(∫X,‖f X‖ ∂siteMeasure (Four a b c d))=(absMass δ t g m).toReal:=
    integral_norm_eq_lintegral_eNorm (full_L1 δ (by omega) (band_switch ht).1 g).aestronglyMeasurable
  have U:=uniform_absolute_ceiling ht δ g hm;rw [cap_per_site,four_card] at U
  calc _ ≤ ‖∫X,f X ∂siteMeasure _‖:=Complex.re_le_norm _
       _ ≤ _:=norm_integral_le_integral_norm f
       _= _:=h
       _ ≤ _:=U.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right ..) _)
theorem uniform_even_signed_bulk {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,0<rectangle a b c d m t g ∧
 |log (rectangle a b c d m t g)| ≤ ε*(m:ℝ)*(vbox a b c d:ℝ):=by
  let s:=exp (-ε/32);have sp:0<s:=exp_pos _
  have s1:s<1:=Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨D,dp,F⟩:=global_even_floor ht nt g sp s1
  have lim(k:ℝ):Tendsto (fun m:ℕ=>k/(m:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have LD:∀ᶠm:ℕ in atTop,|log D|/(m:ℝ)<ε/2:=(lim _).eventually_lt_const (by linarith)
  have UK:∀ᶠm:ℕ in atTop,log stretchCost/(m:ℝ)<ε:=(lim _).eventually_lt_const ep
  filter_upwards [F,LD,UK,eventually_ge_atTop (1:ℕ)] with m H dn up hm;intro a b c d
  let V:=vbox a b c d;let W:=rectangle a b c d m t g;let u:=D*(s^16)^m
  have u0:0<u:=mul_pos dp (pow_pos (pow_pos sp _) _)
  have zz:u^V ≤ W:=H a b c d
  have zp:0<W:=(pow_pos u0 _).trans_le zz;refine ⟨zp,abs_le.mpr ⟨?_,?_⟩⟩
  · have mp:0<(m:ℝ):=by exact_mod_cast (by omega:0 < m)
    have L:-(ε*(m:ℝ)) ≤ log u:=by
      dsimp [u];rw [log_mul dp.ne' (pow_pos (pow_pos sp _) _).ne',log_pow,log_pow,show log s= -ε/32 by exact Real.log_exp _]
      nlinarith only [(abs_le.mp (((div_lt_iff₀ mp).mp dn).le)).1]
    have B:=mul_le_mul_of_nonneg_left L (Nat.cast_nonneg (α:=ℝ) V)
    have E:=Real.log_le_log (pow_pos u0 V) zz;rw [Real.log_pow] at E
    linarith only [B,E]
  · have E:=Real.log_le_log zp (rectangle_ceiling ht a b c d g hm)
    rw [Real.log_pow] at E
    have mp:0<(m:ℝ):=by exact_mod_cast (by omega:0 < m)
    have up' :=mul_le_mul_of_nonneg_left ((div_lt_iff₀ mp).mp up).le (Nat.cast_nonneg (α:=ℝ) V)
    linarith only [E,up']
#print axioms uniform_even_signed_bulk
end LQG.Continuum.HanBulk

