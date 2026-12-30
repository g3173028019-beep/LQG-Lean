import LQG.Continuum.HanRawPhysicalBox
import LQG.Continuum.HanPhysicalBoostLock
import LQG.Continuum.HanFullFacePrefactor
import LQG.Continuum.HanUniformAbsoluteBulk
/-! Leading ABSOLUTE bulk free energy for Han's *un-normalized*
occupations and arbitrary fixed positive H³ Haar normalization.
After the leading 6m log(4λ) per site the signed or pressure-subtracted
continuum partition is not determined by this estimate. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue
def rawAbs {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V)(A:ℕ)(l g:ℝ)(c:ℝ≥0):ℝ:=
 ∫Y,‖rawModel δ A l g Y‖ ∂changedPolar V c
theorem absolute_factors {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V){t:ℝ}(ht:t∈band)(g:ℝ)(c:ℝ≥0){m:ℕ}(hm:1 ≤ m):
 rawAbs δ (3*m+1) (t^3/4) g c=siteFactor c (t^3/4) (3*m+1)^Fintype.card V*(absMass δ t g m).toReal:=by
  have fp:0<faceUnit (t^3/4) (3*m+1):=HanFace.positive_partition (band_switch ht).1 (by omega)
  have a:(absMass δ t g m).toReal=∫Y,‖model δ (3*m+1) (t^3/4) g Y‖ ∂originalMeasure V:=by
    rw [polar_absolute];exact (integral_norm_eq_lintegral_eNorm (model_meas δ _ _ _).aestronglyMeasurable).symm
  unfold rawAbs
  simp_rw [raw_model δ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos fp]
  rw [changed_polar,integral_smul_nnreal_measure,integral_const_mul,a]
  simp only [NNReal.smul_def,smul_eq_mul,NNReal.coe_pow,siteFactor,mul_pow,mul_assoc]
theorem finite_site_offset {t:ℝ}(ht:t∈band){c:ℝ≥0}(cp:0<c):
 Tendsto (fun m:ℕ=>Real.log (siteFactor c (t^3/4) (3*m+1))-6*(m:ℝ)*Real.log (t^3)) atTop
 (𝓝 (7*Real.log (c:ℝ)+6*Real.log (facePrefactor t))):=by
  have z:0<t^3:=by have a:=ht.1;unfold lowerT at a;positivity
  have f:=actual_face_prefactor ht
  have l:=f.1.log f.2.ne'
  apply Tendsto.congr' _ ((tendsto_const_nhds (x:=7*Real.log (c:ℝ))).add (l.const_mul 6))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have fp:0<faceUnit (t^3/4) (3*m+1):=HanFace.positive_partition (band_switch ht).1 (by omega)
  change 7*Real.log (c:ℝ)+6*Real.log (faceUnit (t^3/4) (3*m+1)/(t^3)^m)=_
  rw [Real.log_div fp.ne' (pow_pos z _).ne',Real.log_pow,siteFactor,
   Real.log_mul (pow_pos (show 0<(c:ℝ) from cp) _).ne' (pow_pos fp _).ne',Real.log_pow,Real.log_pow];simp only [Real.log_pow];ring
theorem uniform_raw_leading {t:ℝ}(ht:t∈band)(g:ℝ){c:ℝ≥0}(cp:0<c){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀(V:Type u)[Fintype V][AddCommGroup V](δ:Axis→V),
 |Real.log (rawAbs δ (3*m+1) (t^3/4) g c)-(Fintype.card V:ℝ)*(6*(m:ℝ)*Real.log (t^3))|≤ε*(m:ℝ)*(Fintype.card V:ℝ):=by
  have half:0<ε/2:=by linarith
  have l:=((finite_site_offset ht cp).abs.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const half
  filter_upwards [uniform_absolute_bulk.{u} ht g half,l,eventually_ge_atTop (1:ℕ)] with m b o hm
  intro V _ _ δ
  let Vv:ℝ:=Fintype.card V;have vp:0 ≤ Vv:=by dsimp [Vv];positivity
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  let K:=siteFactor c (t^3/4) (3*m+1);let Z:=(absMass δ t g m).toReal
  have fp:0<faceUnit (t^3/4) (3*m+1):=HanFace.positive_partition (band_switch ht).1 (by omega)
  have kp:0<K:=mul_pos (pow_pos (show 0<(c:ℝ) from cp) _) (pow_pos fp _)
  have zp:0<Z:=absMass_real_pos ht δ g hm
  let B:=6*(m:ℝ)*Real.log (t^3)
  have off:|Real.log K-B|≤ε/2*(m:ℝ):=((div_lt_iff₀ mp).mp o).le
  rw [absolute_factors δ ht g c hm,Real.log_mul (pow_pos kp _).ne' zp.ne',Real.log_pow]
  change |Vv*Real.log K+Real.log Z-Vv*B|≤ε*(m:ℝ)*Vv
  rw [show Vv*Real.log K+Real.log Z-Vv*B=Vv*(Real.log K-B)+Real.log Z by ring]
  apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg vp]
  exact ((add_le_add (mul_le_mul_of_nonneg_left off vp) (b V δ)).trans_eq (by ring))
#print axioms absolute_factors
#print axioms finite_site_offset
#print axioms uniform_raw_leading
end LQG.Continuum.HanBulk
