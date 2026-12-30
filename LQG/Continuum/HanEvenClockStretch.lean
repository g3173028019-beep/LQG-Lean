import LQG.Continuum.HanSignedNuclearContinuum
import LQG.Continuum.HanPhysicalBoxDefectDensity
/-! Extending ONE actual, even clock never requires a sign estimate
at the enlarged volume. Its positive power trace dominates the peak
eigenvalue, and the absolute one-period nuclear bound costs a fixed
factor per transverse site, not a rank or area-dependent penalty. -/
noncomputable section
open Matrix MeasureTheory Finset
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def stretchCost:ℝ:=max 1 oneCap
theorem stretch_pos:0 < stretchCost:=(by norm_num:(0:ℝ)<1).trans_le (le_max_left ..)
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem even_stretch {t:ℝ}(ht:t∈band)(D:Fin 3→S)(g:ℝ){m:ℕ}(hm : 1  ≤  m){b:ℝ}(bp:0<b)
 (seed:b^(2*Fintype.card S) ≤ (partitionAt D (3*m+1) (t^3/4) g 2 (by decide)).re)
 (n:ℕ):
 (b^2/stretchCost)^(Fintype.card S*(2*(n+1))) ≤ 
 (partitionAt D (3*m+1) (t^3/4) g (2*(n+1)) (by omega)).re:=by
  classical
  let A:=3*m+1;let l:=t^3/4;let v:=Fintype.card S
  have ha:3 ≤ A:=by dsimp [A];omega
  have hl:0<l:=(band_switch ht).1
  obtain ⟨F⟩:=make_features (seam_PD D ha hl g false)
  let h:=transfer_hermitian D ha hl g F;let x:=h.eigenvalues
  have tr(N:ℕ)(hp:0<N):(partitionAt D A l g N hp).re=∑i,x i^N:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [thermal_trace D ha hl g F k,hermitian_power_trace h,Complex.ofReal_re]
  have raw:b^(2*v) ≤ ∑i,x i^2:=by rw [←tr 2 (by decide)];exact seed
  have nz:¬∀i,x i=0:=by
    intro z;simp only [z,zero_pow (by decide:2≠0),sum_const_zero] at raw
    exact (not_lt_of_ge raw) (pow_pos bp _)
  push Not at nz;obtain ⟨i,hi⟩:=nz
  obtain ⟨j,_,mx⟩:=exists_max_image (univ:Finset (Fin F.size)) (fun j=>|x j|) ⟨i,mem_univ _⟩
  let R:=|x j|;have bd(k:Fin F.size):|x k| ≤ R:=mx k (mem_univ _)
  have rp:0<R:=(abs_pos.mpr hi).trans_le (bd i)
  let δ:=base D
  have pM:=uniform_absolute_ceiling ht δ g hm
  have af:(∫X,‖fullModel δ A l g X‖ ∂siteMeasure S)=(absMass δ t g m).toReal:=
    integral_norm_eq_lintegral_eNorm (full_L1 δ ha hl g).aestronglyMeasurable
  have nB:(∑i,|x i|) ≤ stretchCost^v:=
    (nuclear_one_period D ha hl g F).trans (af.le.trans (pM.trans (by
      rw [cap_per_site];exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right ..) _)))
  have floor:=raw.trans (absolute_spectral_floor x rp.le bd nB)
  have low:(b^2/stretchCost)^v ≤ R:=by
    rw [div_pow,←pow_mul];exact (div_le_iff₀ (pow_pos stretch_pos _)).mpr floor
  have peak:R^(2*(n+1)) ≤ ∑k,x k^(2*(n+1)):=by
    have z(k:Fin F.size):x k^(2*(n+1))=|x k|^(2*(n+1)):=by rw [pow_mul,pow_mul,sq_abs]
    simp only [z];exact single_le_sum (f:=fun k=>|x k|^(2*(n+1))) (fun k _=>pow_nonneg (abs_nonneg _) _) (mem_univ j)
  rw [tr _ (by omega),pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (div_nonneg (sq_nonneg _) stretch_pos.le) _) low _).trans peak
#print axioms even_stretch
end LQG.Continuum.HanBulk

