import LQG.Continuum.HanSignedEvenBulkPressure
/-! Original, not absolute, finite-volume pressure to leading order
on every even four-torus. Positive normalization counterterms and the
intermediate complex integrals are not silently interchanged. -/
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem frame_box_polar {V:Type*}[Fintype V][AddCommGroup V](δ:Axis→V){m:ℕ}(hm : 1 ≤ m){l:ℝ}(lp:0<l)(g:ℝ):
 (frameBox δ m l g).re=signedBox δ (3*m+1) l g:=by
  let A:=3*m+1;have h:3 ≤ A:=by dsimp [A];omega
  unfold frameBox signedBox
  have fr:(∫X,(fullModel δ A l g X).re ∂siteMeasure V)=(∫X,fullModel δ A l g X ∂siteMeasure V).re:=integral_real_part (full_L1 δ h lp g)
  have pr:(∫p,(model δ A l g p).re ∂originalMeasure V)=(∫p,model δ A l g p ∂originalMeasure V).re:=integral_real_part (arbitrary_source_integrable δ h lp g)
  rw [←fr,←pr]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f:=fun X=>(fullModel δ A l g X).re) (full_L1 δ h lp g).re,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f:=fun p=>(model δ A l g p).re) (arbitrary_source_integrable δ h lp g).re]
  have p:=microscopic_polar δ A l g (f:=fun z:ℂ=>ENNReal.ofReal z.re) (Measurable.ennreal_ofReal Complex.measurable_re)
  have n:=microscopic_polar δ A l g (f:=fun z:ℂ=>ENNReal.ofReal (-z.re)) Complex.measurable_re.neg.ennreal_ofReal
  rw [p,n]
theorem uniform_even_raw_signed {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h){ε:ℝ}(ep:0<ε):
 ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,
 let Z:=rawBox (generators a b c d) (3*m+1) (t^3/4) g h
 0<Z ∧ |log Z-(vbox a b c d:ℝ)*(6*(m:ℝ)*log (t^3))| ≤ ε*(m:ℝ)*(vbox a b c d:ℝ):=by
  have half:0<ε/2:=by linarith
  have o:=((finite_site_offset ht hp).abs.div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const half
  filter_upwards [uniform_even_signed_bulk ht nt g half,o,eventually_ge_atTop (1:ℕ)] with m H O hm;intro a b c d Z
  let V:=vbox a b c d;let K:=siteFactor h (t^3/4) (3*m+1);let W:=rectangle a b c d m t g
  have w:=H a b c d
  have fp:=HanFace.positive_partition (band_switch ht).1 (by omega:3 ≤ 3*m+1)
  have kp:0<K:=mul_pos (pow_pos (show 0<(h:ℝ) from hp) _) (pow_pos fp _)
  have eq:Z=K^V*W:=by
    rw [show Z= _ from raw_box (generators a b c d) (by omega:3 ≤ 3*m+1) (band_switch ht).1 g h,four_card,←frame_box_polar _ hm (band_switch ht).1];rfl
  rw [eq];refine ⟨mul_pos (pow_pos kp _) w.1,?_⟩
  rw [log_mul (pow_pos kp _).ne' w.1.ne',log_pow]
  let B:=6*(m:ℝ)*log (t^3)
  change |(V:ℝ)*log K+log W-(V:ℝ)*B| ≤ ε*(m:ℝ)*(V:ℝ)
  rw [show (V:ℝ)*log K+log W-(V:ℝ)*B=(V:ℝ)*(log K-B)+log W by ring]
  apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg V)]
  have mp:0<(m:ℝ):=by exact_mod_cast (by omega : 0 < m)
  exact (add_le_add (mul_le_mul_of_nonneg_left ((div_lt_iff₀ mp).mp O).le (Nat.cast_nonneg (α:=ℝ) V)) w.2).trans_eq (by ring)
#print axioms frame_box_polar
#print axioms uniform_even_raw_signed
end LQG.Continuum.HanBulk

