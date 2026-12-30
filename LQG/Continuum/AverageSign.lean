import LQG.Continuum.EvenSign
/-! Control of the signed zero-boost partition on even-sided periodic
four-tori, away from the balanced-fugacity zero. The average sign tends to
one at fixed volume, and in the coupled Casimir/volume limit
V_m log(m)=o(m). Evenness and off-balance matter. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph MatrixClass Angular CenterResidue

def signedMass (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=∫ U,signedWeight t m U ∂linkLaw l
def signAverage (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=signedMass l t m/totalMass l t m
theorem signed_cont (l:ℕ) (t:ℝ) (m:ℕ):Continuous (signedWeight (l:=l) t m):=by
  have hh:Continuous (height (t^3/4) m):=by unfold height;fun_prop
  have hweight:Continuous (physical t m):=hh.comp continuous_su2HalfTr
  have hev (p:FaceIdx l):Continuous (fun U:Config l=>faceAt U p):=by
    unfold faceAt evaluate asLinks LQG.Continuum.Cube.square;fun_prop
  exact continuous_finsetProd _ (fun p _=>hweight.comp (hev p))
theorem signed_integrable (l:ℕ) (t:ℝ) (m:ℕ):Integrable (signedWeight (l:=l) t m) (linkLaw l):=
  (signed_cont l t m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem variation_gap {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀l:ℕ,2∣l+1→
    0 ≤ totalMass l t m - signedMass l t m ∧
    totalMass l t m-signedMass l t m ≤ 2*restrictedMass l (signThreshold t) t m:=by
  filter_upwards [bulk_positive ht h0] with m hm
  intro l he
  let B:=defect l (signThreshold t)
  let v:=absoluteWeight (l:=l) t m
  let w:=signedWeight (l:=l) t m
  have hi:=total_integrable l t m
  have hj:=signed_integrable l t m
  have hb:=measurable_defect l (signThreshold t)
  have hdom (U:Config l):v U-w U ≤ 2*B.indicator v U:=by
    by_cases hx:U∈B
    · rw [indicator_of_mem hx]
      change |w U|-w U ≤ 2*|w U|
      linarith [neg_abs_le (w U)]
    · rw [indicator_of_notMem hx,show w U=v U from hm l he U hx];simp
  have hp:(∫ U,v U - w U ∂linkLaw l) ≤ ∫ U,2*B.indicator v U ∂linkLaw l:=
    integral_mono (hi.sub hj) ((hi.indicator hb).const_mul _) hdom
  rw [integral_sub hi hj,integral_const_mul] at hp
  refine ⟨sub_nonneg.mpr ?_,hp⟩
  exact integral_mono hj hi (fun U=>le_abs_self _)

theorem sign_error {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀ l:ℕ,2∣l+1→0 ≤ 1-signAverage l t m ∧
      1-signAverage l t m ≤ 2*defectFraction l (signThreshold t) t m:=by
  filter_upwards [variation_gap ht h0,eventually_ge_atTop (1:ℕ)] with m hh hm
  intro l he
  have hz:0 < totalMass l t m:=(floor_pos l m).trans_le (absolute_partition_lower hm ht)
  have hv:=hh l he
  have h1:1-signAverage l t m=(totalMass l t m-signedMass l t m)/totalMass l t m:=by
    unfold signAverage;field_simp
  rw [h1]
  refine ⟨div_nonneg hv.1 hz.le,?_⟩
  exact (div_le_div_of_nonneg_right hv.2 hz.le).trans_eq (by unfold defectFraction;ring)

theorem joint_average_sign {t:ℝ} (ht:t∈band) (h0:eta t≠0) (L:ℕ→ℕ)
    (he:∀ᶠ m:ℕ in atTop,2∣L m+1)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>signAverage (L m) t m) atTop (𝓝 1):=by
  have hu:=joint_concentration (threshold_lt_one h0) ht L hV
  have h1:∀ᶠ m:ℕ in atTop,0 ≤ 1-signAverage (L m) t m ∧
      1-signAverage (L m) t m ≤ 2*defectFraction (L m) (signThreshold t) t m:=by
    filter_upwards [sign_error ht h0,he] with m hm hn;exact hm (L m) hn
  have hz:Tendsto (fun m:ℕ=>1-signAverage (L m) t m) atTop (𝓝 0):=
    squeeze_zero' (h1.mono fun _ z=>z.1) (h1.mono fun _ z=>z.2) (by simpa using hu.const_mul 2)
  simpa using hz.const_sub (1:ℝ)

theorem fixed_average_sign {t:ℝ} (ht:t∈band) (h0:eta t≠0) {l:ℕ} (he:2∣l+1):
    Tendsto (signAverage l t) atTop (𝓝 1):=by
  have hu:=finite_lattice_concentration (threshold_lt_one h0) ht l
  have hh:= (sign_error ht h0).mono (fun _ hm=>hm l he)
  have hz:Tendsto (fun m:ℕ=>1-signAverage l t m) atTop (𝓝 0):=
    squeeze_zero' (hh.mono fun _ z=>z.1) (hh.mono fun _ z=>z.2) (by simpa using hu.const_mul 2)
  simpa using hz.const_sub (1:ℝ)
#print axioms variation_gap
#print axioms joint_average_sign
#print axioms fixed_average_sign
end LQG.Continuum.Sheet
