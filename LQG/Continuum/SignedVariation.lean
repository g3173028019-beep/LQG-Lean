import LQG.Continuum.AverageSign
/-! Transfer of the positive concentration to the original signed
microscopic measure. We estimate the L¹ distance of the two independently
normalized Haar densities, uniformly over bounded probes rather than just
comparing the partition sums. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace LQG.Continuum.Sheet
open MatrixClass CenterResidue

def densityDistance (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  ∫ U:Config l,|signedWeight t m U/signedMass l t m-absoluteWeight t m U/totalMass l t m| ∂linkLaw l

theorem distance_control {l m:ℕ} {t:ℝ} (hz:0 < signedMass l t m) :
    0 ≤ densityDistance l t m ∧ densityDistance l t m ≤ 2*(1-signAverage l t m)/signAverage l t m:=by
  let z:=signedMass l t m
  let a:=totalMass l t m
  let w:=signedWeight (l:=l) t m
  let v:=absoluteWeight (l:=l) t m
  have hi:=total_integrable l t m
  have hj:=signed_integrable l t m
  have hle:z ≤ a:=integral_mono hj hi fun U=>le_abs_self _
  have hp:0 < a:=hz.trans_le hle
  have hq:0 ≤ 1/z-1/a:=sub_nonneg.mpr (one_div_le_one_div_of_le hz hle)
  have hdom (U:Config l):|w U/z-v U/a| ≤ (v U-w U)/z+v U*(1/z-1/a):=by
    have hv:0 ≤ v U:=abs_nonneg _
    have hvw:w U ≤ v U:=le_abs_self _
    calc _ = |(w U-v U)/z+v U*(1/z-1/a)|:=by congr 1;ring
         _ ≤ |(w U-v U)/z|+|v U*(1/z-1/a)|:=abs_add_le _ _
         _ = _ :=by rw [abs_div,abs_of_nonpos (sub_nonpos.mpr hvw),abs_of_pos hz,abs_mul,abs_of_nonneg hv,abs_of_nonneg hq];ring
  have hineq:=integral_mono (((hj.div_const z).sub (hi.div_const a)).abs)
    (((hi.sub hj).div_const z).add (hi.mul_const (1/z-1/a))) hdom
  refine ⟨integral_nonneg fun _=>abs_nonneg _,?_⟩
  apply hineq.trans_eq
  change (∫ U:Config l,(v U-w U)/z+v U*(1/z-1/a) ∂linkLaw l) = _
  have hs:Integrable (fun U:Config l=>(v U-w U)/z) (linkLaw l):=(hi.sub hj).div_const z
  have ht':Integrable (fun U:Config l=>v U*(1/z-1/a)) (linkLaw l):=hi.mul_const _
  rw [integral_add hs ht',integral_div,integral_sub hi hj,integral_mul_const]
  change (a-z)/z+a*(1/z-1/a)=2*(1-z/a)/(z/a)
  have hzn:z≠0:=hz.ne'
  field_simp [hzn,hp.ne'];ring

/-- Any uniformly bounded observable now has vanishing discrepancy
between the two normalized ensembles, by the standard L¹/L∞ bound. -/
theorem signed_joint_variation {t:ℝ} (ht:t∈band) (h0:eta t≠0) (L:ℕ→ℕ)
    (he:∀ᶠ m:ℕ in atTop,2∣L m+1)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    (∀ᶠ m:ℕ in atTop,0 < signedMass (L m) t m) ∧
    Tendsto (fun m:ℕ=>densityDistance (L m) t m) atTop (𝓝 0):=by
  have hs:=joint_average_sign ht h0 L he hV
  have hpos:∀ᶠ m:ℕ in atTop,0 < signedMass (L m) t m:=by
    filter_upwards [hs.eventually_const_lt (by norm_num:(0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with m hp hm
    have ha:0 < totalMass (L m) t m:=(floor_pos _ _).trans_le (absolute_partition_lower hm ht)
    exact (div_pos_iff_of_pos_right ha).mp hp
  have hu:Tendsto (fun m:ℕ=>2*(1-signAverage (L m) t m)/signAverage (L m) t m) atTop (𝓝 0):=by
    simpa [Pi.div_def] using (((hs.const_sub 1).const_mul 2).div hs (by norm_num:(1:ℝ)≠0))
  exact ⟨hpos,squeeze_zero' (hpos.mono fun _ hm=>(distance_control hm).1) (hpos.mono fun _ hm=>(distance_control hm).2) hu⟩

def originalOpenFraction (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=
  (∫ U,(openSheet l).indicator (signedWeight t m) U ∂linkLaw l)/signedMass l t m
theorem open_discrepancy {l m:ℕ} {t:ℝ} :
    |originalOpenFraction l t m-openFraction l t m| ≤ densityDistance l t m:=by
  let B:=openSheet l;let w:=signedWeight (l:=l) t m;let v:=absoluteWeight (l:=l) t m
  let z:=signedMass l t m;let a:=totalMass l t m
  have hb:=open_measurable l
  have hi:Integrable w (linkLaw l):=signed_integrable _ _ _
  have hj:Integrable v (linkLaw l):=total_integrable _ _ _
  change |(∫ U,B.indicator w U ∂linkLaw l)/z-(∫ U,B.indicator v U ∂linkLaw l)/a| ≤ _
  rw [←integral_div,←integral_div,←integral_sub ((hi.indicator hb).div_const z) ((hj.indicator hb).div_const a)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((((hi.indicator hb).div_const z).sub ((hj.indicator hb).div_const a)).abs)
    (((hi.div_const z).sub (hj.div_const a)).abs)
  intro U
  change |B.indicator w U/z-B.indicator v U/a| ≤ |w U/z-v U/a|
  by_cases h:U∈B
  · simp only [indicator_of_mem h,le_refl]
  · simp only [indicator_of_notMem h,zero_div,sub_zero,abs_zero];exact abs_nonneg _

theorem original_signed_joint_closure {t:ℝ} (ht:t∈band) (h0:eta t≠0) (L:ℕ→ℕ)
    (he:∀ᶠ m:ℕ in atTop,2∣L m+1)
    (hV:Tendsto (fun m:ℕ=>(volumeSites (L m):ℝ)*log (m:ℝ)/(m:ℝ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>originalOpenFraction (L m) t m) atTop (𝓝 0):=by
  have hr:=(signed_joint_variation ht h0 L he hV).2
  have ha:=joint_vortex_closure ht L hV
  have hd:Tendsto (fun m:ℕ=>originalOpenFraction (L m) t m-openFraction (L m) t m) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs] using squeeze_zero
      (fun m:ℕ=>abs_nonneg (originalOpenFraction (L m) t m-openFraction (L m) t m))
      (fun m:ℕ=>open_discrepancy (l:=L m) (m:=m) (t:=t)) hr
  simpa using hd.add ha
#print axioms densityDistance
#print axioms signed_joint_variation
#print axioms original_signed_joint_closure
end LQG.Continuum.Sheet
