import LQG.Phenomenology.QuantumDensityStieltjesWindows

/-! # Measured continuous spectral line shape on the open density band
The probability of every interior energy window is the integral of
the explicit boundary-series quotient, π-normalized. In particular
the density is nonnegative and continuous pointwise, not merely an
unspecified Radon–Nikodym equivalence class. -/
namespace LQG.Phenomenology.DensityInversion
open LQG.Phenomenology.DensityMeasure LQG.Phenomenology.DensityWeyl
open Complex Real Filter Set MeasureTheory Metric
open scoped Topology Interval
noncomputable section

def boundaryAbs (x:ℝ):ℝ:= -(limitingResponse (coordinate (x:ℂ))).im
def lineShape (x:ℝ):ℝ:=boundaryAbs x/π

theorem vertical {x:ℝ}(hx:0<x)(h1:x<1):Tendsto (fun n=>absorptive n x) atTop (𝓝 (boundaryAbs x)):=by
  have hh:Tendsto height atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hg:Tendsto (fun n:ℕ=>(x:ℂ)+(height n:ℂ)*I) atTop (𝓝[{v:ℂ|0<v.im}] (x:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc:=(Complex.continuous_ofReal.tendsto _).comp hh;simpa using ((hc.mul_const I).const_add (x:ℂ))
    · apply Eventually.of_forall;intro n;change 0<((x:ℂ)+↑(height n)*I).im;simpa using height_pos n
  exact ((Complex.continuous_im.tendsto _).comp ((upper_boundary_value hx h1).comp hg)).neg

theorem line_nonneg {x:ℝ}(hx:0<x)(h1:x<1):0≤lineShape x:=by
  apply div_nonneg _ pi_pos.le
  apply ge_of_tendsto (vertical hx h1);apply Eventually.of_forall;intro n
  rw [absorptive,poisson_law _ _ (height_pos n)];apply integral_nonneg;intro s;exact div_nonneg (height_pos n).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem line_continuous {x:ℝ}(hx:0<x)(h1:x<1):ContinuousAt lineShape x:=by
  have hi:=Ioo_mem_nhds hx h1
  have hc:Tendsto (fun t:ℝ=>coordinate (t:ℂ)) (𝓝 x) (𝓝 (coordinate x)):=(coordinate_continuous hx h1).tendsto.comp (Complex.continuous_ofReal.tendsto _)
  have hc':Tendsto (fun t:ℝ=>coordinate (t:ℂ)^2) (𝓝 x) (𝓝[{w:ℂ|‖w‖≤1}] (coordinate (x:ℂ)^2)):=by
    apply tendsto_nhdsWithin_iff.mpr;refine ⟨hc.pow 2,?_⟩
    filter_upwards [hi] with t ht
    change ‖coordinate (t:ℂ)^2‖≤1;rw [norm_pow,(coordinate_at_band ht.1 ht.2).2.1,one_pow]
  have hw:‖coordinate (x:ℂ)^2‖≤1:=by rw [norm_pow,(coordinate_at_band hx h1).2.1,one_pow]
  have hB (n:ℕ):Tendsto (fun t:ℝ=>boundaryNumerator n (coordinate (t:ℂ)^2)) (𝓝 x) (𝓝 (boundaryNumerator n (coordinate (x:ℂ)^2))):=
    (boundary_continuous n _ hw).tendsto.comp hc'
  have hn:boundaryNumerator 0 (coordinate (x:ℂ)^2)≠0:=fun h=>(lt_irrefl (0:ℝ)) (by simpa [h] using boundary_positive 0 hw (coordinate_at_band hx h1).2.2)
  have hh:=((hc.const_mul (-8)).mul (hB 1)).div (hB 0) hn
  exact (((Complex.continuous_im.tendsto _).comp hh).neg).div_const π

theorem local_bound {x:ℝ}(hx:0<x)(h1:x<1):
    ∃r:ℝ,0<r ∧ ∃C:ℝ,0≤C ∧ ∀y∈ball x r,∀n:ℕ,height n<r→‖absorptive n y‖≤C:=by
  let m:=limitingResponse (coordinate (x:ℂ))
  obtain ⟨d,hd,hbound⟩:=Metric.tendsto_nhdsWithin_nhds.mp (upper_boundary_value hx h1) 1 (by norm_num)
  refine ⟨d/3,by positivity,‖m‖+1,by positivity,?_⟩
  intro y hy n hn
  let v:ℂ:=(y:ℂ)+height n*I
  have hv:0<v.im:=by simpa [v] using height_pos n
  have hdy:dist y x<d/3:=hy
  have hn':dist v (x:ℂ)<d:=by
    have ht:=dist_triangle v (y:ℂ) (x:ℂ)
    have he:dist v (y:ℂ)=height n:=by simp [v,dist_eq_norm,abs_of_pos (height_pos n)]
    have hr:dist (y:ℂ) (x:ℂ)=dist y x:=by simp [dist_eq_norm,←Complex.ofReal_sub]
    rw [he,hr] at ht;linarith
  have hr:dist (siteResponse v) m<1:=hbound hv hn'
  have hh:=dist_triangle (siteResponse v) m 0;rw [dist_zero_right,dist_zero_right] at hh
  change ‖-(siteResponse v).im‖≤_;rw [norm_neg,Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (by linarith)

theorem compact_bound {a b:ℝ}(ha:0<a)(hb:b<1):
    ∃C:ℝ,∀ᶠ n in atTop,∀x∈Icc a b,‖absorptive n x‖≤C:=by
  classical
  choose r hr c hc H using (fun x:Icc a b=>local_bound (ha.trans_le x.2.1) (x.2.2.trans_lt hb))
  let W:=fun x:Icc a b=>ball (x:ℝ) (r x)
  obtain ⟨T,cover⟩:=isCompact_Icc.elim_finite_subcover W (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  refine ⟨∑i∈T,c i,?_⟩
  have hh:Tendsto height atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(eventually_all_finset T).mpr (fun i _=>hh.eventually (gt_mem_nhds (hr i)))] with n hn
  intro x hx;obtain ⟨i,hi,hm⟩:=mem_iUnion₂.mp (cover hx)
  exact (H i x hm n (hn i hi)).trans (Finset.single_le_sum (fun i _=>hc i) hi)

theorem meas_absorptive (n:ℕ):StronglyMeasurable (absorptive n):=by
  let f:=fun x:ℝ=>fun s:SpectralPoints=>poisson (height n) x s
  have hC:Continuous (Function.uncurry f):=by
    apply continuous_const.div₀ (by fun_prop)
    intro p;exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (height_pos n))).ne'
  have he:absorptive n=fun x=>∫s,f x s ∂measure:=funext (fun x=>poisson_law x _ (height_pos n))
  rw [he];exact hC.stronglyMeasurable.integral_prod_right

theorem measured_line_shape {a b:ℝ}(ha:0<a)(hab:a<b)(hb:b<1):
    densityLaw.real (Ioo a b)=∫x in a..b,lineShape x:=by
  obtain ⟨C,hC⟩:=compact_bound ha hb
  have hlim:Tendsto (fun n=>∫x in a..b,absorptive n x) atTop (𝓝 (∫x in a..b,boundaryAbs x)):=by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>C)
    · exact Eventually.of_forall (fun n=>(meas_absorptive n).aestronglyMeasurable)
    · filter_upwards [hC] with n hn
      apply Eventually.of_forall;intro x hx;rw [uIoc_of_le hab.le] at hx;exact hn x ⟨hx.1.le,hx.2⟩
    · exact intervalIntegrable_const
    · apply Eventually.of_forall;intro x hx;rw [uIoc_of_le hab.le] at hx;exact vertical (ha.trans hx.1) (hx.2.trans_lt hb)
  have h:=tendsto_nhds_unique (mass_from_resolvent a b hab) hlim
  unfold lineShape;simp_rw [div_eq_mul_inv];rw [intervalIntegral.integral_mul_const,←h];field_simp [pi_pos.ne']

end
end LQG.Phenomenology.DensityInversion
#print axioms LQG.Phenomenology.DensityInversion.measured_line_shape
