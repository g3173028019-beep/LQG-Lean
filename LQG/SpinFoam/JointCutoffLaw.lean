import LQG.SpinFoam.JointHaarFlux
import LQG.SpinFoam.FixedRaysCutoff
import LQG.SpinFoam.MagneticSchatten

/-! Both the physical label and the geodesic cutoff may go to infinity
independently. The integration region includes its small-rapidity end;
pointwise large-boost limits alone would not justify radial integration. -/
namespace LQG.SpinFoam.Magnetic
open Finset Real MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

theorem compact_radius_spin_uniform (γ:ℝ){n:ℕ}(hn:2≤n){R:ℝ}(hr:0≤R):
    radialReturn γ n R ≤ 8*(cosh R+1):=by
  rcases eq_or_lt_of_le hr with z|p
  · rw [←z];simp [radialReturn]
  have sep:0<separation (R/2):=by rw [separation,show 2*(R/2)=R by ring];exact mul_pos (by norm_num) (sub_pos.mpr (one_lt_cosh.mpr p.ne'))
  have A:=nuclear_away_identity γ (R/2) hn sep
  have B:∑k∈range (n+1),‖magneticTransfer γ (R/2) n k‖^2 ≤ ∑k∈range (n+1),‖magneticTransfer γ (R/2) n k‖:=by
    apply sum_le_sum;intro k hk
    simpa using pow_le_pow_of_le_one (norm_nonneg _) (transfer_contracts γ _ (Nat.lt_succ_iff.mp (mem_range.mp hk))) (by decide : 1≤2)
  apply (mul_le_mul_of_nonneg_left (B.trans A) (sq_nonneg (sinh R))).trans_eq
  simp only [separation,show 2*(R/2)=R by ring] at sep ⊢
  have nz:cosh R-1≠0:=by linarith
  field_simp [nz];nlinarith [cosh_sq_sub_sinh_sq R]

theorem large_radius_rectangle(γ:ℝ):
  ∃ k:ℕ,∀n≥k,∀R:ℝ,(k:ℝ)≤R → radialReturn γ n R ≤ 2/(1+γ^2)+1:=by
  by_contra! h
  choose N hn R hr bad using h
  have nInf:Tendsto N atTop atTop:=tendsto_atTop_mono hn tendsto_id
  have rInf:Tendsto R atTop atTop:=tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩:=((joint_haar_flux γ N R nInf rInf).eventually_lt_const
    (by linarith : 2/(1+γ^2)<2/(1+γ^2)+1)).exists
  linarith [bad i]

theorem joint_cutoff_density (γ:ℝ)(N:ℕ→ℕ)(T:ℕ→ℝ)(hn:Tendsto N atTop atTop)(ht:Tendsto T atTop atTop):
  Tendsto (fun i:ℕ=>(∫R in (0:ℝ)..T i,radialReturn γ (N i) R)/T i) atTop (𝓝 (2/(1+γ^2))):=by
  let c:ℝ:=2/(1+γ^2)
  obtain ⟨k,far⟩:=large_radius_rectangle γ
  let A:=max (c+1) (8*(cosh k+1))
  have bound(n:ℕ)(h₁:k≤n)(h₂:2≤n)(r:ℝ)(h:0≤r):‖radialReturn γ n r‖≤A:=by
    rw [Real.norm_of_nonneg (by unfold radialReturn;positivity)]
    by_cases P:(k:ℝ)≤r
    · exact (far n h₁ r P).trans (le_max_left _ _)
    · apply (compact_radius_spin_uniform γ h₂ h).trans (le_trans _ (le_max_right _ _))
      gcongr;exact cosh_le_cosh.mpr (by rw [abs_of_nonneg h,abs_of_nonneg (Nat.cast_nonneg k)];exact le_of_not_ge P)
  let f(i:ℕ)(x:ℝ):=radialReturn γ (N i) (x*T i)
  let m:=volume.restrict (Ioc (0:ℝ) 1)
  have meas(i:ℕ):AEStronglyMeasurable (f i) m:=((return_meas γ (N i)).comp (measurable_id.mul_const (T i))).aestronglyMeasurable
  have B:∀ᶠ i:ℕ in atTop,∀ᵐ x ∂m,‖f i x‖≤A:=by
    filter_upwards [hn.eventually (eventually_ge_atTop k),hn.eventually (eventually_ge_atTop 2),ht.eventually (eventually_ge_atTop (0:ℝ))] with i h₁ h₂ h₃
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact bound _ h₁ h₂ _ (mul_nonneg (mem_Ioc.mp hx).1.le h₃)
  have point:∀ᵐ x ∂m,Tendsto (fun i=>f i x) atTop (𝓝 c):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact joint_haar_flux γ N (fun i=>x*T i) hn (ht.const_mul_atTop (mem_Ioc.mp hx).1)
  have L:=tendsto_integral_filter_of_dominated_convergence (μ:=m) (fun _=>A) (Eventually.of_forall meas) B
    (integrableOn_const (s:=Ioc (0:ℝ) 1) (C:=A)) point
  rw [show (∫_x,c ∂m)=c by simp [m,measureReal_def]] at L
  apply L.congr';filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with i hp
  change (∫x in Ioc (0:ℝ) 1,radialReturn γ (N i) (x*T i))=_
  rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_mul_right _ hp.ne',zero_mul,one_mul,smul_eq_mul];ring

theorem joint_group_cutoff (γ:ℝ)(N:ℕ→ℕ)(T:ℕ→ℝ)(hn:Tendsto N atTop atTop)(ht:Tendsto T atTop atTop):
    Tendsto (fun i:ℕ=>(windowedReturn γ (N i) (T i)).toReal/T i) atTop (𝓝 (8*π^3/(1+γ^2))):=by
  have L:=(joint_cutoff_density γ N T hn ht).const_mul (4*π^3)
  rw [show 4*π^3*(2/(1+γ^2))=8*π^3/(1+γ^2) by ring] at L
  apply L.congr';filter_upwards [ht.eventually (eventually_ge_atTop (0:ℝ))] with i hp
  have pos:0≤∫R in (0:ℝ)..T i,radialReturn γ (N i) R:=intervalIntegral.integral_nonneg hp (fun _ _=>by unfold radialReturn;positivity)
  rw [window_exact γ _ hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal pos];ring

#print axioms large_radius_rectangle
#print axioms joint_group_cutoff
end
end LQG.SpinFoam.Magnetic
