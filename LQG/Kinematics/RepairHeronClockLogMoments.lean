import LQG.Kinematics.RepairHeronClockLogTail
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Logarithmic and subexponential logarithmic moments in the original
instantaneous-rate readout. Standard spectral-measure identity links
the actual sharp R bin to its Hilbert norm; no moment is assumed. -/
set_option maxHeartbeats 500000
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace LinearPMap

/-- The precise comparison used in the original note: a log-power
exponential is summable against the proved stretched logarithmic
tail after binning the log variable by integer intervals. -/
theorem rateMoment_series (a b c K α:ℝ) (ha:0≤a) (hb:0≤b) (hc:0<c)
    (hK:0≤K) (hα:0<α) (hα1:α<1) :
    Summable (fun n:ℕ=>K*Real.exp (a*((n:ℝ)+b)^α-c*(n:ℝ)/Real.log (n:ℝ))) := by
  let β := (1+α)/2
  have hβ : 0<β := by unfold β; linarith
  have hβ1 : β<1 := by unfold β; linarith
  have hβα : α<β := by unfold β; linarith
  have hlog := (isLittleO_log_rpow_atTop (show 0<1-β by linarith)).def (by norm_num : (0:ℝ)<1)
  have hlog2 := (isLittleO_log_rpow_atTop hβ).def (show 0<c/4 by positivity)
  have hR := (tendsto_rpow_atTop (show 0<β-α by linarith)).eventually_ge_atTop
    (2*a*(2:ℝ)^α/c)
  have hlarge : ∀ᶠ x:ℝ in atTop, K*Real.exp (a*(x+b)^α-c*x/Real.log x) ≤ K*x^(-2:ℝ) := by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop b,hlog,hlog2,hR] with x hx hxb hlog hlog2 hR
    have hx0 : 0<x := by linarith
    have hlogp : 0<Real.log x := Real.log_pos (by linarith)
    simp only [Real.norm_of_nonneg hlogp.le,Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),one_mul] at hlog hlog2
    have h1 : x^β≤x/Real.log x := by
      apply (le_div_iff₀ hlogp).mpr
      calc
        _≤x^β*x^(1-β) := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
        _=x := by rw [← Real.rpow_add hx0,show β+(1-β)=1 by ring,Real.rpow_one]
    have h2 : a*(x+b)^α≤(c/2)*x^β := by
      have hh : (x+b)^α≤(2*x)^α := Real.rpow_le_rpow (by positivity) (by linarith) hα.le
      rw [Real.mul_rpow (by norm_num) hx0.le] at hh
      have hxpow : x^(β-α)*x^α=x^β := by
        rw [← Real.rpow_add hx0,show β-α+α=β by ring]
      have hp := mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg hx0.le α)
      rw [hxpow] at hp
      have hp' := (div_le_iff₀ hc).mp
        (show 2*a*(2:ℝ)^α/c≤x^(β-α) from hR)
      have hp'' := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hx0.le α)
      rw [mul_comm (x^(β-α)) c,mul_assoc c,hxpow] at hp''
      have ha' := mul_le_mul_of_nonneg_left hh ha
      nlinarith
    have h3 : a*(x+b)^α-c*x/Real.log x≤-2*Real.log x := by
      have h1' := mul_le_mul_of_nonneg_left h1 hc.le
      rw [← mul_div_assoc] at h1'
      linarith
    apply mul_le_mul_of_nonneg_left _ hK
    rw [Real.rpow_def_of_pos hx0]
    exact Real.exp_le_exp.mpr (by linarith)
  have hnat := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlarge
  have hf : Summable (fun n:ℕ=>K*(n:ℝ)^(-2:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left K
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnat
  apply (summable_nat_add_iff N).mp
  exact ((summable_nat_add_iff N).mpr hf).of_nonneg_of_le (fun _=>by positivity)
    (fun n=>hN (n+N) (by omega))


/-- Layer-cake by a countable covering of exponential rate bins. The
actual spectral measure may have atoms, so no assumption of a
density is used. max(0,x) simply extends the moment off the positive
rate spectrum. -/
theorem spectral_log_moment_finite (μ:Measure ℝ) [IsFiniteMeasure μ]
    (a c K α r₀:ℝ) (ha:0≤a) (hc:0<c) (hK:0≤K) (hα:0<α) (hα1:α<1) (hr₀:0<r₀)
    (htail:∀ᶠ n:ℕ in atTop, μ (Ioi (Real.exp (n:ℝ)))≤
      ENNReal.ofReal (K*Real.exp (-c*(n:ℝ)/Real.log (n:ℝ)))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*(Real.log (2+max 0 x/r₀))^α)) ∂μ)<⊤ := by
  let g (x:ℝ) := ENNReal.ofReal (Real.exp (a*(Real.log (2+max 0 x/r₀))^α))
  let b := Real.log (2+r₀⁻¹)+2
  have hb : 0≤b := by
    have he : 0≤Real.log (2+r₀⁻¹) := Real.log_nonneg (by linarith [inv_nonneg.mpr hr₀.le])
    unfold b; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp htail
  let J (n:ℕ) := Ioc (Real.exp ((N+n:ℕ):ℝ)) (Real.exp (((N+n:ℕ):ℝ)+2))
  let L := Iic (Real.exp (N:ℝ))
  have hbound (k:ℝ) (hk:0≤k) (x:ℝ) (hx:x≤Real.exp k) :
      g x≤ENNReal.ofReal (Real.exp (a*(k+Real.log (2+r₀⁻¹))^α)) := by
    have h1 : max 0 x≤Real.exp k := max_le (Real.exp_nonneg _) hx
    have h2 : 2+max 0 x/r₀≤(2+r₀⁻¹)*Real.exp k := by
      have hh := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr₀.le)
      have he : 1≤Real.exp k := Real.one_le_exp hk
      rw [← div_eq_mul_inv] at hh
      nlinarith
    have hpos : 0<2+max 0 x/r₀ := by positivity
    have hlog : Real.log (2+max 0 x/r₀)≤
        k+Real.log (2+r₀⁻¹) := by
      have hh := Real.log_le_log hpos h2
      rw [Real.log_mul (by positivity : (2+r₀⁻¹:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hh
      linarith
    have hlog0 : 0≤Real.log (2+max 0 x/r₀) := Real.log_nonneg (by linarith [div_nonneg (le_max_left 0 x) hr₀.le])
    unfold g
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog0 hlog hα.le) ha))
  have hL : ∫⁻ x in L, g x ∂μ ≤
      ENNReal.ofReal (Real.exp (a*((N:ℝ)+Real.log (2+r₀⁻¹))^α))*μ L := by
    calc
      _≤∫⁻ _ in L, ENNReal.ofReal (Real.exp (a*((N:ℝ)+Real.log (2+r₀⁻¹))^α)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=μ) (s:=L) measurableSet_Iic] with x hx
        exact hbound _ (Nat.cast_nonneg _) x hx
      _=_ := setLIntegral_const _ _
  have hJ (n:ℕ) :
      ∫⁻ x in J n, g x ∂μ≤ ENNReal.ofReal
        (K*Real.exp (a*(((N+n:ℕ):ℝ)+b)^α-c*((N+n:ℕ):ℝ)/Real.log ((N+n:ℕ):ℝ))) := by
    let k:ℝ := (N+n:ℕ)
    have hk : 0≤k := by unfold k; positivity
    have ha' : Real.exp (a*(k+b)^α)≥0 := Real.exp_nonneg _
    calc
      _≤∫⁻ _ in J n, ENNReal.ofReal (Real.exp (a*(k+b)^α)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=μ) (s:=J n) measurableSet_Ioc] with x hx
        have hh := hbound (k+2) (by linarith) x hx.2
        simpa [b,add_assoc,add_comm,add_left_comm] using hh
      _=ENNReal.ofReal (Real.exp (a*(k+b)^α))*μ (J n) := setLIntegral_const _ _
      _≤ENNReal.ofReal (Real.exp (a*(k+b)^α))*μ (Ioi (Real.exp k)) :=
        by
        have hm : μ (J n)≤μ (Ioi (Real.exp k)) := measure_mono (show J n ⊆ Ioi (Real.exp k) from Ioc_subset_Ioi_self)
        gcongr
      _≤ENNReal.ofReal (Real.exp (a*(k+b)^α))*
          ENNReal.ofReal (K*Real.exp (-c*k/Real.log k)) := by gcongr; exact hN _ (by omega)
      _=_ := by
        rw [← ENNReal.ofReal_mul ha',mul_left_comm,← Real.exp_add]
        congr 1
        unfold k
        ring
  have hcover : (Set.univ:Set ℝ) ⊆ L∪⋃ n, J n := by
    intro x hx
    by_cases h : x≤Real.exp (N:ℝ)
    · exact Or.inl h
    · right
      rw [mem_iUnion]
      have hx0 : 0<x := (Real.exp_pos _).trans (lt_of_not_ge h)
      have hlog : (N:ℝ)<Real.log x := by
        have hh := Real.log_lt_log (Real.exp_pos _) (lt_of_not_ge h)
        simpa using hh
      let k := ⌊Real.log x⌋₊
      have hk0 : 0≤Real.log x := by linarith [Nat.cast_nonneg (α:=ℝ) N]
      have hk := Nat.floor_le hk0
      have hk' := Nat.lt_floor_add_one (Real.log x)
      have hNk : N≤k := by
        by_contra hn
        have hkk : (k:ℝ)+1≤(N:ℝ) := by exact_mod_cast (show k+1≤N by omega)
        linarith
      by_cases he:k=N
      · refine ⟨0,?_⟩
        constructor
        · simpa [J] using lt_of_not_ge h
        · change x≤Real.exp ((N:ℝ)+2)
          rw [← Real.exp_log hx0]
          apply Real.exp_le_exp.mpr
          change Real.log x<(k:ℝ)+1 at hk'
          rw [he] at hk'
          linarith
      · let n := k-N-1
        have he' : N+n+1=k := by unfold n; omega
        refine ⟨n,?_⟩
        constructor
        · change Real.exp ((N+n:ℕ):ℝ)<x
          rw [← Real.exp_log hx0]
          apply Real.exp_lt_exp.mpr
          change (k:ℝ)≤Real.log x at hk
          have hcast : ((N+n:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast he'
          linarith
        · change x≤Real.exp (((N+n:ℕ):ℝ)+2)
          rw [← Real.exp_log hx0]
          apply Real.exp_le_exp.mpr
          change Real.log x<(k:ℝ)+1 at hk'
          have hcast : ((N+n:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast he'
          linarith
  let v (n:ℕ) := K*Real.exp (a*(((N+n:ℕ):ℝ)+b)^α-c*((N+n:ℕ):ℝ)/Real.log ((N+n:ℕ):ℝ))
  have hsum : Summable v := by
    have hh := rateMoment_series a b c K α ha hb hc hK hα hα1
    have hh' := (summable_nat_add_iff N).mpr hh
    simpa [v,Nat.add_comm] using hh'
  have hfinite : (∑' n:ℕ, ENNReal.ofReal (v n))<⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>by unfold v; positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hsumJ : (∑' n:ℕ, ∫⁻ x in J n, g x ∂μ)<⊤ :=
    (ENNReal.tsum_le_tsum hJ).trans_lt hfinite
  have hLf : (∫⁻ x in L, g x ∂μ)<⊤ :=
    hL.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  change (∫⁻ x, g x ∂μ)<⊤
  have hle : (∫⁻ x, g x ∂μ)≤∫⁻ x in L∪⋃ n,J n, g x ∂μ := by
    calc
      _ = ∫⁻ x in (Set.univ:Set ℝ), g x ∂μ := by rw [Measure.restrict_univ]
      _ ≤ _ := lintegral_mono_set hcover
  apply hle.trans_lt
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hLf,(lintegral_iUnion_le J g).trans_lt hsumJ⟩)


variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]
/-- Standard Borel spectral theorem for the original positive
unbounded inverse rate. For the given state the mass of every
R>M bin equals the squared norm of its true spectral projection.
The same actual bounded inverse quarter-rate defines these bins. -/
structure RateSpectralMeasure (Q:S→L[ℂ]S) (ψ:S) where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  tail : ∀ M:ℝ, 0<M → SmallSpectralBand Q (Real.sqrt (Real.sqrt M))⁻¹
  tail_exact : ∀ M (hM:0<M), μ (Ioi M)=ENNReal.ofReal (‖(tail M hM).Z ψ‖^2)

/-- The actual QSD instantaneous detector therefore has every
subunit logarithmic exponential moment at every scalar time in the
chosen bounded interval. This is not an elapsed-time moment. -/
theorem actual_clock_log_moment (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (Θ : Space cut→ₗ.[ℂ]Space cut)
    (hΘ : IsSelfAdjoint Θ) (hx : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (grade:Hist→ℕ) (bounds:RawGradeBounds cut ν B grade) (N:ℕ)
    (χ:finiteCore cut) (hχ:gradeSupported cut grade N χ)
    (η t A c d r:ℝ) (ha:|t/η|≤A) (hd:0<d) (hdr:d<r) (hc:r<c)
    (hcollar:∀ z∈spectrum ℂ P.K, 0≤z.re ∧ ‖z^2-(c:ℂ)‖≤d)
    (μ:RateSpectralMeasure cut (quarterInverseRate cut ν hν P)
      (scalarFlow cut P η t (coreProject cut S χ)))
    (a α r₀:ℝ) (ha':0≤a) (hα:0<α) (hα1:α<1) (hr₀:0<r₀) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*(Real.log (2+max 0 x/r₀))^α)) ∂μ.μ)<⊤ := by
  letI := μ.finite
  let b := max 1 (max 1 r⁻¹*(bounds.C+|c|)*((N:ℝ)+3)^7)
  let L := 9+Real.log b/Real.log 2
  let q := d/r
  let κ := min (-Real.log q) 1
  let K₁ := clockMajorant A c r*(1-q)⁻¹*‖χ‖
  let K₂ := (Real.sqrt (Real.sqrt P.m))⁻¹*
    (clockMajorant A c r*bounds.C_V*((N:ℝ)+3)*‖χ‖)
  let C := 2*κ/(16*L)
  have hr := hd.trans hdr
  have hq : 0<q := div_pos hd hr
  have hq1 : q<1 := (div_lt_one₀ hr).mpr hdr
  have hκ : 0<κ := lt_min (neg_pos.mpr (Real.log_neg hq hq1)) one_pos
  have hb : 1≤b := le_max_left _ _
  have hL : 1≤L := by
    have hh := div_nonneg (Real.log_nonneg hb) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    unfold L
    linarith
  have hC : 0<C := by
    have hl : 0<L := by linarith
    unfold C
    positivity
  have hV : 0≤bounds.C_V := by linarith [bounds.hCV]
  have hK₁ : 0≤K₁ := by unfold K₁ clockMajorant; positivity
  have hK₂ : 0≤K₂ := by unfold K₂ clockMajorant; positivity
  apply spectral_log_moment_finite μ.μ a C ((K₁+K₂)^2) α r₀ ha' hC (sq_nonneg _) hα hα1 hr₀
  have hlarge := (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (large_clock_threshold L hL)
  filter_upwards [hlarge] with n hn
  change 0<Real.exp (n:ℝ) ∧ _ ∧ _ ∧ _ at hn
  obtain ⟨hM,hL1,hs,hcap⟩ := hn
  have hh := actual_clock_log_tail cut ν hν B Θ hΘ hx P grade bounds N χ hχ
    η t A c d r ha hd hdr hc hcollar (Real.exp (n:ℝ)) hM (μ.tail _ hM) hL1 hs hcap
  change ‖(μ.tail _ hM).Z _‖≤
    (K₁+K₂)*Real.exp (-κ*(Real.log (Real.exp (n:ℝ))/(16*L*Real.log (Real.log (Real.exp (n:ℝ)))))) at hh
  rw [Real.log_exp] at hh
  rw [μ.tail_exact _ hM]
  apply ENNReal.ofReal_le_ofReal
  have hh2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hK₁ hK₂) (Real.exp_nonneg _))).mpr hh
  rw [mul_pow,← Real.exp_natCast_mul] at hh2
  convert hh2 using 2
  congr 1
  unfold C
  ring

/-- Every ordinary positive logarithmic moment is a direct
consequence, with a finite explicit pointwise domination. -/
theorem ordinary_log_moment_finite (μ:Measure ℝ) [IsFiniteMeasure μ] (p r₀:ℝ)
    (hp:0<p) (hr₀:0<r₀)
    (h:(∫⁻ x, ENNReal.ofReal (Real.exp ((Real.log (2+max 0 x/r₀))^(1/2:ℝ))) ∂μ)<⊤) :
    (∫⁻ x, ENNReal.ofReal ((Real.log (2+max 0 x/r₀))^p) ∂μ)<⊤ := by
  let k := ⌈2*p⌉₊
  have hk : 2*p≤(k:ℝ) := Nat.le_ceil _
  have hdom (x:ℝ) : ENNReal.ofReal ((Real.log (2+max 0 x/r₀))^p)≤
      ENNReal.ofReal ((k.factorial:ℝ)+1)*
        ENNReal.ofReal (Real.exp ((Real.log (2+max 0 x/r₀))^(1/2:ℝ))) := by
    let y := Real.log (2+max 0 x/r₀)
    have hy : 0≤y := Real.log_nonneg (by linarith [div_nonneg (le_max_left 0 x) hr₀.le])
    have hy' : 0≤y^(1/2:ℝ) := Real.rpow_nonneg hy _
    have hfac : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp _ hy' k)
    rw [← Real.rpow_natCast,← Real.rpow_mul hy] at hpow
    rw [← ENNReal.ofReal_mul (by positivity : 0≤(k.factorial:ℝ)+1)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h1 : y≤1
    · have h2 := Real.rpow_le_rpow hy h1 hp.le
      rw [Real.one_rpow] at h2
      have h3 := Real.one_le_exp hy'
      nlinarith
    · have h2 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1)
        (show p≤(1/2:ℝ)*(k:ℝ) by linarith)
      have h3 := Real.exp_nonneg (y^(1/2:ℝ))
      nlinarith
  exact (lintegral_mono hdom).trans_lt (by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

#print axioms actual_clock_log_moment
#print axioms ordinary_log_moment_finite

#print axioms spectral_log_moment_finite

#print axioms rateMoment_series
end LQG.Kinematics.HeronPhysicalBand
