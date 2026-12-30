import LQG.Kinematics.RepairHeronClockTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact elementary optimization in the old unconfined
instantaneous-rate proof. This is applied to the actual polynomial
growth and Cauchy estimates, rather than an assumed final log tail. -/
set_option maxHeartbeats 500000
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open Filter

/-- The old polynomial quarter-volume envelope has n log n growth.
All constants are explicit and independent of the truncation degree. -/
theorem polyEnvelope_log (B:ℝ) (hB:1≤B) (n:ℕ) :
    B^n*((n:ℝ)+2)^(7*n+2)≤
      Real.exp ((9+Real.log B/Real.log 2)*((n:ℝ)+1)*Real.log ((n:ℝ)+2)) := by
  let x := (n:ℝ)+2
  have hx : 2≤x := by unfold x; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hxp : 0<x := by linarith
  have hBp : 0<B := by linarith
  have hlnB : 0≤Real.log B := Real.log_nonneg hB
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlx : Real.log 2≤Real.log x := Real.log_le_log (by norm_num) hx
  have hlnx : 0≤Real.log x := hl2.le.trans hlx
  have h1 : Real.log B * (n:ℝ) ≤ Real.log B/Real.log 2*((n:ℝ)+1)*Real.log x := by
    have h2 : (Real.log B/Real.log 2)*Real.log 2=Real.log B := div_mul_cancel₀ _ hl2.ne'
    have h3 := mul_le_mul_of_nonneg_left hlx (div_nonneg hlnB hl2.le)
    rw [h2] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0≤(n:ℝ)+1 by positivity)
    calc
      _≤Real.log B*((n:ℝ)+1) := by linarith
      _≤_ := by linarith
  have h2 : Real.log x*((7*n+2:ℕ):ℝ)≤9*((n:ℝ)+1)*Real.log x := by
    push_cast
    nlinarith [mul_nonneg hlnx (Nat.cast_nonneg (α:=ℝ) n)]
  change B^n*x^(7*n+2)≤_
  rw [← Real.exp_log hBp,← Real.exp_log hxp,← Real.exp_mul_natCast,← Real.exp_mul_natCast,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Real.log_exp]
  unfold x at *
  nlinarith

/-- Choose n=floor(log M/(16 C log log M)), exactly as in the original
analysis. Both contributions are bounded by one common stretched
logarithmic exponential, on the explicit large-M region. -/
theorem geometric_log_optimize (A B C q M:ℝ) (hA:0≤A) (hB:0≤B) (hC:1≤C)
    (hq:0<q) (hq1:q<1) (hM:0<M)
    (hL:1≤Real.log (Real.log M))
    (hs:1≤Real.log M/(16*C*Real.log (Real.log M)))
    (hcap:Real.log M/(16*C*Real.log (Real.log M))+2≤Real.log M) :
    let n:=⌊Real.log M/(16*C*Real.log (Real.log M))⌋₊
    A*q^(n+1)+B*(Real.sqrt (Real.sqrt M))⁻¹*
      Real.exp (C*((n:ℝ)+1)*Real.log ((n:ℝ)+2))≤
      (A+B)*Real.exp (-(min (-Real.log q) 1)*Real.log M/(16*C*Real.log (Real.log M))) := by
  let L := Real.log M
  let s := L/(16*C*Real.log L)
  let n := ⌊s⌋₊
  let κ := min (-Real.log q) 1
  have hs0 : 0≤s := by linarith
  have hs1 : 1≤s := hs
  have hn : (n:ℝ)≤s := Nat.floor_le hs0
  have hn' : s<(n:ℝ)+1 := Nat.lt_floor_add_one s
  have hC0 : 0<C := by linarith
  have hlogL : 0<Real.log L := by linarith
  have hden : 0<16*C*Real.log L := by positivity
  have hL0 : 0<L := hden.trans_le (by
    have hh := (le_div_iff₀ hden).mp hs1
    simpa [s,one_mul] using hh)
  have hden1 : 16≤16*C*Real.log L := by nlinarith
  have hsL : s≤L/16 := by
    unfold s
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) hden1
  have hk0 : 0≤κ := le_min (neg_nonneg.mpr (Real.log_nonpos hq.le hq1.le)) zero_le_one
  have hk1 : κ≤1 := min_le_right _ _
  have hkq : κ≤-Real.log q := min_le_left _ _
  have hqlog : Real.log q≤0 := Real.log_nonpos hq.le hq1.le
  have hqbound : q^(n+1)≤Real.exp (-κ*s) := by
    rw [← Real.exp_log hq,← Real.exp_mul_natCast]
    apply Real.exp_le_exp.mpr
    push_cast
    have h1 := mul_le_mul_of_nonpos_left hn'.le hqlog
    have h2 := mul_le_mul_of_nonneg_right hkq hs0
    linarith
  have hsize : (n:ℝ)+2≤L := by
    change s+2≤L at hcap
    linarith
  have hln : Real.log ((n:ℝ)+2)≤Real.log L :=
    Real.log_le_log (by positivity) hsize
  have hlogn : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hsize' : (n:ℝ)+1≤2*s := by linarith
  have hsmall : C*((n:ℝ)+1)*Real.log ((n:ℝ)+2)≤L/8 := by
    have hh : C*((n:ℝ)+1)*Real.log ((n:ℝ)+2)≤C*(2*s)*Real.log L := by gcongr
    have he : C*(2*s)*Real.log L=L/8 := by
      unfold s
      field_simp
      ring
    exact hh.trans_eq he
  have hsq : (Real.sqrt (Real.sqrt M))⁻¹=Real.exp (-L/4) := by
    have hss : 0<Real.sqrt (Real.sqrt M) := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hM)
    rw [← Real.exp_log hss,← Real.exp_neg,Real.log_sqrt (Real.sqrt_pos_of_pos hM).le,
      Real.log_sqrt hM.le]
    ring_nf
    rfl
  have hsecond : (Real.sqrt (Real.sqrt M))⁻¹*
      Real.exp (C*((n:ℝ)+1)*Real.log ((n:ℝ)+2))≤Real.exp (-κ*s) := by
    rw [hsq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right hk1 hs0
    linarith
  change A*q^(n+1)+B*(Real.sqrt (Real.sqrt M))⁻¹*
      Real.exp (C*((n:ℝ)+1)*Real.log ((n:ℝ)+2))≤_
  rw [mul_assoc]
  calc
    _≤A*Real.exp (-κ*s)+B*Real.exp (-κ*s) := add_le_add
      (mul_le_mul_of_nonneg_left hqbound hA) (mul_le_mul_of_nonneg_left hsecond hB)
    _=_ := by unfold s κ L; congr 1; ring_nf


/-- Original fixed-apparatus physical constants reduce the explicit
power envelope to the proved n log n form. -/
theorem actualEnvelope_log (C C_V K r c N u:ℝ)
    (hC:1≤C) (hV:0≤C_V) (hK:0≤K) (hr:0<r) (hN:0≤N) (hu:0≤u) (n:ℕ) :
    let b := max 1 (max 1 r⁻¹*(C+|c|)*(N+3)^7)
    let L := 9+Real.log b/Real.log 2
    ((n+1:ℕ)*K*C_V*(1+N+2*(n:ℝ))*
       (max 1 r⁻¹*((C+|c|)*(1+N+2*(n:ℝ))^7))^n*u)≤
      (K*C_V*(N+3)*u)*Real.exp (L*((n:ℝ)+1)*Real.log ((n:ℝ)+2)) := by
  let x := (n:ℝ)+2
  let G := 1+N+2*(n:ℝ)
  let b := max 1 (max 1 r⁻¹*(C+|c|)*(N+3)^7)
  have hx : 0≤x := by unfold x; positivity
  have hG : 0≤G := by unfold G; positivity
  have hC0 : 0≤C+|c| := by linarith [abs_nonneg c]
  have hGx : G≤(N+3)*x := by
    unfold G x
    nlinarith [mul_nonneg hN (Nat.cast_nonneg (α:=ℝ) n)]
  have hW : max 1 r⁻¹*((C+|c|)*G^7)≤b*x^7 := by
    calc
      _≤max 1 r⁻¹*((C+|c|)*((N+3)*x)^7) := by gcongr
      _=max 1 r⁻¹*(C+|c|)*(N+3)^7*x^7 := by rw [mul_pow]; ring
      _≤_ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hb : 1≤b := le_max_left _ _
  have hW0 : 0≤max 1 r⁻¹*((C+|c|)*G^7) := by positivity
  have hxp : (n:ℝ)+1≤x := by unfold x; linarith
  have hpow := pow_le_pow_left₀ hW0 hW n
  change ((n+1:ℕ)*K*C_V*G*(max 1 r⁻¹*((C+|c|)*G^7))^n*u)≤_
  push_cast
  calc
    _≤x*K*C_V*((N+3)*x)*(b*x^7)^n*u := by gcongr
    _=(K*C_V*(N+3)*u)*(b^n*x^(7*n+2)) := by rw [mul_pow (b) (x^7),← pow_mul,pow_add]; ring
    _≤_ := mul_le_mul_of_nonneg_left (polyEnvelope_log b hb n) (by positivity)

/-- All of the explicit large-M conditions in the old optimization hold
eventually. -/
theorem large_clock_threshold (C:ℝ) (hC:1≤C) :
    ∀ᶠ M:ℝ in atTop, 0<M ∧ 1≤Real.log (Real.log M) ∧
      1≤Real.log M/(16*C*Real.log (Real.log M)) ∧
      Real.log M/(16*C*Real.log (Real.log M))+2≤Real.log M := by
  have hc : 0<C := by linarith
  have hl := Real.tendsto_log_atTop
  have hll := hl.comp hl
  have hL := hl.eventually_ge_atTop (4:ℝ)
  have hlogL := hll.eventually_ge_atTop (1:ℝ)
  have hsmall := (Real.isLittleO_log_id_atTop.def (show 0<(16*C)⁻¹ by positivity))
  have hs := hl.eventually hsmall
  filter_upwards [eventually_gt_atTop (0:ℝ),hL,hlogL,hs] with M hM hL hlogL hs
  change 1≤Real.log (Real.log M) at hlogL
  have hL0 : 0<Real.log M := by linarith
  have hlogL0 : 0<Real.log (Real.log M) := by linarith
  have hden : 0<16*C*Real.log (Real.log M) := by positivity
  have hden1 : 16≤16*C*Real.log (Real.log M) := by nlinarith
  simp only [id_eq,Real.norm_of_nonneg hL0.le,Real.norm_of_nonneg hlogL0.le] at hs
  have hss : 1≤Real.log M/(16*C*Real.log (Real.log M)) := by
    apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    have hh := mul_le_mul_of_nonneg_left hs (show 0≤16*C by positivity)
    rw [← mul_assoc,mul_inv_cancel₀ (show 16*C≠0 by positivity),one_mul] at hh
    exact hh
  have hcap := div_le_div_of_nonneg_left hL0.le (by norm_num : (0:ℝ)<16) hden1
  exact ⟨hM,hlogL,hss,by linarith⟩


open LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

/-- Actual original unconfined clock rate tail from the previous
analytic argument, with fixed physical apparatus constants explicit.
The choice of polynomial degree is made inside the proof. -/
theorem actual_clock_log_tail (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (Θ : Space cut→ₗ.[ℂ]Space cut)
    (hΘ : IsSelfAdjoint Θ) (hx : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (grade:Hist→ℕ) (bounds:RawGradeBounds cut ν B grade) (N:ℕ)
    (χ:finiteCore cut) (hχ:gradeSupported cut grade N χ)
    (η t A c d r:ℝ) (ha:|t/η|≤A) (hd:0<d) (hdr:d<r) (hc:r<c)
    (hcollar:∀ z∈spectrum ℂ P.K, 0≤z.re ∧ ‖z^2-(c:ℂ)‖≤d)
    (M:ℝ) (hM:0<M)
    (D:SmallSpectralBand (quarterInverseRate cut ν hν P) (Real.sqrt (Real.sqrt M))⁻¹) :
    let b := max 1 (max 1 r⁻¹*(bounds.C+|c|)*((N:ℝ)+3)^7)
    let L := 9+Real.log b/Real.log 2
    let q := d/r
    let s := Real.log M/(16*L*Real.log (Real.log M))
    let K₁ := clockMajorant A c r*(1-q)⁻¹*‖χ‖
    let K₂ := (Real.sqrt (Real.sqrt P.m))⁻¹*
      (clockMajorant A c r*bounds.C_V*((N:ℝ)+3)*‖χ‖)
    1≤Real.log (Real.log M) → 1≤s → s+2≤Real.log M →
      ‖D.Z (scalarFlow cut P η t (coreProject cut S χ))‖≤
        (K₁+K₂)*Real.exp (-(min (-Real.log q) 1)*s) := by
  dsimp only
  intro hL hs hcap
  let b := max 1 (max 1 r⁻¹*(bounds.C+|c|)*((N:ℝ)+3)^7)
  let L := 9+Real.log b/Real.log 2
  let q := d/r
  let s := Real.log M/(16*L*Real.log (Real.log M))
  let K₁ := clockMajorant A c r*(1-q)⁻¹*‖χ‖
  let K₂ := (Real.sqrt (Real.sqrt P.m))⁻¹*
    (clockMajorant A c r*bounds.C_V*((N:ℝ)+3)*‖χ‖)
  let n := ⌊s⌋₊
  change 1≤s at hs
  change s+2≤Real.log M at hcap
  change ‖D.Z (scalarFlow cut P η t (coreProject cut S χ))‖≤
    (K₁+K₂)*Real.exp (-(min (-Real.log q) 1)*s)
  have hr := hd.trans hdr
  have hb : 1≤b := le_max_left _ _
  have hLc : 1≤L := by
    have hh := div_nonneg (Real.log_nonneg hb) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    unfold L
    linarith
  have hq : 0<q := div_pos hd hr
  have hq1 : q<1 := (div_lt_one₀ hr).mpr hdr
  have hV : 0≤bounds.C_V := by linarith [bounds.hCV]
  have hK1 : 0≤K₁ := by unfold K₁ clockMajorant; positivity
  have hK2 : 0≤K₂ := by unfold K₂ clockMajorant; positivity
  have hEnv := actualEnvelope_log bounds.C bounds.C_V (clockMajorant A c r)
    r c (N:ℝ) ‖χ‖ bounds.hC hV (Real.exp_nonneg _) hr (Nat.cast_nonneg _) (norm_nonneg _) n
  change ((n+1:ℕ)*clockMajorant A c r*bounds.C_V*(1+(N:ℝ)+2*(n:ℝ))*
    (max 1 r⁻¹*((bounds.C+|c|)*(1+(N:ℝ)+2*(n:ℝ))^7))^n*‖χ‖)≤
    (clockMajorant A c r*bounds.C_V*((N:ℝ)+3)*‖χ‖)*
    Real.exp (L*((n:ℝ)+1)*Real.log ((n:ℝ)+2)) at hEnv
  have ht := actual_clock_tail_bound cut ν hν B Θ hΘ hx P grade bounds N χ hχ
    η t A c d r ha hd.le hdr hc hcollar M hM D n
  have hmain : ‖D.Z (scalarFlow cut P η t (coreProject cut S χ))‖≤
      K₁*q^(n+1)+K₂*(Real.sqrt (Real.sqrt M))⁻¹*
        Real.exp (L*((n:ℝ)+1)*Real.log ((n:ℝ)+2)) := by
    apply ht.trans
    have he := mul_le_mul_of_nonneg_left hEnv
      (show 0≤(Real.sqrt (Real.sqrt M))⁻¹*(Real.sqrt (Real.sqrt P.m))⁻¹ by positivity)
    unfold K₁ K₂ q
    nlinarith
  have hfinal := geometric_log_optimize K₁ K₂ L q M hK1 hK2 hLc hq hq1 hM hL hs hcap
  change K₁*q^(n+1)+K₂*(Real.sqrt (Real.sqrt M))⁻¹*
      Real.exp (L*((n:ℝ)+1)*Real.log ((n:ℝ)+2))≤_ at hfinal
  exact hmain.trans (by
    convert hfinal using 1 <;> unfold s <;> ring_nf)

#print axioms actual_clock_log_tail

#print axioms actualEnvelope_log
#print axioms large_clock_threshold

#print axioms polyEnvelope_log
#print axioms geometric_log_optimize
end LQG.Kinematics.HeronPhysicalBand
