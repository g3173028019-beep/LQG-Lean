import LQG.Kinematics.RepairHeronCoreQuarterRateMoment

/-! Actual finite-history Taylor probes of the previous QSD rate
construction. The center is applied to the exact ordered density
operator -2 sqrt(V) B sqrt(V), not the old smooth reference. Each
power remains in the original finite core, and the projected powers
are exactly powers of the true compact positive band K². The
no-erasing original graded source estimate is an explicit physical
interface to the previously derived raw bound (not an estimate of
the Taylor polynomial itself). -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Kinematics.HilbertGraphInverse LQG.Kinematics.Diagonal
open scoped InnerProductSpace LinearPMap
variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

def densityEnd (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut) :
    finiteCore cut→ₗ[ℂ]finiteCore cut :=
  (-2:ℂ) • ((wing cut ν).comp (B.comp (wing cut ν)))

def centeredDensity (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (c:ℝ) :
    finiteCore cut→ₗ[ℂ]finiteCore cut :=
  densityEnd cut ν B-(c:ℂ) • LinearMap.id

def centeredBand {Θ : Space cut→ₗ.[ℂ]Space cut} (P : PositiveBand cut Θ S) (c:ℝ) :
    S→L[ℂ] S := P.K*P.K-(c:ℂ) • 1

def coreProject (S : Submodule ℂ (Space cut)) [CompleteSpace S] :
    finiteCore cut→ₗ[ℂ]S :=
  S.orthogonalProjectionOnto.toLinearMap.comp (finiteCore cut).subtype

theorem density_projection (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut)
    (Θ : Space cut→ₗ.[ℂ]Space cut) (hΘ : IsSelfAdjoint Θ)
    (he : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (u : finiteCore cut) :
    coreProject cut S (densityEnd cut ν B u)=P.K (P.K (coreProject cut S u)) := by
  let p := coreProject cut S
  have hf := (LinearPMap.le_graph_iff.mpr he) ((densityCore cut ν B).mem_graph u)
  obtain ⟨z,hz,hy⟩ := Θ.mem_graph_iff.mp hf
  change (z:Space cut)=(u:Space cut) at hz
  change Θ z=(densityEnd cut ν B u:Space cut) at hy
  have hsym : Θ.IsFormalAdjoint Θ := by
    have hh := LinearPMap.adjoint_isFormalAdjoint hΘ.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hΘ] at hh
    exact hh
  apply ext_inner_right ℂ
  intro x
  have hh := hsym z ⟨(x:Space cut),P.inDomain x⟩
  rw [hy,hz,P.square x] at hh
  change inner ℂ (S.orthogonalProjectionOnto (densityEnd cut ν B u:Space cut)) x =
    inner ℂ (P.K (P.K (S.orthogonalProjectionOnto (u:Space cut)))) x
  rw [P.hs,P.hs,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact hh

theorem centered_projection (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut)
    (Θ : Space cut→ₗ.[ℂ]Space cut) (hΘ : IsSelfAdjoint Θ)
    (he : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S) (c : ℝ)
    (u : finiteCore cut) :
    coreProject cut S (centeredDensity cut ν B c u)=centeredBand cut P c (coreProject cut S u) := by
  change coreProject cut S (densityEnd cut ν B u-(c:ℂ) • u)=
    P.K (P.K (coreProject cut S u))-(c:ℂ) • coreProject cut S u
  rw [map_sub,map_smul,density_projection cut ν B Θ hΘ he P]

/-- Actual physical unprojected powers. Every one of them is on the
common finite-history core independent of the extension. -/
def powerProbe (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (c:ℝ) (χ:finiteCore cut)
    (n:ℕ) : finiteCore cut := ((centeredDensity cut ν B c)^n) χ

theorem powerProbe_project (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut)
    (Θ : Space cut→ₗ.[ℂ]Space cut) (hΘ : IsSelfAdjoint Θ)
    (he : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S) (c : ℝ)
    (χ:finiteCore cut) (n:ℕ) :
    coreProject cut S (powerProbe cut ν B c χ n)=((centeredBand cut P c)^n) (coreProject cut S χ) := by
  induction n with
  | zero => simp [powerProbe]
  | succ n ih =>
    rw [powerProbe,pow_succ',Module.End.mul_apply,centered_projection cut ν B Θ hΘ he P,pow_succ']
    change centeredBand cut P c (coreProject cut S (powerProbe cut ν B c χ n))=_
    rw [ih]
    rfl

def polynomialProbe (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (c:ℝ)
    (χ:finiteCore cut) (a:ℕ→ℂ) (n:ℕ) : finiteCore cut :=
  ∑ k∈Finset.range (n+1), a k • powerProbe cut ν B c χ k

theorem polynomialProbe_project (ν : ℝ) (B : finiteCore cut→ₗ[ℂ]finiteCore cut)
    (Θ : Space cut→ₗ.[ℂ]Space cut) (hΘ : IsSelfAdjoint Θ)
    (he : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S) (c:ℝ)
    (χ:finiteCore cut) (a:ℕ→ℂ) (n:ℕ) :
    coreProject cut S (polynomialProbe cut ν B c χ a n)=
      ∑ k∈Finset.range (n+1), a k • ((centeredBand cut P c)^k) (coreProject cut S χ) := by
  unfold polynomialProbe
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,powerProbe_project cut ν B Θ hΘ he P]

def gradeSupported (grade:Hist→ℕ) (N:ℕ) (u:finiteCore cut) : Prop :=
  ∀ i:Index cut, N<grade i.1 → (u:Space cut) i=0

theorem gradeSupported_mono (grade:Hist→ℕ) {N M:ℕ} (h: N≤M) {u:finiteCore cut}
    (hu:gradeSupported cut grade N u) : gradeSupported cut grade M u :=
  fun i hi => hu i (h.trans_lt hi)

/-- The actual raw degree shifts and raw norm estimate from the prior
analytic original graph-changing E/T proof. Fixed mesh and initial
spin constants are C and C_V. This interface is only at the original
unprojected density and actual physical AL volume weights. -/
structure RawGradeBounds (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ) where
  C : ℝ
  C_V : ℝ
  hC : 1≤C
  hCV : 1≤C_V
  shift : ∀ N u, gradeSupported cut grade N u →
    gradeSupported cut grade (N+2) (densityEnd cut ν B u)
  rawNorm : ∀ N u, gradeSupported cut grade N u →
    ‖densityEnd cut ν B u‖≤C*(1+(N:ℝ))^7*‖u‖
  volumeNorm : ∀ N i, grade i.1≤N →
    Real.sqrt (Real.sqrt (volumeWeight cut ν i))≤C_V*(1+(N:ℝ))

theorem centered_grade (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ)
    (bounds:RawGradeBounds cut ν B grade) (c:ℝ) (N:ℕ) (u:finiteCore cut)
    (hu:gradeSupported cut grade N u) :
    gradeSupported cut grade (N+2) (centeredDensity cut ν B c u) := by
  intro i hi
  have ha := bounds.shift N u hu i hi
  have hb := hu i (by omega)
  change ((densityEnd cut ν B u:Space cut)-(c:ℂ) • (u:Space cut)) i=0
  simp [ha,hb]

theorem centered_norm_bound (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ)
    (bounds:RawGradeBounds cut ν B grade) (c:ℝ) (N:ℕ) (u:finiteCore cut)
    (hu:gradeSupported cut grade N u) :
    ‖centeredDensity cut ν B c u‖≤(bounds.C+|c|)*(1+(N:ℝ))^7*‖u‖ := by
  change ‖densityEnd cut ν B u-(c:ℂ) • u‖≤_
  have h := bounds.rawNorm N u hu
  have hp : 1≤(1+(N:ℝ))^7 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  calc
    _≤‖densityEnd cut ν B u‖+‖(c:ℂ) • u‖ := norm_sub_le _ _
    _≤bounds.C*(1+(N:ℝ))^7*‖u‖+|c| *‖u‖ := by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]; exact add_le_add h le_rfl
    _≤_ := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (abs_nonneg c)) (norm_nonneg u)
      nlinarith

theorem powerProbe_grade (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ)
    (bounds:RawGradeBounds cut ν B grade) (c:ℝ) (N:ℕ) (χ:finiteCore cut)
    (hu:gradeSupported cut grade N χ) (k:ℕ) :
    gradeSupported cut grade (N+2*k) (powerProbe cut ν B c χ k) := by
  induction k with
  | zero => simpa [powerProbe] using hu
  | succ k ih =>
    rw [powerProbe,pow_succ',Module.End.mul_apply]
    have h := centered_grade cut ν B grade bounds c (N+2*k) (powerProbe cut ν B c χ k) ih
    simpa [powerProbe,show N+2*(k+1)=N+2*k+2 by omega] using h

/-- Exact finite-degree upper bound on every raw power, with a common
larger grade cap n. This is the old product bound with all factors
replaced by their largest (still yields n log n). -/
theorem powerProbe_growth (ν:ℝ) (B:finiteCore cut→ₗ[ℂ]finiteCore cut) (grade:Hist→ℕ)
    (bounds:RawGradeBounds cut ν B grade) (c:ℝ) (N:ℕ) (χ:finiteCore cut)
    (hχ:gradeSupported cut grade N χ) (n k:ℕ) (hk:k≤n) :
    ‖powerProbe cut ν B c χ k‖≤
      ((bounds.C+|c|)*(1+(N:ℝ)+2*(n:ℝ))^7)^k*‖χ‖ := by
  let L := (bounds.C+|c|)*(1+(N:ℝ)+2*(n:ℝ))^7
  have hL : 0≤L := by
    have hc : 0≤bounds.C := by linarith [bounds.hC]
    unfold L; positivity
  change ‖powerProbe cut ν B c χ k‖≤L^k*‖χ‖
  induction k with
  | zero => simp [powerProbe]
  | succ k ih =>
    have hg := powerProbe_grade cut ν B grade bounds c N χ hχ k
    have hh := centered_norm_bound cut ν B grade bounds c (N+2*k) _ hg
    rw [powerProbe,pow_succ',Module.End.mul_apply]
    calc
      _≤(bounds.C+|c|)*(1+((N+2*k:ℕ):ℝ))^7*‖powerProbe cut ν B c χ k‖ := hh
      _≤L*(L^k*‖χ‖) := by
        apply mul_le_mul
        · unfold L
          push_cast
          apply mul_le_mul_of_nonneg_left _ (by linarith [bounds.hC,abs_nonneg c])
          apply pow_le_pow_left₀ (by positivity)
          have hkn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show k≤n by omega)
          linarith
        · exact ih (by omega)
        · exact norm_nonneg _
        · exact hL
      _=_ := by rw [pow_succ']; ring

def coreQuarter (ν:ℝ) : finiteCore cut→ₗ[ℂ]Space cut :=
  (quarterVolume cut ν).toFun.comp ((finiteCore cut).subtype.codRestrict _
    (fun u => finite_quarterVolume_domain cut ν u.property))

theorem quarter_core_growth (ν:ℝ) (hν:0<ν) (B:finiteCore cut→ₗ[ℂ]finiteCore cut)
    (grade:Hist→ℕ) (bounds:RawGradeBounds cut ν B grade) (N:ℕ)
    (u:finiteCore cut) (hu:gradeSupported cut grade N u) :
    ‖coreQuarter cut ν u‖≤bounds.C_V*(1+(N:ℝ))*‖u‖ := by
  let x:(quarterVolume cut ν).domain := ⟨u.val,finite_quarterVolume_domain cut ν u.property⟩
  have he (i:Index cut) : (coreQuarter cut ν u) i =
      (Real.sqrt (Real.sqrt (volumeWeight cut ν i)):ℂ)*(u:Space cut) i := by
    have hh := coefficients (b cut) (fun i=>Real.sqrt (Real.sqrt (volumeWeight cut ν i))) x i
    rw [← (b cut).repr_apply_apply,← (b cut).repr_apply_apply] at hh
    exact hh
  have hh : 0≤bounds.C_V*(1+(N:ℝ)) := by
    have hc : 0≤bounds.C_V := by linarith [bounds.hCV]
    positivity
  have hb : ‖coreQuarter cut ν u‖≤‖(bounds.C_V*(1+(N:ℝ))) • (u:Space cut)‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    rw [he]
    change ‖(Real.sqrt (Real.sqrt (volumeWeight cut ν i)):ℂ)*(u:Space cut) i‖≤
      ‖((bounds.C_V*(1+(N:ℝ))) : ℝ) • (u:Space cut) i‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),norm_smul,
      Real.norm_of_nonneg hh]
    by_cases h : grade i.1≤N
    · exact mul_le_mul_of_nonneg_right (bounds.volumeNorm N i h) (norm_nonneg _)
    · rw [hu i (by omega),norm_zero,mul_zero,mul_zero]
  change ‖coreQuarter cut ν u‖≤bounds.C_V*(1+(N:ℝ))*‖(u:Space cut)‖
  simpa only [norm_smul,Real.norm_of_nonneg hh] using hb


/-- The already derived raw degree growth pays the finite Taylor
polynomial's actual quarter-volume norm. This is the n log n envelope,
written as integer powers to retain exact constants. -/
theorem polynomialQuarter_growth (ν:ℝ) (hν:0<ν) (B:finiteCore cut→ₗ[ℂ]finiteCore cut)
    (grade:Hist→ℕ) (bounds:RawGradeBounds cut ν B grade) (c:ℝ) (N:ℕ)
    (χ:finiteCore cut) (hχ:gradeSupported cut grade N χ)
    (a:ℕ→ℂ) (r C:ℝ) (hr:0<r) (hC:0≤C)
    (ha:∀ k, ‖a k‖≤C/r^k) (n:ℕ) :
    ‖coreQuarter cut ν (polynomialProbe cut ν B c χ a n)‖≤
      (n+1:ℕ)*C*bounds.C_V*(1+(N:ℝ)+2*(n:ℝ))*
        (max 1 r⁻¹*((bounds.C+|c|)*(1+(N:ℝ)+2*(n:ℝ))^7))^n*‖χ‖ := by
  let G := 1+(N:ℝ)+2*(n:ℝ)
  let L := (bounds.C+|c|)*G^7
  let W := max 1 r⁻¹*L
  have hL : 1≤L := by
    have h1 : 1≤bounds.C+|c| := by linarith [bounds.hC,abs_nonneg c]
    have h2 : 1≤G^7 := one_le_pow₀ (by unfold G; linarith [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) n])
    unfold L
    nlinarith
  have hW : 1≤W := by
    have hm : (1:ℝ)≤max 1 r⁻¹ := le_max_left _ _
    unfold W
    nlinarith
  have hV : 0≤bounds.C_V := by linarith [bounds.hCV]
  have hG : 0≤G := by unfold G; positivity
  have hL0 : 0≤L := by linarith
  have hW0 : 0≤W := by linarith
  have hbound (k:ℕ) (hk:k≤n) :
      ‖a k • coreQuarter cut ν (powerProbe cut ν B c χ k)‖≤
        C*bounds.C_V*G*W^n*‖χ‖ := by
    have hgrade := gradeSupported_mono cut grade (show N+2*k≤N+2*n by omega)
      (powerProbe_grade cut ν B grade bounds c N χ hχ k)
    have hqu := quarter_core_growth cut ν hν B grade bounds (N+2*n) _ hgrade
    have hs : 1+((N+2*n:ℕ):ℝ)=G := by unfold G; push_cast; ring
    rw [hs] at hqu
    have hpow := powerProbe_growth cut ν B grade bounds c N χ hχ n k hk
    have ha' : ‖a k‖≤C*(r⁻¹)^k := by rw [inv_pow,← div_eq_mul_inv]; exact ha k
    have hp : r⁻¹*L ≤ W := mul_le_mul_of_nonneg_right (le_max_right _ _) hL0
    have hk' : (r⁻¹*L)^k≤W^n :=
      (pow_le_pow_left₀ (by positivity) hp k).trans (pow_le_pow_right₀ hW hk)
    calc
      _=‖a k‖*‖coreQuarter cut ν (powerProbe cut ν B c χ k)‖ := norm_smul _ _
      _≤(C*(r⁻¹)^k)*(bounds.C_V*G*‖powerProbe cut ν B c χ k‖) :=
        mul_le_mul ha' hqu (norm_nonneg _) (by positivity)
      _≤(C*(r⁻¹)^k)*(bounds.C_V*G*(L^k*‖χ‖)) := by gcongr
      _=C*bounds.C_V*G*(r⁻¹*L)^k*‖χ‖ := by rw [mul_pow (r⁻¹) L]; ring
      _≤_ := by gcongr
  unfold polynomialProbe
  rw [map_sum]
  simp only [map_smul]
  calc
    _≤∑ k∈Finset.range (n+1), ‖a k • coreQuarter cut ν (powerProbe cut ν B c χ k)‖ :=
      norm_sum_le _ _
    _≤∑ k∈Finset.range (n+1), (C*bounds.C_V*G*W^n*‖χ‖) :=
      Finset.sum_le_sum (fun k hk=>hbound k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _=_ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,G,W,L]; ring

#print axioms polynomialQuarter_growth
#print axioms density_projection
#print axioms powerProbe_project
#print axioms polynomialProbe_project
#print axioms powerProbe_grade
#print axioms powerProbe_growth
#print axioms quarter_core_growth
end LQG.Kinematics.HeronPhysicalBand
