import LQG.Kinematics.RepairHeronCoreQuarterRateMoment
import LQG.Kinematics.RepairHeronElapsedDomain

/-! Original QSD instantaneous-rate terminal detector: exact projection
algebra and Hilbert norm loss for the true compact-band generator and
the actual unbounded rate. The Borel spectral resolution of the positive
bounded inverse-quarter-rate is a standard spectral-theorem interface;
the restriction and commutation laws below express that resolution,
not an extra rate-moment hypothesis. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exp_clock_norm (K : H →L[ℂ] H) (hK : Symmetric K) (a : ℝ) (x : H) :
    ‖NormedSpace.exp ((-Complex.I*(a:ℂ)) • K) x‖=‖x‖ := by
  let A : H →L[ℂ] H := (-Complex.I*(a:ℂ)) • K
  letI : NormedAlgebra ℚ (H→L[ℂ]H) := .restrictScalars ℚ ℂ (H→L[ℂ]H)
  have hstarK : star K = K := LinearMap.IsSymmetric.clm_adjoint_eq hK
  have hA : star A = -A := by
    unfold A
    rw [star_smul,hstarK,star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
    simp [Complex.conj_I,neg_smul,mul_comm]
  have hU := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (𝔸:=H→L[ℂ] H)
    (show A∈skewAdjoint (H→L[ℂ] H) from skewAdjoint.mem_iff.mpr hA)
  have hI : star (NormedSpace.exp A)*NormedSpace.exp A=1 := (Unitary.mem_iff.mp hU).1
  have hnorm : inner ℂ (NormedSpace.exp A x) (NormedSpace.exp A x)=inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x ((star (NormedSpace.exp A)*NormedSpace.exp A) x)=inner ℂ x x
    rw [hI]
    rfl
  have hq := congrArg (RCLike.re (K:=ℂ)) hnorm
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq

/-- Standard spectral projection for the interval [0,δ) of an actual
positive bounded operator Q, from the Borel spectral theorem.
Only the restricted norm and exact commutation are used here. -/
structure SmallSpectralBand (Q : H→L[ℂ]H) (δ : ℝ) where
  U : Submodule ℂ H
  closed : IsClosed (U:Set H)
  commutes : ∀ x:H, Q (letI := closed.completeSpace_coe; U.starProjection x) =
    (letI := closed.completeSpace_coe; U.starProjection (Q x))
  restricted : ∀ x:H, x∈U → ‖Q x‖≤δ*‖x‖

def SmallSpectralBand.Z {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ) : H→L[ℂ]H :=
  letI := R.closed.completeSpace_coe
  R.U.starProjection

def SmallSpectralBand.E {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ) : H→L[ℂ]H :=
  1-R.Z

private theorem tail_norm_le {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ) (x:H) :
    ‖R.Z x‖≤‖x‖ := by
  letI := R.closed.completeSpace_coe
  exact R.U.norm_starProjection_apply_le x

private theorem keep_norm_le {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ) (x:H) :
    ‖R.E x‖≤‖x‖ := by
  letI := R.closed.completeSpace_coe
  change ‖(ContinuousLinearMap.id ℂ H-R.U.starProjection) x‖≤‖x‖
  rw [← Submodule.starProjection_orthogonal]
  exact _root_.Submodule.norm_starProjection_apply_le _ x

private theorem fourth_square_aux (C K : H→L[ℂ]H) (x:H) :
    CFC.sqrt (half C K) (CFC.sqrt (half C K) x)=half C K x :=
  congrArg (fun T:H→L[ℂ]H=>T x) (CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _))

private theorem tail_preimage {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ)
    (hδ : 0≤δ) (z:H) : ‖R.Z (Q z)‖≤δ*‖z‖ := by
  letI := R.closed.completeSpace_coe
  change ‖R.U.starProjection (Q z)‖≤δ*‖z‖
  rw [← R.commutes z]
  exact (R.restricted _ (R.U.starProjection_apply_mem z)).trans
    (mul_le_mul_of_nonneg_left (tail_norm_le R z) hδ)

/-- Actual same-event sequential effect, no assumption X commutes with
the detector. Loss in the expectation is at most twice the removed norm
for a normalized state. -/
theorem same_event_loss {Q : H→L[ℂ]H} {δ : ℝ} (R : SmallSpectralBand Q δ)
    (X : H→L[ℂ]H) (hX : ‖X‖≤1) (ψ:H) (hψ : ‖ψ‖=1) :
    |(inner ℂ ψ (X ψ)).re-(inner ℂ (R.E ψ) (X (R.E ψ))).re| ≤ 2*‖R.Z ψ‖ := by
  have hx (x:H) : ‖X x‖≤‖x‖ := by
    calc
      _≤‖X‖*‖x‖ := X.le_opNorm x
      _≤1*‖x‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg x)
      _=_ := one_mul _
  have he : ψ-R.E ψ=R.Z ψ := by
    change ψ-(ψ-R.Z ψ)=R.Z ψ
    abel
  have he1 : ‖R.E ψ‖≤1 := (keep_norm_le R ψ).trans_eq hψ
  have hd : inner ℂ ψ (X ψ)-inner ℂ (R.E ψ) (X (R.E ψ)) =
      inner ℂ (R.Z ψ) (X ψ)+inner ℂ (R.E ψ) (X (R.Z ψ)) := by
    rw [← he,map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [← Complex.sub_re,hd,Complex.add_re]
  calc
    _ ≤ |(inner ℂ (R.Z ψ) (X ψ)).re|+|(inner ℂ (R.E ψ) (X (R.Z ψ))).re| := abs_add_le _ _
    _ ≤ ‖inner ℂ (R.Z ψ) (X ψ)‖+‖inner ℂ (R.E ψ) (X (R.Z ψ))‖ :=
      add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    _ ≤ ‖R.Z ψ‖*‖X ψ‖+‖R.E ψ‖*‖X (R.Z ψ)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖R.Z ψ‖*1+1*‖R.Z ψ‖ := by
      gcongr
      · exact (hx ψ).trans_eq hψ
      · exact hx _
    _ = _ := by ring
end Hilbert

variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

theorem actual_clock_norm {Θ : Space cut→ₗ.[ℂ] Space cut}
    (P : PositiveBand cut Θ S) (η t : ℝ) (ψ:S) :
    ‖scalarFlow cut P η t ψ‖=‖ψ‖ :=
  exp_clock_norm P.K P.hs (t/η) ψ

/-- The true rate bin R>M corresponds to Q=R^(-1/4)<M^(-1/4).
The bound is derived from the already established physical core moment,
not asserted as a tail assumption. -/
theorem actual_tail_core (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (Θ : Space cut→ₗ.[ℂ]Space cut)
    (hΘ : IsSelfAdjoint Θ) (hx : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (M : ℝ) (hM : 0<M)
    (D : SmallSpectralBand (quarterInverseRate cut ν hν P) (Real.sqrt (Real.sqrt M))⁻¹)
    (u : (quarterVolume cut ν).domain) :
    ‖D.Z (S.orthogonalProjectionOnto (u:Space cut))‖≤
      (Real.sqrt (Real.sqrt M))⁻¹*(Real.sqrt (Real.sqrt P.m))⁻¹*
      ‖quarterVolume cut ν u‖ := by
  obtain ⟨z,hz,hn⟩ := core_quarter_rate_moment cut ν hν B Θ hΘ hx P u
  let v := inverseOp (quarterInverseRate cut ν hν P) z
  have hQ : quarterInverseRate cut ν hν P v=(z:S) :=
    inverse_spec _ (by
      -- Q injectivity follows from the inverse preimage and a fourth power.
      intro a b he
      have hC := compression_symmetric cut ν hν (S:=S)
      have hCi := compression_injective cut ν hν B Θ hΘ hx P
      have hJ := sandwich_nonneg (compression cut ν hν S) P.K hC P.hs P.m P.hm.le P.lo
      have hJi := sandwich_injective _ _ hCi (injective_of_coercive P.K P.m P.hm P.lo)
      apply half_injective _ _ hJ hJi
      have h2 (x:S) : quarterInverseRate cut ν hν P (quarterInverseRate cut ν hν P x)=
          half (compression cut ν hν S) P.K x := by
        exact fourth_square_aux _ _ x
      rw [← h2,← h2,he]) z
  have hn' : ‖v‖≤(Real.sqrt (Real.sqrt P.m))⁻¹*‖quarterVolume cut ν u‖ := by
    have hn'' := hn
    change ‖v‖^2≤_ at hn''
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact hn''
  rw [← hz,← hQ]
  calc
    _ ≤ (Real.sqrt (Real.sqrt M))⁻¹*‖v‖ := tail_preimage D (by positivity) v
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn' (by positivity)

/-- Transfer the true core tail to a genuine finite-history
approximation of the exact scalar-time state. -/
theorem actual_tail_approx (ν : ℝ) (hν : 0<ν)
    (B : finiteCore cut→ₗ[ℂ]finiteCore cut) (Θ : Space cut→ₗ.[ℂ]Space cut)
    (hΘ : IsSelfAdjoint Θ) (hx : densityCore cut ν B≤Θ) (P : PositiveBand cut Θ S)
    (M : ℝ) (hM : 0<M)
    (D : SmallSpectralBand (quarterInverseRate cut ν hν P) (Real.sqrt (Real.sqrt M))⁻¹)
    (ψ:S) (u:(quarterVolume cut ν).domain) :
    ‖D.Z ψ‖≤‖ψ-S.orthogonalProjectionOnto (u:Space cut)‖+
      (Real.sqrt (Real.sqrt M))⁻¹*(Real.sqrt (Real.sqrt P.m))⁻¹*
      ‖quarterVolume cut ν u‖ := by
  let v := S.orthogonalProjectionOnto (u:Space cut)
  calc
    _=‖D.Z (ψ-v)+D.Z v‖ := by rw [map_sub,sub_add_cancel]
    _≤‖D.Z (ψ-v)‖+‖D.Z v‖ := norm_add_le _ _
    _≤_ := add_le_add (tail_norm_le D _) (actual_tail_core cut ν hν B Θ hΘ hx P M hM D u)

#print axioms actual_clock_norm
#print axioms same_event_loss
#print axioms actual_tail_core
#print axioms actual_tail_approx
end LQG.Kinematics.HeronPhysicalBand
