import LQG.Kinematics.RepairHeronPhysicalBand
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! The original four-ray proper-rate moment from the previous analytic
note. The physical quarter-volume wing is the actual diagonal operator
in the standard recoupled history representation, and the inverse wing
is its concrete bounded pseudoinverse. The key Loewner inequality uses
operator-monotone square root, not a squared inverse. The Riesz argument
puts every projected finite-history volume-quarter vector in the actual
quarter-rate domain, with the original bound. No cumulative time-domain
invariance or unrestricted power moment is claimed. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open LQG.Kinematics.Diagonal LQG.Kinematics.HilbertGraphInverse
open scoped InnerProductSpace LinearPMap
variable {Hist : Type*} (cut : Hist → Cut)
variable {S : Submodule ℂ (Space cut)} [CompleteSpace S]

def quarterVolume (ν : ℝ) : Space cut →ₗ.[ℂ] Space cut :=
  op (b cut) (fun i => Real.sqrt (Real.sqrt (volumeWeight cut ν i)))

theorem finite_quarterVolume_domain (ν : ℝ) :
    finiteCore cut ≤ (quarterVolume cut ν).domain := span_le _ _

/-- Exact physical pairing identity (the original zero-volume sector
has already been derived orthogonal to the true positive band). -/
theorem physical_pairing (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (u : (quarterVolume cut ν).domain) (x : S) :
    inner ℂ (S.orthogonalProjectionOnto (u:Space cut)) x =
      inner ℂ (quarterVolume cut ν u) (Dquarter cut ν hν (x:Space cut)) := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← (b cut).tsum_inner_mul_inner (u:Space cut) (x:Space cut),
    ← (b cut).tsum_inner_mul_inner (quarterVolume cut ν u) (Dquarter cut ν hν (x:Space cut))]
  apply tsum_congr
  intro i
  by_cases hi : volumeWeight cut ν i=0
  · have hz := band_zero_orthogonal cut ν B Θ hΘ hx P x i hi
    rw [Dquarter_matches cut ν hν (x:Space cut) i,hz,mul_zero,mul_zero,mul_zero]
  · have hq : Real.sqrt (Real.sqrt (volumeWeight cut ν i))≠0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (volumeWeight_nonneg cut ν hν i) (Ne.symm hi)))).ne'
    have hu : inner ℂ (quarterVolume cut ν u) (b cut i) =
        (Real.sqrt (Real.sqrt (volumeWeight cut ν i)) : ℂ)*inner ℂ (u:Space cut) (b cut i) := by
      unfold quarterVolume
      exact conjugate_spec _ _ u i
    rw [hu,Dquarter_matches cut ν hν (x:Space cut) i,quarterWeight]
    have hs : (Real.sqrt (Real.sqrt (volumeWeight cut ν i)) : ℂ) *
      ((Real.sqrt (Real.sqrt (volumeWeight cut ν i)))⁻¹ : ℝ) = 1 := by
        rw [← Complex.ofReal_mul,mul_inv_cancel₀ hq,Complex.ofReal_one]
    calc
      _ = 1*inner ℂ (u:Space cut) (b cut i)*inner ℂ (b cut i) (x:Space cut) := by simp
      _ = _ := by rw [← hs]; ring

section BoundedSandwich
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Loewner square-root comparison for actual Hilbert maps. This
intermediate result is applied immediately to the original volume
compression and spectral K below. -/
private theorem sqrtSandwich_bound_general (C K : H→L[ℂ]H)
    (hc : Symmetric C) (hp : Positive C) (hk : Symmetric K)
    (m M : ℝ) (hm : 0<m)
    (hKm : ∀ x:H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x:H, (inner ℂ x (K x)).re ≤ M*‖x‖^2) :
    (Real.sqrt m : ℂ) • C ≤ half C K := by
  let J := sandwich C K
  let L := (Real.sqrt m : ℂ) • C
  have hLsym : Symmetric L := by
    intro x y
    change inner ℂ ((Real.sqrt m : ℂ) • C x) y =
      inner ℂ x ((Real.sqrt m : ℂ) • C y)
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,hc]
  have hLpos : 0 ≤ L := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨hLsym,?_⟩
    intro x
    change 0 ≤ (inner ℂ (L x) x).re
    rw [hLsym]
    change 0≤(inner ℂ x ((Real.sqrt m : ℂ) • C x)).re
    rw [inner_smul_right]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (hp _)
  have hLL : L*L=(m : ℂ) • (C*C) := by
    unfold L
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hm.le]
  have hCform (x : H) : (inner ℂ x (((m : ℂ) • (C*C)) x)).re = m*‖C x‖^2 := by
    change (inner ℂ x ((m:ℂ) • C (C x))).re = _
    rw [inner_smul_right,← hc x (C x)]
    have he : (inner ℂ (C x) (C x)).re = ‖C x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he]
  have hc2 : Symmetric ((m : ℂ) • (C*C)) := by
    intro x y
    change inner ℂ ((m : ℂ) • C (C x)) y = inner ℂ x ((m : ℂ) • C (C y))
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,hc,hc]
  have hJ : Symmetric J := sandwich_symmetric C K hc hk
  have hge : L*L ≤ J := by
    rw [hLL,← sub_nonneg]
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    refine ⟨?_,?_⟩
    · intro x y
      change inner ℂ (J x-((m : ℂ) • (C*C)) x) y =
        inner ℂ x (J y-((m : ℂ) • (C*C)) y)
      rw [inner_sub_left,inner_sub_right,hJ,hc2]
    · intro x
      have h := (sandwich_bounds C K hc m M hKm hKM x).1
      rw [← hCform x] at h
      have hs : inner ℂ ((J-(m:ℂ) • (C*C)) x) x =
          inner ℂ x ((J-(m:ℂ) • (C*C)) x) := by
        change inner ℂ (J x-((m:ℂ) • (C*C)) x) x =
          inner ℂ x (J x-((m:ℂ) • (C*C)) x)
        rw [inner_sub_left,inner_sub_right,hJ,hc2]
      change 0 ≤ (inner ℂ ((J-(m:ℂ) • (C*C)) x) x).re
      rw [hs]
      change 0 ≤ (inner ℂ x (J x-((m:ℂ) • (C*C)) x)).re
      rw [inner_sub_right,Complex.sub_re]
      exact sub_nonneg.mpr h
  have h := CFC.sqrt_le_sqrt _ _ hge
  rw [CFC.sqrt_mul_self L hLpos] at h
  exact h

private def fourth (C K : H→L[ℂ]H) : H→L[ℂ]H := CFC.sqrt (half C K)

private theorem fourth_symm (C K : H→L[ℂ]H) : Symmetric (fourth C K) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (half C K))).inner_left_eq_inner_right

private theorem fourth_square (C K : H→L[ℂ]H) (x:H) :
    fourth C K (fourth C K x)=half C K x :=
  congrArg (fun T:H→L[ℂ]H => T x) (CFC.sqrt_mul_sqrt_self (half C K) (CFC.sqrt_nonneg _))

private theorem fourth_norm (C K : H→L[ℂ]H) (x:H) :
    ‖fourth C K x‖^2 = (inner ℂ x (half C K x)).re := by
  rw [← fourth_square C K x,← fourth_symm C K x]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

private theorem fourth_bound (C K : H→L[ℂ]H)
    (hc : Symmetric C) (hp : Positive C) (hk : Symmetric K)
    (m M : ℝ) (hm : 0<m)
    (hKm : ∀ x:H, m*‖x‖^2 ≤ (inner ℂ x (K x)).re)
    (hKM : ∀ x:H, (inner ℂ x (K x)).re ≤ M*‖x‖^2) (x:H) :
    Real.sqrt m*(inner ℂ x (C x)).re ≤ ‖fourth C K x‖^2 := by
  have h := sqrtSandwich_bound_general C K hc hp hk m M hm hKm hKM
  have hh := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).re_inner_nonneg_right x
  change 0≤(inner ℂ x (half C K x-(Real.sqrt m : ℂ) • C x)).re at hh
  rw [inner_sub_right,Complex.sub_re,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,← fourth_norm C K x] at hh
  exact sub_nonneg.mp hh
end BoundedSandwich

/-- Q is the actual bounded inverse quarter-rate (CKC)^(1/4). -/
def quarterInverseRate (ν : ℝ) (hν : 0 < ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S) : S →L[ℂ] S :=
  fourth (compression cut ν hν S) P.K

private theorem quarterInverseRate_symmetric (ν : ℝ) (hν : 0 < ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S) :
    Symmetric (quarterInverseRate cut ν hν P) := fourth_symm _ _

private theorem quarterInverseRate_square (ν : ℝ) (hν : 0 < ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S) (x : S) :
    quarterInverseRate cut ν hν P (quarterInverseRate cut ν hν P x) =
      half (compression cut ν hν S) P.K x := fourth_square _ _ x

theorem inverseQuarter_comparison (ν : ℝ) (hν : 0 < ν)
    {Θ : Space cut →ₗ.[ℂ] Space cut} (P : PositiveBand cut Θ S) (x : S) :
    ‖Dquarter cut ν hν (x:Space cut)‖ ≤
      (Real.sqrt (Real.sqrt P.m))⁻¹*‖quarterInverseRate cut ν hν P x‖ := by
  have hp : Positive (compression cut ν hν S) := by
    intro y
    rw [compression_form cut ν hν]
    have he : (inner ℂ (Dquarter cut ν hν (y:Space cut)) (Dquarter cut ν hν (y:Space cut))).re =
        ‖Dquarter cut ν hν (y:Space cut)‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [he]
    exact sq_nonneg _
  have h := fourth_bound (compression cut ν hν S) P.K
    (compression_symmetric cut ν hν) hp P.hs P.m P.M P.hm P.lo P.hi x
  rw [compression_form cut ν hν] at h
  have hn : (inner ℂ (Dquarter cut ν hν (x:Space cut)) (Dquarter cut ν hν (x:Space cut))).re =
      ‖Dquarter cut ν hν (x:Space cut)‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [hn] at h
  have hs :
      (Real.sqrt (Real.sqrt P.m)*‖Dquarter cut ν hν (x:Space cut)‖)^2 ≤
        ‖quarterInverseRate cut ν hν P x‖^2 := by
    rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact h
  have hnorm := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp hs
  have hp' := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr P.hm)
  calc
    _ = (Real.sqrt (Real.sqrt P.m))⁻¹*
      (Real.sqrt (Real.sqrt P.m)*‖Dquarter cut ν hν (x:Space cut)‖) := by
      rw [← mul_assoc,inv_mul_cancel₀ hp'.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hp'.le)

/-- Riesz range argument used by the existing analytic core-probe proof.
This is an intermediate tool; it is applied immediately to the actual
Heron volume wing and original sharp-band rate below. -/
private theorem dual_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : H→L[ℂ]H) (hQ : Symmetric Q) (hi : Function.Injective Q)
    (u : H) (A : ℝ) (hA : 0≤A) (hb : ∀ x:H, ‖inner ℂ u x‖ ≤ A*‖Q x‖) :
    ∃ v:H, Q v=u ∧ ‖v‖≤A := by
  let f₀ : (inverseOp Q).domain →ₗ[ℂ] ℂ :=
    (innerₛₗ ℂ u).comp (inverseOp Q).toFun
  have hf (x : (inverseOp Q).domain) : ‖f₀ x‖ ≤ A*‖x‖ := by
    change ‖inner ℂ u (inverseOp Q x)‖≤A*‖(x:H)‖
    simpa only [inverse_spec Q hi x] using hb (inverseOp Q x)
  let f := f₀.mkContinuous A hf
  let F : H→L[ℂ]ℂ := f.extend (Submodule.subtypeL (inverseOp Q).domain)
  let v := (InnerProductSpace.toDual ℂ H).symm F
  have eq (x:H) : F (Q x)=inner ℂ u x := by
    let z : (inverseOp Q).domain := ⟨Q x,(inverse_domain Q _).mpr ⟨x,rfl⟩⟩
    have hh := ContinuousLinearMap.extend_eq f (e:=Submodule.subtypeL (inverseOp Q).domain)
      (inverse_dense Q hi hQ).denseRange_subtypeVal
      isUniformEmbedding_subtypeVal.isUniformInducing z
    change F (Q x)=inner ℂ u (inverseOp Q z) at hh
    rw [show inverseOp Q z=x from inverse_eval Q hi x] at hh
    exact hh
  have hv : Q v=u := by
    apply ext_inner_right ℂ
    intro x
    rw [hQ]
    change inner ℂ v (Q x)=inner ℂ u x
    rw [InnerProductSpace.toDual_symm_apply,eq]
  have hbF : ‖F‖ ≤ A := by
    have h := ContinuousLinearMap.opNorm_extend_le f (e:=Submodule.subtypeL (inverseOp Q).domain)
      (inverse_dense Q hi hQ).denseRange_subtypeVal
      (N:=1) (fun x => by change ‖x‖ ≤ (1:ℝ)*‖x‖; simp)
    have hf' : ‖f‖ ≤ A := ContinuousLinearMap.opNorm_le_bound _ hA hf
    exact (by simpa only [NNReal.coe_one,one_mul] using h : ‖F‖≤‖f‖).trans hf'
  exact ⟨v,hv,by simpa only [v,LinearIsometryEquiv.norm_map] using hbF⟩

/-- Original CP17 core half-moment R^{1/4} P u, now on actual unbounded
recoupled volume and the true compact density restriction. -/
theorem core_quarter_rate_moment (ν : ℝ) (hν : 0 < ν) (B : finiteCore cut →ₗ[ℂ] finiteCore cut)
    (Θ : Space cut →ₗ.[ℂ] Space cut) (hΘ : IsSelfAdjoint Θ)
    (hx : densityCore cut ν B ≤ Θ) (P : PositiveBand cut Θ S)
    (u : (quarterVolume cut ν).domain) :
    ∃ z : (inverseOp (quarterInverseRate cut ν hν P)).domain,
      (z:S) = S.orthogonalProjectionOnto (u:Space cut) ∧
      ‖inverseOp (quarterInverseRate cut ν hν P) z‖^2 ≤
        (Real.sqrt P.m)⁻¹*‖quarterVolume cut ν u‖^2 := by
  let Q := quarterInverseRate cut ν hν P
  let C := compression cut ν hν S
  let A := (Real.sqrt (Real.sqrt P.m))⁻¹*‖quarterVolume cut ν u‖
  have hC := compression_symmetric cut ν hν (S:=S)
  have hCi := compression_injective cut ν hν B Θ hΘ hx P
  have hJ := sandwich_nonneg C P.K hC P.hs P.m P.hm.le P.lo
  have hJi := sandwich_injective C P.K hCi (injective_of_coercive P.K P.m P.hm P.lo)
  have hHi := half_injective C P.K hJ hJi
  have hQi : Function.Injective Q := by
    intro a b he
    apply hHi
    rw [← quarterInverseRate_square cut ν hν P a,
      ← quarterInverseRate_square cut ν hν P b,he]
  have hb (x : S) : ‖inner ℂ (S.orthogonalProjectionOnto (u:Space cut)) x‖ ≤ A*‖Q x‖ := by
    rw [physical_pairing cut ν hν B Θ hΘ hx P u x]
    calc
      _ ≤ ‖quarterVolume cut ν u‖*‖Dquarter cut ν hν (x:Space cut)‖ := norm_inner_le_norm _ _
      _ ≤ ‖quarterVolume cut ν u‖*((Real.sqrt (Real.sqrt P.m))⁻¹*‖Q x‖) :=
        mul_le_mul_of_nonneg_left (inverseQuarter_comparison cut ν hν P x) (norm_nonneg _)
      _ = _ := by unfold A; ring
  obtain ⟨v,hv,hvn⟩ := dual_range Q (quarterInverseRate_symmetric cut ν hν P) hQi
    (S.orthogonalProjectionOnto (u:Space cut)) A (by positivity) hb
  let z : (inverseOp Q).domain :=
    ⟨Q v,(inverse_domain Q _).mpr ⟨v,rfl⟩⟩
  refine ⟨z,hv,?_⟩
  rw [inverse_eval Q hQi v]
  have ha : 0≤A := by positivity
  have h := (sq_le_sq₀ (norm_nonneg v) ha).2 hvn
  unfold A at h
  rw [mul_pow,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)] at h
  exact h

#print axioms physical_pairing
#print axioms inverseQuarter_comparison
#print axioms core_quarter_rate_moment
end LQG.Kinematics.HeronPhysicalBand
