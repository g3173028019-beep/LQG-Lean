import LQG.Geometry.GaussianHistoryTransport
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual coordinate differentiability and real kernel estimates for the
four-dimensional HLL binned-metric reconstruction. The data are real
metric component functions on the material coordinate collar (extended
with compact cutoffs); no smoothing theorem is assumed. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open MeasureTheory Set Filter
open scoped Convolution Topology ContDiff
noncomputable section

def basisVec (a : I) : Point := Pi.single a 1
def D (a : I) (f : Point → ℝ) : Point → ℝ :=
  fun x => fderiv ℝ f x (basisVec a)

theorem line_derivative (x : Point) (a : I) :
    HasDerivAt (line x a) (basisVec a) 0 := by
  have h := (hasDerivAt_const (0:ℝ) x).add
    ((hasDerivAt_id (0:ℝ)).smul_const (basisVec a))
  convert h using 1
  · funext t i
    by_cases hi : i=a
    · simp [line,basisVec,hi]
    · simp [line,basisVec,hi]
  · simp

theorem actual_pd_eq_D (f : Point → ℝ) (x : Point) (a : I)
    (hf : DifferentiableAt ℝ f x) : pd f a x=D a f x := by
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_derivative x a) (line_zero x a).symm
  exact h.deriv

theorem D_smooth (f : Point → ℝ) (a : I) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (D a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_compact (f : Point → ℝ) (a : I) (hf : HasCompactSupport f) :
    HasCompactSupport (D a f) := hf.fderiv_apply ℝ (basisVec a)

def iterD : List I → (Point → ℝ) → Point → ℝ
  | [], f => f
  | a::as, f => D a (iterD as f)

def iterPD : List I → (Point → ℝ) → Point → ℝ
  | [], f => f
  | a::as, f => fun x => pd (iterPD as f) a x

theorem iterD_smooth (as : List I) (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iterD as f) := by
  induction as with
  | nil => exact hf
  | cons a as ih => exact D_smooth _ _ ih

theorem iterD_compact (as : List I) (f : Point → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (iterD as f) := by
  induction as with
  | nil => exact hf
  | cons a as ih => exact D_compact _ _ ih

theorem iterPD_eq_iterD (as : List I) (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) :
    iterPD as f=iterD as f := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      funext x
      simp only [iterPD,iterD,ih]
      exact actual_pd_eq_D _ _ _ ((iterD_smooth as f hf).differentiable (by simp) x)

def mulL : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ

def conv (f k : Point → ℝ) : Point → ℝ :=
  f ⋆[mulL, volume] k

theorem conv_integral (f k : Point → ℝ) (x : Point) :
    conv f k x = ∫ y, f y*k (x-y) := by
  rfl

theorem conv_comm (f k : Point → ℝ) : conv f k=conv k f := by
  have hflip : mulL.flip=mulL := by
    ext a b
    exact mul_comm _ _
  unfold conv
  rw [← convolution_flip mulL, hflip]

theorem conv_smooth (f k : Point → ℝ) (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hK : HasCompactSupport k) :
    ContDiff ℝ ∞ (conv f k) :=
  hK.contDiff_convolution_right mulL hf hk

/-- Actual derivative under the compactly supported convolution integral,
using the standard proved Mathlib theorem. -/
theorem D_conv_right (f k : Point → ℝ) (a : I)
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ ∞ k)
    (hK : HasCompactSupport k) : D a (conv f k)=conv f (D a k) := by
  funext x
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hd := hK.hasFDerivAt_convolution_right mulL hf hk1 x
  change fderiv ℝ (f ⋆[mulL,volume] k) x (basisVec a)=_
  rw [hd.fderiv]
  exact convolution_precompR_apply mulL hf (hK.fderiv ℝ)
    (hk1.continuous_fderiv one_ne_zero) x (basisVec a)

theorem iterD_conv_right (as : List I) (f k : Point → ℝ)
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ ∞ k)
    (hK : HasCompactSupport k) : iterD as (conv f k)=conv f (iterD as k) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [iterD,ih]
      exact D_conv_right f _ a hf (iterD_smooth as k hk) (iterD_compact as k hK)

theorem iterD_conv_left (as : List I) (f k : Point → ℝ)
    (hk : LocallyIntegrable k volume) (hf : ContDiff ℝ ∞ f)
    (hF : HasCompactSupport f) :
    iterD as (conv f k)=conv (iterD as f) k := by
  rw [conv_comm f k, iterD_conv_right as k f hk hf hF, conv_comm k (iterD as f)]

/-- The actual measured field convolution error is paid by the L¹ norm
of its actual differentiated kernel, not by a formal derivative count. -/
theorem conv_data_error (f g k : Point → ℝ) (x : Point) (ε : ℝ)
    (hε : 0 ≤ ε) (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (hk : Continuous k) (hK : HasCompactSupport k)
    (h : ∀ y, |f y-g y| ≤ ε) :
    |conv f k x-conv g k x| ≤ ε * ∫ y, |k y| := by
  rw [conv_comm f k, conv_comm g k, conv_integral, conv_integral]
  have hF := hK.convolutionExists_right mulL hf hk x
  have hG := hK.convolutionExists_right mulL hg hk x
  have hF' := hK.convolutionExists_left mulL hk hf x
  have hG' := hK.convolutionExists_left mulL hk hg x
  change Integrable (fun y => k y*f (x-y)) at hF'
  change Integrable (fun y => k y*g (x-y)) at hG'
  rw [← integral_sub hF' hG']
  have hkg : Integrable (fun y => |k y|) := by
    exact (hk.abs.integrable_of_hasCompactSupport (hK.comp_left abs_zero))
  calc
    _ ≤ ∫ y, ‖k y*f (x-y)-k y*g (x-y)‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, ε*|k y| := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact hkg.const_mul ε
      · exact Eventually.of_forall fun y => by
          dsimp
          rw [← mul_sub,abs_mul,mul_comm ε]
          exact mul_le_mul_of_nonneg_left (h (x-y)) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- A smooth reference component suffers only its local Lipschitz bias
under a nonnegative normalized compact smoothing kernel. -/
theorem conv_bias (f k : Point → ℝ) (x : Point) (δ : ℝ)
    (hδ : 0 ≤ δ) (hf : LocallyIntegrable f volume) (hk : Continuous k)
    (hK : HasCompactSupport k) (hpos : ∀ y, 0 ≤ k y) (hunit : ∫ y, k y=1)
    (hlocal : ∀ y, k y ≠ 0 → |f (x-y)-f x| ≤ δ) :
    |conv f k x-f x| ≤ δ := by
  rw [conv_comm f k,conv_integral]
  have hF := hK.convolutionExists_left mulL hk hf x
  change Integrable (fun y => k y*f (x-y)) at hF
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hK
  have hC := hki.mul_const (f x)
  rw [← show (∫ y, k y*f x)=f x by rw [integral_mul_const,hunit,one_mul], ← integral_sub hF hC]
  calc
    _ ≤ ∫ y, ‖k y*f (x-y)-k y*f x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, δ*k y := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · exact hki.const_mul δ
      · exact Eventually.of_forall fun y => by
          dsimp
          rw [← mul_sub,abs_mul,abs_of_nonneg (hpos y),mul_comm δ]
          by_cases hy : k y=0
          · simp [hy]
          · exact mul_le_mul_of_nonneg_left (hlocal y hy) (hpos y)
    _ = _ := by rw [integral_const_mul,hunit,mul_one]

/-- Every actual differentiated component of the reconstructed metric
has the exact data-error plus reference-bias estimate. In HLL choose
the coordinate lists of lengths 0, 1, 2, 3 and the measured cell error
epsilon from the sample/bin widths. -/
theorem reconstructed_derivative_error (as : List I)
    (read ref k : Point → ℝ) (x : Point) (ε δ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : LocallyIntegrable read volume)
    (hf : ContDiff ℝ ∞ ref) (hF : HasCompactSupport ref)
    (hk : ContDiff ℝ ∞ k) (hK : HasCompactSupport k)
    (hpos : ∀ y, 0 ≤ k y) (hunit : ∫ y, k y=1)
    (hread : ∀ y, |read y-ref y| ≤ ε)
    (hbias : ∀ y, k y ≠ 0 → |iterD as ref (x-y)-iterD as ref x| ≤ δ) :
    |iterPD as (conv read k) x-iterPD as ref x| ≤
      ε*(∫ y, |iterD as k y|)+δ := by
  have hfr : LocallyIntegrable ref volume :=
    (hf.continuous.integrable_of_hasCompactSupport hF).locallyIntegrable
  rw [iterPD_eq_iterD as _ (conv_smooth read k hr hk hK),iterPD_eq_iterD as ref hf,
    iterD_conv_right as read k hr hk hK]
  calc
    |conv read (iterD as k) x-iterD as ref x| ≤
      |conv read (iterD as k) x-conv ref (iterD as k) x|+
        |conv ref (iterD as k) x-iterD as ref x| := by
      rw [show conv read (iterD as k) x-iterD as ref x =
        (conv read (iterD as k) x-conv ref (iterD as k) x)+
          (conv ref (iterD as k) x-iterD as ref x) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add
      · exact conv_data_error _ _ _ _ _ hε hr hfr
          (iterD_smooth as k hk).continuous (iterD_compact as k hK) hread
      · rw [← iterD_conv_right as ref k hfr hk hK,
          iterD_conv_left as ref k ((hk.continuous.integrable_of_hasCompactSupport hK).locallyIntegrable)
            hf hF]
        exact conv_bias _ _ _ _ hδ
          (((iterD_smooth as ref hf).continuous.integrable_of_hasCompactSupport
            (iterD_compact as ref hF)).locallyIntegrable)
          hk.continuous hK hpos hunit hbias


/-- Actual dilation of the mother kernel in four material coordinates. -/
def scale (r c : ℝ) (f : Point → ℝ) : Point → ℝ := fun x => c*f (r⁻¹ • x)
def kernel (r : ℝ) (k : Point → ℝ) : Point → ℝ := scale r ((r⁻¹)^4) k
theorem scale_smooth (r c : ℝ) (f : Point → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scale r c f) := by
  have hinner : ContDiff ℝ ∞ (fun x : Point => r⁻¹ • x) := ContDiff.const_smul r⁻¹ contDiff_id
  exact contDiff_const.mul (hf.comp hinner)
theorem scale_compact (r c : ℝ) (f : Point → ℝ) (hr : r ≠ 0)
    (hf : HasCompactSupport f) : HasCompactSupport (scale r c f) := by
  exact (hf.comp_smul (inv_ne_zero hr)).mul_left
theorem D_scale (r c : ℝ) (a : I) (f : Point → ℝ) (hf : Differentiable ℝ f) :
    D a (scale r c f)=scale r (c*r⁻¹) (D a f) := by
  funext x
  have hinner := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul r⁻¹
  have h := ((hf (r⁻¹ • x)).hasFDerivAt.comp x hinner).const_mul c
  change fderiv ℝ (scale r c f) x (basisVec a) = _
  change HasFDerivAt (scale r c f) _ x at h
  rw [h.fderiv]
  simp [scale, D, mul_assoc]
theorem iterD_scale (as : List I) (r c : ℝ) (f : Point → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    iterD as (scale r c f)=scale r (c*(r⁻¹)^as.length) (iterD as f) := by
  induction as with
  | nil => simp [iterD]
  | cons a as ih =>
      simp only [iterD,ih,List.length_cons]
      rw [D_scale _ _ _ _ ((iterD_smooth as f hf).differentiable (by simp))]
      congr 1
      rw [pow_succ,mul_assoc]
theorem kernel_integral (r : ℝ) (k : Point → ℝ) (hr : 0 < r)
    (hk : ∫ y, k y=1) : ∫ y, kernel r k y=1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Point) k hr.le
  rw [Module.finrank_pi] at h
  change (∫ x, k (r⁻¹ • x)) = r^4 * (∫ x,k x) at h
  unfold kernel scale
  rw [integral_const_mul,h,hk,mul_one,←mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
theorem differentiated_kernel_L1 (as : List I) (r : ℝ) (k : Point → ℝ)
    (hr : 0 < r) (hk : ContDiff ℝ ∞ k) :
    (∫ x, |iterD as (kernel r k) x|) =
      (r⁻¹)^as.length * (∫ x, |iterD as k x|) := by
  unfold kernel
  rw [iterD_scale _ _ _ _ hk]
  simp only [scale,abs_mul]
  simp only [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _)]
  rw [integral_const_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure Point) (fun x => |iterD as k x|) hr.le
  rw [Module.finrank_pi] at h
  change (∫ x, |iterD as k (r⁻¹ • x)|) = r^4 * (∫ x, |iterD as k x|) at h
  rw [h]
  calc
    _ = ((r⁻¹)^4*r^4)*((r⁻¹)^as.length*(∫ x, |iterD as k x|)) := by ring
    _ = _ := by rw [←mul_pow,inv_mul_cancel₀ hr.ne',one_pow,one_mul]
theorem kernel_support_radius (r : ℝ) (k : Point → ℝ) (hr : 0 < r)
    (hunit : ∀ x, k x≠0 → ‖x‖≤1) (x : Point)
    (hx : kernel r k x ≠ 0) : ‖x‖≤r := by
  have hk : k (r⁻¹ • x)≠0 := fun hz => hx (by simp [kernel,scale,hz])
  have h := hunit _ hk
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at h
  calc ‖x‖ = r*(r⁻¹*‖x‖) := by rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    _ ≤ r*1 := mul_le_mul_of_nonneg_left h hr.le
    _ = r := mul_one _

/-- Chronological cell sampling introduces exactly its actual bin width
and spatial/temporal sampling error, not an assumed mollifier bound. -/
theorem cell_data_error (sample : Point → Point) (read ref : Point → ℝ)
    (η ε L : ℝ) (hη : 0≤η) (hε : 0≤ε) (hL : 0≤L)
    (hs : ∀ x, ‖sample x-x‖≤η)
    (hbin : ∀ x, |read x-ref (sample x)|≤ε)
    (hLip : ∀ x y, |ref y-ref x|≤L*‖y-x‖) :
    ∀ x, |read x-ref x|≤ε+L*η := by
  intro x
  calc
    _ ≤ |read x-ref (sample x)|+|ref (sample x)-ref x| := by
      rw [show read x-ref x=(read x-ref (sample x))+(ref (sample x)-ref x) by ring]
      exact abs_add_le _ _
    _ ≤ _ := add_le_add (hbin x) ((hLip x (sample x)).trans
      (mul_le_mul_of_nonneg_left (hs x) hL))

theorem scaled_reconstruction_error (as : List I)
    (read ref k : Point → ℝ) (x : Point) (ε L r : ℝ)
    (hε : 0≤ε) (hL : 0≤L) (hr : 0<r)
    (hread : LocallyIntegrable read volume)
    (hf : ContDiff ℝ ∞ ref) (hF : HasCompactSupport ref)
    (hk : ContDiff ℝ ∞ k) (hK : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y, k y=1)
    (hsupport : ∀ y, k y≠0 → ‖y‖≤1)
    (hdata : ∀ y, |read y-ref y|≤ε)
    (hderiv : ∀ y, ‖fderiv ℝ (iterD as ref) y‖ ≤ L) :
    |iterPD as (conv read (kernel r k)) x-iterPD as ref x| ≤
      ε*(r⁻¹)^as.length*(∫ y, |iterD as k y|)+L*r := by
  have hks := scale_smooth r ((r⁻¹)^4) k hk
  have hkcs := scale_compact r ((r⁻¹)^4) k hr.ne' hK
  have hkspos : ∀ y, 0≤kernel r k y := by
    intro y; unfold kernel scale; exact mul_nonneg (by positivity) (hpos _)
  have hbias : ∀ y, kernel r k y≠0 →
      |iterD as ref (x-y)-iterD as ref x|≤L*r := by
    intro y hy
    have hd := (iterD_smooth as ref hf).differentiable (by simp)
    have hm := (convex_univ : Convex ℝ (Set.univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hderiv z) (Set.mem_univ x) (Set.mem_univ (x-y))
    rw [Real.norm_eq_abs,sub_sub_cancel_left,norm_neg] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (kernel_support_radius _ _ hr hsupport _ hy) hL)
  have h := reconstructed_derivative_error as read ref (kernel r k) x ε (L*r)
      hε (mul_nonneg hL hr.le) hread hf hF hks hkcs hkspos
      (kernel_integral _ _ hr hunit) hdata hbias
  rw [differentiated_kernel_L1 as r k hr hk,←mul_assoc] at h
  exact h


/-- Exact C³ reconstruction rate in the actual HLL spacetime scaling:
physical sample/bin error ≤ O(h⁸), smoothing radius h²,
therefore all order≤3 partials have error ≤ O(h²). -/
theorem HLL_reconstructed_rate (as : List I) (h C K L : ℝ)
    (read ref k : Point → ℝ) (x : Point)
    (hh : 0<h) (hh1 : h≤1) (hC : 0≤C) (hK : 0≤K) (hL : 0≤L)
    (hr : LocallyIntegrable read volume)
    (hf : ContDiff ℝ ∞ ref) (hF : HasCompactSupport ref)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y, k y=1)
    (hsupport : ∀ y, k y≠0 → ‖y‖≤1)
    (hdata : ∀ y, |read y-ref y|≤C*h^8)
    (hderiv : ∀ y, ‖fderiv ℝ (iterD as ref) y‖ ≤ L)
    (hkL1 : (∫ y, |iterD as k y|)≤K) (hord : as.length≤3) :
    |iterPD as (conv read (kernel (h^2) k)) x-iterPD as ref x| ≤ (C*K+L)*h^2 := by
  have hr2 : 0<h^2 := by positivity
  have hr21 : h^2≤1 := by nlinarith
  have hinv : 1≤(h^2)⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr2).2 (by simpa using hr21)
  have hp := pow_le_pow_right₀ hinv hord
  have ha : 0≤C*h^8 := by positivity
  have hb : 0≤ ∫ y, |iterD as k y| := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ (C*h^8)*(h^2)⁻¹^as.length*(∫ y,|iterD as k y|)+L*h^2 :=
      scaled_reconstruction_error as read ref k x _ L _ ha hL hr2 hr hf hF
        hk hkc hpos hunit hsupport hdata hderiv
    _ ≤ (C*h^8)*(h^2)⁻¹^3*K+L*h^2 := by
      apply add_le_add_left
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp ha) hkL1 hb (by positivity)
    _ = _ := by field_simp [hh.ne'] <;> ring

def reconstructMetric (read : Point → Mat) (k : Point → ℝ) (h : ℝ) : Point→Mat :=
  fun x i j => conv (fun y => read y i j) (kernel (h^2) k) x

/-- A successful physical bin record, once decoded by its actual regular
metric inverse, produces the metric-jet hypothesis used by the full
4D Einstein and Weyl theorems. Inverse slots are established separately
by the proved inverse-field estimate. -/
theorem HLL_measured_metric_jet (read ref invRead invRef : Point → Mat)
    (k : Point → ℝ) (h C K L : ℝ) (x : Point)
    (hh : 0<h) (hh1 : h≤1) (hC : 0≤C) (hK : 0≤K) (hL : 0≤L)
    (hr : ∀ i j, LocallyIntegrable (fun y => read y i j) volume)
    (hf : ∀ i j, ContDiff ℝ ∞ (fun y => ref y i j))
    (hF : ∀ i j, HasCompactSupport (fun y => ref y i j))
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y, k y=1)
    (hsupport : ∀ y, k y≠0 → ‖y‖≤1)
    (hdata : ∀ y i j, |read y i j-ref y i j|≤C*h^8)
    (hderiv : ∀ as : List I, as.length≤3 →
      ∀ i j y, ‖fderiv ℝ (iterD as (fun z => ref z i j)) y‖≤L)
    (hkL1 : ∀ as : List I, as.length≤3 → (∫ y, |iterD as k y|)≤K) :
    nonInverseClose (fieldJet (reconstructMetric read k h) invRead x)
      (fieldJet ref invRef x) ((C*K+L)*h^2) := by
  have hall (as : List I) (ha : as.length≤3) (i j : I) :=
    HLL_reconstructed_rate as h C K L (fun y => read y i j) (fun y => ref y i j)
      k x hh hh1 hC hK hL (hr i j) (hf i j) (hF i j) hk hkc hpos hunit
        hsupport (fun y => hdata y i j) (hderiv as ha i j) (hkL1 as ha) ha
  intro s
  cases s with
  | inverse i j => trivial
  | metric i j => exact hall [] (by decide) i j
  | first a i j => exact hall [a] (by simp) i j
  | second a b i j => exact hall [a,b] (by simp) i j

#print axioms HLL_reconstructed_rate
#print axioms HLL_measured_metric_jet

#print axioms differentiated_kernel_L1
#print axioms scaled_reconstruction_error
#print axioms cell_data_error

#print axioms actual_pd_eq_D
#print axioms iterD_conv_right
#print axioms conv_data_error
#print axioms conv_bias
#print axioms reconstructed_derivative_error
end
end LQG.Geometry.FourDimensionalMetricJet
