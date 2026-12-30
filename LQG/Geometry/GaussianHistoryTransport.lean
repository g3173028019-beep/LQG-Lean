import LQG.Geometry.FourDimensionalEinsteinHistory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

/-! The actual Gaussian material-current transport law used in
hll-actual-gaussian-current-weyl-regge, with independent initial energy and
current, and its error transfer to the genuine four-dimensional tensor.
No late Einstein equation defines the measured stress. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open MeasureTheory
noncomputable section

def sumSp (f : I → ℝ) : ℝ := f 1+f 2+f 3
def atTime (t : ℝ) (x : Point) : Point := fun i => if i=0 then t else x i
abbrev Current := Point → I → ℝ
def launch (J : Current) (x : Point) (i : I) : ℝ := J (atTime 0 x) i

/-- The current is held at the measured launch slice; the inverse
spatial metric is the actual evolving metric. -/
def CurrentRegular (J : Current) (x : Point) : Prop :=
  ∀ (i j : I), HasDerivAt (fun t => launch J (line x i t) j)
    (pd (fun y => launch J y j) i x) 0

noncomputable def divergence (mi : Point → Mat) (J : Current) (x : Point) : ℝ :=
  sumSp (fun i => sumSp (fun j => pd (fun y => mi y i j * launch J y j) i x))

theorem flux_product_rule (m mi : Point → Mat) (J : Current) (x : Point)
    (hr : FieldRegular m mi x) (hj : CurrentRegular J x) (i j : I) :
    pd (fun y => mi y i j * launch J y j) i x =
      pd (fun y => mi y i j) i x * launch J x j +
        mi x i j * pd (fun y => launch J y j) i x := by
  have h := (hr.inv i i j).mul (hj i j)
  unfold pd
  rw [← show ((fun t => mi (line x i t) i j) * (fun t => launch J (line x i t) j)) =
    (fun t => mi (line x i t) i j * launch J (line x i t) j) by funext t; rfl]
  simpa only [pd, line_zero] using h.deriv

theorem actual_inverse_jet_deriv (m mi : Point → Mat) (x : Point)
    (hi : inverseField m mi) (hr : FieldRegular m mi x) (a i j : I) :
    pd (fun y => mi y i j) a x = eval (fieldJet m mi x) (invDerivative a i j) := by
  rw [inverse_field_deriv m mi x a hi (hr.metric a) (hr.inv a), invDerivative_eval]
  rfl

theorem abs_sumSp (f : I → ℝ) : |sumSp f| ≤ sumSp (fun i => |f i|) := by
  unfold sumSp
  linarith [abs_add_le (f 1) (f 2), abs_add_le (f 1+f 2) (f 3)]

theorem sumSp_mono (f g : I → ℝ) (h : ∀ i, f i ≤ g i) :
    sumSp f ≤ sumSp g := by
  unfold sumSp
  linarith [h 1,h 2,h 3]

theorem abs_sumSp_diff (f g : I → I → ℝ) :
    |sumSp (fun i => sumSp (f i))-sumSp (fun i => sumSp (g i))| ≤
      sumSp (fun i => sumSp (fun j => |f i j-g i j|)) := by
  rw [show sumSp (fun i => sumSp (f i))-sumSp (fun i => sumSp (g i)) =
    sumSp (fun i => sumSp (fun j => f i j-g i j)) by unfold sumSp; ring]
  exact (abs_sumSp _).trans (sumSp_mono _ _ (fun i => abs_sumSp _))

theorem product_error (a b c d ea eb B C : ℝ) (hea : 0 ≤ ea) (hC : 0 ≤ C)
    (ha : |a-c| ≤ ea) (hb : |b-d| ≤ eb)
    (hB : |b| ≤ B) (hc : |c| ≤ C) :
    |a*b-c*d| ≤ ea*B+C*eb := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  calc
    |(a-c)*b+c*(b-d)| ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul ha hB (abs_nonneg _) hea)
        (mul_le_mul hc hb (abs_nonneg _) hC)

def divError (B C e η : ℝ) : ℝ :=
  let E := max e (16*B*B*e)
  sumSp (fun i => sumSp (fun j =>
    lipschitz B (invDerivative i i j)*E*C +
      bound B (invDerivative i i j)*η + E*C+B*η))

/-- The material-current divergence is not postulated to converge:
differentiate the actual product and use the proved inverse metric jet. -/
theorem divergence_stability (m mi q qi : Point → Mat) (J L : Current) (x : Point)
    (B C e η : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (he : 0 ≤ e) (hη : 0 ≤ η)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hmr : FieldRegular m mi x) (hqr : FieldRegular q qi x)
    (hj : CurrentRegular J x) (hl : CurrentRegular L x)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet q qi x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e)
    (hJ : ∀ j, |launch J x j| ≤ C)
    (hdJ : ∀ i j, |pd (fun y => launch J y j) i x| ≤ C)
    (hJL : ∀ j, |launch J x j-launch L x j| ≤ η)
    (hdJL : ∀ i j, |pd (fun y => launch J y j) i x-
      pd (fun y => launch L y j) i x| ≤ η) :
    |divergence mi J x-divergence qi L x| ≤ divError B C e η := by
  let E := max e (16*B*B*e)
  have hE : 0 ≤ E := he.trans (le_max_left _ _)
  have hjet := completed_jet_error m mi q qi x B e hB he hm hq hx hy h
  unfold divergence
  apply (abs_sumSp_diff _ _).trans
  unfold divError
  apply sumSp_mono
  intro i
  apply sumSp_mono
  intro j
  rw [flux_product_rule m mi J x hmr hj i j, flux_product_rule q qi L x hqr hl i j]
  have hdI : |pd (fun y => mi y i j) i x-pd (fun y => qi y i j) i x| ≤
      lipschitz B (invDerivative i i j)*E := by
    rw [actual_inverse_jet_deriv m mi x hm hmr, actual_inverse_jet_deriv q qi x hq hqr]
    exact eval_lipschitz B E hB hE _ _ hx hy hjet _
  have hqb : |pd (fun y => qi y i j) i x| ≤ bound B (invDerivative i i j) := by
    rw [actual_inverse_jet_deriv q qi x hq hqr]
    exact eval_bound B hB _ hy _
  calc
    _ ≤ |pd (fun y => mi y i j) i x*launch J x j-
        pd (fun y => qi y i j) i x*launch L x j| +
       |mi x i j*pd (fun y => launch J y j) i x-
         qi x i j*pd (fun y => launch L y j) i x| := by
      rw [show pd (fun y => mi y i j) i x * launch J x j +
          mi x i j * pd (fun y => launch J y j) i x -
          (pd (fun y => qi y i j) i x*launch L x j +
          qi x i j*pd (fun y => launch L y j) i x) =
          (pd (fun y => mi y i j) i x*launch J x j-
           pd (fun y => qi y i j) i x*launch L x j) +
          (mi x i j*pd (fun y => launch J y j) i x-
           qi x i j*pd (fun y => launch L y j) i x) by ring]
      exact abs_add_le _ _
    _ ≤ (lipschitz B (invDerivative i i j)*E*C +
        bound B (invDerivative i i j)*η)+(E*C+B*η) :=
      add_le_add
        (product_error _ _ _ _ _ _ C _
          (mul_nonneg (lipschitz_nonneg B hB _) hE)
          (bound_nonneg B hB _) hdI (hJL j) (hJ j) hqb)
        (product_error _ _ _ _ E η C B hE hB
          (hjet (.inverse i j)) (hdJL i j) (hdJ i j) (hy (.inverse i j)))
    _ = _ := by ring

/-- Exact physically independent time integration of the launch
density and the measured evolving current flux. -/
noncomputable def transported (mi : Point → Mat) (J : Current)
    (e0 : Point → ℝ) (x : Point) (t : ℝ) : ℝ :=
  e0 (atTime 0 x) - ∫ s in 0..t, divergence mi J (atTime s x)

theorem transported_error (mi qi : Point → Mat) (J L : Current)
    (e0 f0 : Point → ℝ) (x : Point) (t η D : ℝ)
    (ht : 0 ≤ t)
    (h0 : |e0 (atTime 0 x)-f0 (atTime 0 x)| ≤ η)
    (hI : IntervalIntegrable (fun s => divergence mi J (atTime s x)) volume 0 t)
    (hK : IntervalIntegrable (fun s => divergence qi L (atTime s x)) volume 0 t)
    (hD : ∀ s ∈ Set.Icc 0 t,
      |divergence mi J (atTime s x)-divergence qi L (atTime s x)| ≤ D) :
    |transported mi J e0 x t-transported qi L f0 x t| ≤ η+D*t := by
  have hInt : |∫ s in 0..t, divergence mi J (atTime s x)-
          divergence qi L (atTime s x)| ≤ D*t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := D)
      (f := fun s => divergence mi J (atTime s x)-divergence qi L (atTime s x))
      (fun s hs => by
        rw [Set.uIoc_of_le ht] at hs
        simpa only [Real.norm_eq_abs] using hD s ⟨hs.1.le,hs.2⟩)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using h
  rw [intervalIntegral.integral_sub hI hK] at hInt
  unfold transported
  rw [show e0 (atTime 0 x) - (∫ s in 0..t, divergence mi J (atTime s x)) -
      (f0 (atTime 0 x) - (∫ s in 0..t, divergence qi L (atTime s x))) =
      (e0 (atTime 0 x)-f0 (atTime 0 x))-
       ((∫ s in 0..t, divergence mi J (atTime s x))-
        (∫ s in 0..t, divergence qi L (atTime s x))) by ring]
  exact (abs_sub _ _).trans (add_le_add h0 hInt)

/-- Spatial determinant built from the true metric entries, excluding time. -/
def spatialDetExpr : Expr :=
  g 1 1*(g 2 2*g 3 3-g 2 3*g 3 2) -
  g 1 2*(g 2 1*g 3 3-g 2 3*g 3 1) +
  g 1 3*(g 2 1*g 3 2-g 2 2*g 3 1)

noncomputable def spatialDet (m : Point → Mat) (x : Point) : ℝ :=
  m x 1 1*(m x 2 2*m x 3 3-m x 2 3*m x 3 2) -
  m x 1 2*(m x 2 1*m x 3 3-m x 2 3*m x 3 1) +
  m x 1 3*(m x 2 1*m x 3 2-m x 2 2*m x 3 1)

theorem det_eval (m mi : Point → Mat) (x : Point) :
    eval (fieldJet m mi x) spatialDetExpr = spatialDet m x := by rfl

noncomputable def properDensity (m : Point → Mat) (x : Point) : ℝ :=
  Real.sqrt (spatialDet m x)

theorem sqrt_error (a b r d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hsa : r ≤ Real.sqrt a) (hsb : r ≤ Real.sqrt b)
    (h : |a-b| ≤ d) : |Real.sqrt a-Real.sqrt b| ≤ d/(2*r) := by
  have hsum : 0 ≤ Real.sqrt a+Real.sqrt b := by positivity
  have hfactor : |Real.sqrt a-Real.sqrt b| * (Real.sqrt a+Real.sqrt b)=|a-b| := by
    rw [← abs_of_nonneg hsum, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  apply (le_div_iff₀ (by positivity : 0 < 2*r)).2
  calc
    _ ≤ |Real.sqrt a-Real.sqrt b| * (Real.sqrt a+Real.sqrt b) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = _ := hfactor
    _ ≤ d := h

/-- The volume density used by the stress is derived from the actual
spatial metric, and its error is paid by the established metric jet. -/
theorem density_error (m mi q qi : Point → Mat) (x : Point) (B e r : ℝ)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hr : 0 < r)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet q qi x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e)
    (hdetm : 0 ≤ spatialDet m x) (hdetq : 0 ≤ spatialDet q x)
    (hvm : r ≤ properDensity m x) (hvq : r ≤ properDensity q x) :
    |properDensity m x-properDensity q x| ≤
      (lipschitz B spatialDetExpr*max e (16*B*B*e))/(2*r) := by
  apply sqrt_error _ _ r _ hdetm hdetq hr hvm hvq
  rw [← det_eval m mi x, ← det_eval q qi x]
  exact eval_lipschitz B _ hB (he.trans (le_max_left _ _)) _ _ hx hy
    (completed_jet_error m mi q qi x B e hB he hm hq hx hy h) _

/-- Covariant stress of the original synchronous Gaussian material
model: negative momentum in mixed positions, zero spatial stresses. -/
noncomputable def gaussianStress (m mi : Point → Mat)
    (J : Current) (e0 : Point → ℝ) (x : Point) : Mat :=
  fun i j =>
    if i=0 then
      if j=0 then transported mi J e0 x (x 0)/properDensity m x
      else -launch J x j/properDensity m x
    else if j=0 then -launch J x i/properDensity m x else 0

theorem quotient_error (a b v w d D M r : ℝ)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hr : 0 < r) (hv : r ≤ v) (hw : r ≤ w)
    (ha : |a-b| ≤ d) (hb : |b| ≤ M) (hwv : |v-w| ≤ D) :
    |a/v-b/w| ≤ d/r+M*(D/(r*r)) := by
  have hvp : 0 < v := hr.trans_le hv
  have hwp : 0 < w := hr.trans_le hw
  have hvw : r*r ≤ v*w := mul_le_mul hv hw hr.le hvp.le
  have hInv : |1/v-1/w| ≤ D/(r*r) := by
    rw [show 1/v-1/w=(w-v)/(v*w) by field_simp <;> ring,
      abs_div, abs_of_pos (mul_pos hvp hwp), abs_sub_comm]
    exact (div_le_div_of_nonneg_right hwv (mul_nonneg hvp.le hwp.le)).trans
      (div_le_div_of_nonneg_left hD (mul_pos hr hr) hvw)
  have hvInv : |1/v| ≤ 1/r := by
    rw [abs_of_pos (one_div_pos.mpr hvp)]
    exact one_div_le_one_div_of_le hr hv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  simp only [← one_div]
  exact (product_error a (1/v) b (1/w) d (D/(r*r)) (1/r) M
    hd ((abs_nonneg b).trans hb) ha hInv hvInv hb).trans_eq (by ring)

/-- Full covariant stress reconstruction: initial data are propagated
independently, and the zero spatial stress is exact rather than fitted. -/
theorem gaussian_stress_error (m mi q qi : Point → Mat) (J L : Current)
    (e0 f0 : Point → ℝ) (x : Point) (de dj dv M C r : ℝ)
    (hde : 0 ≤ de) (hdj : 0 ≤ dj) (hdv : 0 ≤ dv) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hr : 0 < r) (hvm : r ≤ properDensity m x) (hvq : r ≤ properDensity q x)
    (hvol : |properDensity m x-properDensity q x| ≤ dv)
    (he : |transported mi J e0 x (x 0)-transported qi L f0 x (x 0)| ≤ de)
    (hE : |transported qi L f0 x (x 0)| ≤ M)
    (hJ : ∀ j, |launch J x j-launch L x j| ≤ dj)
    (hL : ∀ j, |launch L x j| ≤ C) (i j : I) :
    |gaussianStress m mi J e0 x i j-gaussianStress q qi L f0 x i j| ≤
      max (de/r+M*(dv/(r*r))) (dj/r+C*(dv/(r*r))) := by
  by_cases hi : i=0 <;> by_cases hj : j=0
  · simp only [gaussianStress, hi, hj, ↓reduceIte]
    exact (quotient_error _ _ _ _ de dv M r hde hdv hr hvm hvq he hE hvol).trans
      (le_max_left _ _)
  · simp only [gaussianStress, hi, hj, ↓reduceIte, neg_div, neg_sub_neg, abs_sub_comm]
    exact (quotient_error _ _ _ _ dj dv C r hdj hdv hr hvm hvq (hJ j) (hL j) hvol).trans
      (le_max_right _ _)
  · simp only [gaussianStress, hi, hj, ↓reduceIte, neg_div, neg_sub_neg, abs_sub_comm]
    exact (quotient_error _ _ _ _ dj dv C r hdj hdv hr hvm hvq (hJ i) (hL i) hvol).trans
      (le_max_right _ _)
  · simp only [gaussianStress, hi, hj, ↓reduceIte, sub_self, abs_zero]
    exact (by positivity : 0 ≤ de/r+M*(dv/(r*r))).trans (le_max_left _ _)

/-- The actual measured C³ mollifier estimate of the prior chronological
history uses radius h² and bins plus sampling width at most 2h⁸.
This real inequality supplies the needed C² slot accuracy. -/
theorem mollifier_budget (h C δ : ℝ) (hh : 0 < h) (hC : 0 ≤ C)
    (hδ : δ ≤ 2*h^8) :
    C*(h^2+δ/(h^2)^3) ≤ 3*C*h^2 := by
  have hd : δ/(h^2)^3 ≤ 2*h^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (h^2)^3)).2
    calc
      δ ≤ 2*h^8 := hδ
      _ = 2*h^2*(h^2)^3 := by ring
  calc
    _ ≤ C*(h^2+2*h^2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hC
    _ = _ := by ring

theorem mollifier_jet_error (x y : Jet) (h C δ : ℝ) (hh : 0 < h) (hC : 0 ≤ C)
    (hδ : δ ≤ 2*h^8)
    (hMeasured : nonInverseClose x y (C*(h^2+δ/(h^2)^3))) :
    nonInverseClose x y (3*C*h^2) := by
  intro s
  cases s with
  | inverse i j => trivial
  | metric i j => exact (hMeasured (.metric i j)).trans (mollifier_budget h C δ hh hC hδ)
  | first a i j => exact (hMeasured (.first a i j)).trans (mollifier_budget h C δ hh hC hδ)
  | second a b i j => exact (hMeasured (.second a b i j)).trans (mollifier_budget h C δ hh hC hδ)


theorem atTime_self (x : Point) : atTime (x 0) x = x := by
  funext i
  by_cases h : i=0
  · subst i
    simp [atTime]
  · simp [atTime,h]

def densityError (B e r : ℝ) : ℝ :=
  lipschitz B spatialDetExpr*max e (16*B*B*e)/(2*r)

def massError (B C e η η0 t : ℝ) : ℝ :=
  η0+divError B C e η*t

def stressError (B C e η η0 t M r : ℝ) : ℝ :=
  max (massError B C e η η0 t/r+M*(densityError B e r/(r*r)))
    (η/r+C*(densityError B e r/(r*r)))

/-- Full model-specific measured Einstein residual, on the Gaussian current
history. Every stress bound here is derived from launch density/current,
the evolving metric, and their error bounds. The only Einstein equation
hypothesis concerns the independently constructed reference history. -/
theorem gaussian_history_residual
    (m mi q qi : Point → Mat) (J L : Current) (e0 f0 : Point → ℝ) (x : Point)
    (κ B C e η η0 M r : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (he : 0 ≤ e) (hη : 0 ≤ η) (hη0 : 0 ≤ η0)
    (hM : 0 ≤ M) (hr : 0 < r) (ht : 0 ≤ x 0)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hmr : ∀ s ∈ Set.Icc 0 (x 0), FieldRegular m mi (atTime s x))
    (hqr : ∀ s ∈ Set.Icc 0 (x 0), FieldRegular q qi (atTime s x))
    (hj : ∀ s ∈ Set.Icc 0 (x 0), CurrentRegular J (atTime s x))
    (hl : ∀ s ∈ Set.Icc 0 (x 0), CurrentRegular L (atTime s x))
    (hx : ∀ s ∈ Set.Icc 0 (x 0), ∀ p, |fieldJet m mi (atTime s x) p| ≤ B)
    (hy : ∀ s ∈ Set.Icc 0 (x 0), ∀ p, |fieldJet q qi (atTime s x) p| ≤ B)
    (h : ∀ s ∈ Set.Icc 0 (x 0),
      nonInverseClose (fieldJet m mi (atTime s x)) (fieldJet q qi (atTime s x)) e)
    (hJ : ∀ s ∈ Set.Icc 0 (x 0), ∀ j, |launch J (atTime s x) j| ≤ C)
    (hdJ : ∀ s ∈ Set.Icc 0 (x 0), ∀ i j,
      |pd (fun y => launch J y j) i (atTime s x)| ≤ C)
    (hJL : ∀ s ∈ Set.Icc 0 (x 0), ∀ j,
      |launch J (atTime s x) j-launch L (atTime s x) j| ≤ η)
    (hdJL : ∀ s ∈ Set.Icc 0 (x 0), ∀ i j,
      |pd (fun y => launch J y j) i (atTime s x)-
        pd (fun y => launch L y j) i (atTime s x)| ≤ η)
    (h0 : |e0 (atTime 0 x)-f0 (atTime 0 x)| ≤ η0)
    (hI : IntervalIntegrable (fun s => divergence mi J (atTime s x)) volume 0 (x 0))
    (hK : IntervalIntegrable (fun s => divergence qi L (atTime s x)) volume 0 (x 0))
    (hdetm : 0 ≤ spatialDet m x) (hdetq : 0 ≤ spatialDet q x)
    (hvm : r ≤ properDensity m x) (hvq : r ≤ properDensity q x)
    (hE : |transported qi L f0 x (x 0)| ≤ M)
    (hL : ∀ j, |launch L x j| ≤ C)
    (hEinstein : ∀ i j, geometricEinstein q qi x i j=
      κ*gaussianStress q qi L f0 x i j) (i j : I) :
    |einsteinResidual m mi (gaussianStress m mi J e0) κ x i j| ≤
      lipschitz B (einstein i j)*max e (16*B*B*e) +
      |κ| * stressError B C e η η0 (x 0) M r := by
  have hlast : x 0 ∈ Set.Icc 0 (x 0) := ⟨ht,le_rfl⟩
  have hmx : FieldRegular m mi x := by simpa only [atTime_self] using hmr (x 0) hlast
  have hqx : FieldRegular q qi x := by simpa only [atTime_self] using hqr (x 0) hlast
  have hxx : ∀ p, |fieldJet m mi x p| ≤ B := by
    simpa only [atTime_self] using hx (x 0) hlast
  have hyx : ∀ p, |fieldJet q qi x p| ≤ B := by
    simpa only [atTime_self] using hy (x 0) hlast
  have hclose : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e := by
    simpa only [atTime_self] using h (x 0) hlast
  have hcJ : ∀ j, |launch J x j-launch L x j| ≤ η := by
    simpa only [atTime_self] using hJL (x 0) hlast
  have hD : ∀ s ∈ Set.Icc 0 (x 0),
      |divergence mi J (atTime s x)-divergence qi L (atTime s x)| ≤ divError B C e η := by
    intro s hs
    exact divergence_stability m mi q qi J L (atTime s x) B C e η hB hC he hη
      hm hq (hmr s hs) (hqr s hs) (hj s hs) (hl s hs)
      (hx s hs) (hy s hs) (h s hs) (hJ s hs) (hdJ s hs) (hJL s hs) (hdJL s hs)
  have hDensity : |properDensity m x-properDensity q x| ≤ densityError B e r :=
    density_error m mi q qi x B e r hB he hr hm hq hxx hyx hclose hdetm hdetq hvm hvq
  have hMass : |transported mi J e0 x (x 0)-transported qi L f0 x (x 0)| ≤ massError B C e η η0 (x 0) :=
    transported_error mi qi J L e0 f0 x (x 0) η0 (divError B C e η) ht h0 hI hK hD
  have hStress : ∀ a b, |gaussianStress m mi J e0 x a b-gaussianStress q qi L f0 x a b| ≤
      stressError B C e η η0 (x 0) M r := by
    intro a b
    exact gaussian_stress_error m mi q qi J L e0 f0 x
      (massError B C e η η0 (x 0)) η (densityError B e r) M C r
      ((abs_nonneg _).trans hMass) hη ((abs_nonneg _).trans hDensity) hM hC hr hvm hvq
      hDensity hMass hE hcJ hL a b
  exact measured_residual_bound m mi (gaussianStress m mi J e0) q qi
    (gaussianStress q qi L f0) x κ B e (stressError B C e η η0 (x 0) M r)
    hB he ((abs_nonneg _).trans (hStress 0 0)) hm hq hmx hqx hxx hyx hclose hEinstein hStress i j

#print axioms gaussian_history_residual

#print axioms divergence_stability
#print axioms transported_error
#print axioms density_error
#print axioms gaussian_stress_error
#print axioms mollifier_jet_error
end
end LQG.Geometry.FourDimensionalMetricJet
