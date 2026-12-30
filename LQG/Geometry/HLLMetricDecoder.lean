import LQG.Geometry.HLLMetricMollification
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual HLL spatial Gram decoder, M=(det q)q⁻¹,
q=√det(M) M⁻¹, with proved stability under regular spectral-bin errors. -/
namespace LQG.Geometry.HLLMetricDecoder
open Matrix Finset MeasureTheory
open scoped ContDiff
noncomputable section
abbrev SMat := Matrix (Fin 3) (Fin 3) ℝ
def gramOfMetric (q : SMat) : SMat := q.det • q⁻¹
def decode (M : SMat) : SMat := Real.sqrt M.det • M⁻¹

theorem gram_det (q : SMat) (hq : 0<q.det) : (gramOfMetric q).det=q.det^2 := by
  have hu : IsUnit q.det := isUnit_iff_ne_zero.mpr hq.ne'
  have h := q.det_nonsing_inv_mul_det hu
  unfold gramOfMetric
  rw [Matrix.det_smul]
  change q.det^3*q⁻¹.det=q.det^2
  calc
    _ = q.det^2*(q⁻¹.det*q.det) := by ring
    _ = _ := by rw [h,mul_one]

theorem decoded_gram (q : SMat) (hq : 0<q.det) : decode (gramOfMetric q)=q := by
  have hu : IsUnit q.det := isUnit_iff_ne_zero.mpr hq.ne'
  have hM : IsUnit (gramOfMetric q).det := by
    rw [gram_det q hq]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hq.ne')
  have hm : gramOfMetric q*q = q.det • (1:SMat) := by
    unfold gramOfMetric
    rw [Matrix.smul_mul,Matrix.nonsing_inv_mul q hu]
  have hh := congrArg (fun M : SMat => (gramOfMetric q)⁻¹*M) hm
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hM,one_mul,Matrix.mul_smul,mul_one] at hh
  unfold decode
  rw [gram_det q hq,Real.sqrt_sq hq.le]
  exact hh.symm

theorem triple_error (a b c x y z B e : ℝ) (hB : 0≤B) (he : 0≤e)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B)
    (hx : |x|≤B) (hy : |y|≤B) (hz : |z|≤B)
    (hax : |a-x|≤e) (hby : |b-y|≤e) (hcz : |c-z|≤e) :
    |a*b*c-x*y*z|≤3*B^2*e := by
  have h₁ : |(a-x)*b*c|≤e*B*B := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hax hb (abs_nonneg _) he) hc (abs_nonneg _) (by positivity)
  have h₂ : |x*(b-y)*c|≤B*e*B := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hx hby (abs_nonneg _) hB) hc (abs_nonneg _) (by positivity)
  have h₃ : |x*y*(c-z)|≤B*B*e := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hB) hcz (abs_nonneg _) (by positivity)
  rw [show a*b*c-x*y*z=(a-x)*b*c+x*(b-y)*c+x*y*(c-z) by ring]
  linarith [abs_add_le ((a-x)*b*c+x*(b-y)*c) (x*y*(c-z)),
    abs_add_le ((a-x)*b*c) (x*(b-y)*c)]

theorem determinant_error (A C : SMat) (B e : ℝ) (hB : 0≤B) (he : 0≤e)
    (hA : ∀ i j, |A i j|≤B) (hC : ∀ i j, |C i j|≤B)
    (hAC : ∀ i j, |A i j-C i j|≤e) :
    |A.det-C.det|≤18*B^2*e := by
  have h (i j k : Fin 3) :
      |A 0 i*A 1 j*A 2 k-C 0 i*C 1 j*C 2 k|≤3*B^2*e :=
    triple_error _ _ _ _ _ _ _ _ hB he (hA _ _) (hA _ _) (hA _ _)
      (hC _ _) (hC _ _) (hC _ _) (hAC _ _) (hAC _ _) (hAC _ _)
  have h1 := abs_le.mp (h 0 1 2)
  have h2 := abs_le.mp (h 0 2 1)
  have h3 := abs_le.mp (h 1 0 2)
  have h4 := abs_le.mp (h 1 2 0)
  have h5 := abs_le.mp (h 2 0 1)
  have h6 := abs_le.mp (h 2 1 0)
  rw [Matrix.det_fin_three,Matrix.det_fin_three,abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]

theorem mat_mul_bound (A D : SMat) (b c : ℝ) (hb : 0≤b)
    (hA : ∀ i j, |A i j|≤b) (hD : ∀ i j, |D i j|≤c) (i j : Fin 3) :
    |(A*D) i j|≤3*b*c := by
  have h (k : Fin 3) : |A i k*D k j|≤b*c := by
    rw [abs_mul]; exact mul_le_mul (hA _ _) (hD _ _) (abs_nonneg _) hb
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  linarith [abs_add_le (A i 0*D 0 j+A i 1*D 1 j) (A i 2*D 2 j),
    abs_add_le (A i 0*D 0 j) (A i 1*D 1 j),h 0,h 1,h 2]

theorem actual_inverse_error (A C : SMat) (B e : ℝ) (hB : 0≤B) (he : 0≤e)
    (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hAi : ∀ i j, |A⁻¹ i j|≤B) (hCi : ∀ i j, |C⁻¹ i j|≤B)
    (heAC : ∀ i j, |A i j-C i j|≤e) (i j : Fin 3) :
    |A⁻¹ i j-C⁻¹ i j|≤9*B^2*e := by
  have h : A⁻¹-C⁻¹ = A⁻¹*(C-A)*C⁻¹ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.nonsing_inv_mul A hA,one_mul,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv C hC,mul_one]
  change |(A⁻¹-C⁻¹) i j|≤_
  rw [h]
  have hE (i j : Fin 3) : |(C-A) i j|≤e := by
    change |C i j-A i j|≤e; rw [abs_sub_comm]; exact heAC i j
  have h1 (i j : Fin 3) := mat_mul_bound A⁻¹ (C-A) B e hB hAi hE i j
  calc
    _ ≤ 3*(3*B*e)*B := mat_mul_bound _ _ _ _ (by positivity) h1 hCi i j
    _ = _ := by ring

/-- Uniform bin-to-metric stability of the actual inverse/positive-root
decoder. Inputs are only bounded regular Gram entries and their
positive determinant margin; no metric reconstruction error assumed. -/
theorem decoded_gram_error (A C : SMat) (B e r S : ℝ)
    (hB : 0≤B) (he : 0≤e) (hr : 0<r) (hS : 0≤S)
    (hA : 0≤A.det) (hC : 0≤C.det)
    (hAr : r≤Real.sqrt A.det) (hCr : r≤Real.sqrt C.det)
    (hCs : Real.sqrt C.det≤S)
    (hAb : ∀ i j, |A i j|≤B) (hCb : ∀ i j, |C i j|≤B)
    (hAi : ∀ i j, |A⁻¹ i j|≤B) (hCi : ∀ i j, |C⁻¹ i j|≤B)
    (hAC : ∀ i j, |A i j-C i j|≤e) (i j : Fin 3) :
    |decode A i j-decode C i j|≤(9*B^3/r+9*S*B^2)*e := by
  have hau : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz,Real.sqrt_zero] at hAr
    exact (not_le_of_gt hr) hAr)
  have hcu : IsUnit C.det := isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz,Real.sqrt_zero] at hCr
    exact (not_le_of_gt hr) hCr)
  have hd := LQG.Geometry.FourDimensionalMetricJet.sqrt_error A.det C.det r
    (18*B^2*e) hA hC hr hAr hCr (determinant_error A C B e hB he hAb hCb hAC)
  have hi := actual_inverse_error A C B e hB he hau hcu hAi hCi hAC i j
  change |Real.sqrt A.det*A⁻¹ i j-Real.sqrt C.det*C⁻¹ i j|≤_
  rw [show Real.sqrt A.det*A⁻¹ i j-Real.sqrt C.det*C⁻¹ i j =
    (Real.sqrt A.det-Real.sqrt C.det)*A⁻¹ i j +
     Real.sqrt C.det*(A⁻¹ i j-C⁻¹ i j) by ring]
  calc
    _ ≤ |(Real.sqrt A.det-Real.sqrt C.det)*A⁻¹ i j|+
        |Real.sqrt C.det*(A⁻¹ i j-C⁻¹ i j)| := abs_add_le _ _
    _ ≤ (18*B^2*e/(2*r))*B+S*(9*B^2*e) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (mul_le_mul hd (hAi _ _) (abs_nonneg _) (by positivity))
        (mul_le_mul hCs hi (abs_nonneg _) hS)
    _ = _ := by ring


/-- Matrix-valued successful HLL cell data: actual spacetime metric
entries are decoded from measured spatial Gram bins; lapse and shift
are the original synchronous Gaussian chart, exactly. -/
def synchronous (q : SMat) : LQG.Geometry.FourDimensionalMetricJet.Mat :=
  fun i j => if hi : i.val=0 then if j.val=0 then -1 else 0
    else if hj : j.val=0 then 0 else
      q ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩

theorem decoded_sync_error (A q : SMat) (B e r S : ℝ)
    (hB : 0≤B) (he : 0≤e) (hr : 0<r) (hS : 0≤S)
    (hq : 0<q.det)
    (hA : 0≤A.det)
    (hAr : r≤Real.sqrt A.det) (hCr : r≤Real.sqrt (gramOfMetric q).det)
    (hCs : Real.sqrt (gramOfMetric q).det≤S)
    (hAb : ∀ i j, |A i j|≤B) (hCb : ∀ i j, |gramOfMetric q i j|≤B)
    (hAi : ∀ i j, |A⁻¹ i j|≤B) (hCi : ∀ i j, |(gramOfMetric q)⁻¹ i j|≤B)
    (hAC : ∀ i j, |A i j-gramOfMetric q i j|≤e)
    (i j : LQG.Geometry.FourDimensionalMetricJet.I) :
    |synchronous (decode A) i j-synchronous q i j|≤(9*B^3/r+9*S*B^2)*e := by
  have hC : 0≤(gramOfMetric q).det := by rw [gram_det q hq]; positivity
  have h := decoded_gram_error A (gramOfMetric q) B e r S hB he hr hS
     hA hC hAr hCr hCs hAb hCb hAi hCi hAC
  rw [decoded_gram q hq] at h
  unfold synchronous
  split_ifs <;> try exact h _ _
  all_goals simp; positivity


open LQG.Geometry.FourDimensionalMetricJet

/-- Successful chronological Gram bin field in the finite material
collar. Outside that collar the field is extended by the reference
compact smooth extension, not assigned a new physical observation. -/
def decodedCellField (Ω : Set Point) (read : Point→SMat) (ref : Point→SMat) : Point→SMat :=
  by
  classical
  exact fun x => if x∈Ω then decode (read x) else ref x

/-- Actual decoded cell errors derived from the measured Gram bin
errors and genuine sampling distance. -/
theorem HLL_decoded_cell_error
    (Ω : Set Point) (read ref : Point→SMat) (sample : Point→Point)
    (B r S δ η L : ℝ) (hB : 0≤B) (hr : 0<r) (hS : 0≤S) (hδ : 0≤δ)
    (hη : 0≤η) (hL : 0≤L)
    (hSample : ∀ x∈Ω, ‖sample x-x‖≤η)
    (hLip : ∀ x y i j, |ref y i j-ref x i j|≤L*‖y-x‖)
    (hq : ∀ x∈Ω, 0<(ref (sample x)).det)
    (hA : ∀ x∈Ω, 0≤(read x).det)
    (hAr : ∀ x∈Ω, r≤Real.sqrt (read x).det)
    (hCr : ∀ x∈Ω, r≤Real.sqrt (gramOfMetric (ref (sample x))).det)
    (hCs : ∀ x∈Ω, Real.sqrt (gramOfMetric (ref (sample x))).det≤S)
    (hAb : ∀ x∈Ω, ∀ i j, |read x i j|≤B)
    (hCb : ∀ x∈Ω, ∀ i j, |gramOfMetric (ref (sample x)) i j|≤B)
    (hAi : ∀ x∈Ω, ∀ i j, |(read x)⁻¹ i j|≤B)
    (hCi : ∀ x∈Ω, ∀ i j, |(gramOfMetric (ref (sample x)))⁻¹ i j|≤B)
    (hBin : ∀ x∈Ω, ∀ i j, |read x i j-gramOfMetric (ref (sample x)) i j|≤δ) :
    ∀ x i j, |decodedCellField Ω read ref x i j-ref x i j|≤
      (9*B^3/r+9*S*B^2)*δ+L*η := by
  intro x i j
  classical
  unfold decodedCellField
  split_ifs with hx
  · have hC : 0≤(gramOfMetric (ref (sample x))).det := by
      rw [gram_det _ (hq x hx)]; positivity
    have hd := decoded_gram_error (read x) (gramOfMetric (ref (sample x))) B δ r S
      hB hδ hr hS (hA x hx) hC (hAr x hx) (hCr x hx) (hCs x hx)
      (hAb x hx) (hCb x hx) (hAi x hx) (hCi x hx) (hBin x hx) i j
    rw [decoded_gram _ (hq x hx)] at hd
    rw [show decode (read x) i j-ref x i j =
      (decode (read x) i j-ref (sample x) i j)+(ref (sample x) i j-ref x i j) by ring]
    exact (abs_add_le _ _).trans (add_le_add hd
      ((hLip x (sample x) i j).trans (mul_le_mul_of_nonneg_left (hSample x hx) hL)))
  · simp; positivity

/-- Actual smoothed spatial metric, with the original lapse and shift.
These are not smoothed as compactly supported fictitious time entries. -/
def smoothSpatial (read : Point→SMat) (k : Point→ℝ) (h : ℝ) : Point→SMat :=
  fun x i j => conv (fun y => read y i j) (kernel (h^2) k) x

def synchronousHistory (read : Point→SMat) (k : Point→ℝ) (h : ℝ) : Point→LQG.Geometry.FourDimensionalMetricJet.Mat :=
  fun x => synchronous (smoothSpatial read k h x)

theorem spatial_rate_from_true_gram (as : List I) (Ω : Set Point)
    (read ref : Point→SMat) (k : Point→ℝ) (x : Point) (i j : Fin 3)
    (h D L K Q : ℝ) (hh : 0<h) (hh1 : h≤1) (hD : 0≤D) (hL : 0≤L)
    (hK : 0≤K) (hQ : 0≤Q)
    (hr : LocallyIntegrable (fun y => decodedCellField Ω read ref y i j) volume)
    (hf : ContDiff ℝ ∞ (fun y => ref y i j))
    (hF : HasCompactSupport (fun y => ref y i j))
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y, k y=1)
    (hsup : ∀ y, k y≠0 → ‖y‖≤1)
    (hdata : ∀ y, |decodedCellField Ω read ref y i j-ref y i j|≤(D+L)*h^8)
    (hd : ∀ y, ‖fderiv ℝ (iterD as (fun z => ref z i j)) y‖≤Q)
    (hkL1 : (∫ y, |iterD as k y|)≤K) (hord : as.length≤3) :
    |iterPD as (fun y => smoothSpatial (decodedCellField Ω read ref) k h y i j) x-
      iterPD as (fun y => ref y i j) x|≤((D+L)*K+Q)*h^2 :=
  HLL_reconstructed_rate as h (D+L) K Q _ _ k x hh hh1 (add_nonneg hD hL)
    hK hQ hr hf hF hk hkc hpos hunit hsup hdata hd hkL1 hord


/-- End-to-end actual bin-to-C³ metric error for the finite measured
HLL material collar. No derived decoder or smoothing inequality is
an input; the only numerical errors are the true measured bins and
coordinate sample spacing. -/
theorem HLL_gram_to_metric_C3 (as : List I) (Ω : Set Point)
    (read ref : Point→SMat) (sample : Point→Point)
    (k : Point→ℝ) (x : Point) (i j : Fin 3)
    (h B r S L K Q : ℝ) (hh : 0<h) (hh1 : h≤1) (hB : 0≤B)
    (hr : 0<r) (hS : 0≤S) (hL : 0≤L) (hK : 0≤K) (hQ : 0≤Q)
    (hs : ∀ y∈Ω, ‖sample y-y‖≤h^8)
    (hLip : ∀ x y i j, |ref y i j-ref x i j|≤L*‖y-x‖)
    (hq : ∀ y∈Ω, 0<(ref (sample y)).det)
    (hA : ∀ y∈Ω, 0≤(read y).det)
    (hAr : ∀ y∈Ω, r≤Real.sqrt (read y).det)
    (hCr : ∀ y∈Ω, r≤Real.sqrt (gramOfMetric (ref (sample y))).det)
    (hCs : ∀ y∈Ω, Real.sqrt (gramOfMetric (ref (sample y))).det≤S)
    (hAb : ∀ y∈Ω, ∀ i j, |read y i j|≤B)
    (hCb : ∀ y∈Ω, ∀ i j, |gramOfMetric (ref (sample y)) i j|≤B)
    (hAi : ∀ y∈Ω, ∀ i j, |(read y)⁻¹ i j|≤B)
    (hCi : ∀ y∈Ω, ∀ i j, |(gramOfMetric (ref (sample y)))⁻¹ i j|≤B)
    (hbin : ∀ y∈Ω, ∀ i j, |read y i j-gramOfMetric (ref (sample y)) i j|≤h^8)
    (hint : LocallyIntegrable (fun y => decodedCellField Ω read ref y i j) volume)
    (hf : ContDiff ℝ ∞ (fun y => ref y i j))
    (hF : HasCompactSupport (fun y => ref y i j))
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y, k y=1)
    (hsup : ∀ y, k y≠0 → ‖y‖≤1)
    (hd : ∀ y, ‖fderiv ℝ (iterD as (fun z => ref z i j)) y‖≤Q)
    (hkL1 : (∫ y, |iterD as k y|)≤K) (hord : as.length≤3) :
    |iterPD as (fun y => smoothSpatial (decodedCellField Ω read ref) k h y i j) x-
      iterPD as (fun y => ref y i j) x|≤((9*B^3/r+9*S*B^2+L)*K+Q)*h^2 := by
  have hD : 0≤9*B^3/r+9*S*B^2 := by positivity
  apply spatial_rate_from_true_gram as Ω read ref k x i j h _ L K Q hh hh1 hD hL hK hQ
    hint hf hF hk hkc hpos hunit hsup _ hd hkL1 hord
  intro y
  have hdata := HLL_decoded_cell_error Ω read ref sample B r S (h^8) (h^8) L
    hB hr hS (by positivity) (by positivity) hL hs hLip hq hA hAr hCr hCs hAb hCb hAi hCi hbin y i j
  convert hdata using 1 <;> ring

#print axioms HLL_gram_to_metric_C3

#print axioms HLL_decoded_cell_error
#print axioms spatial_rate_from_true_gram

#print axioms decoded_sync_error

#print axioms gram_det
#print axioms decoded_gram
#print axioms determinant_error
#print axioms actual_inverse_error
#print axioms decoded_gram_error
end
end LQG.Geometry.HLLMetricDecoder
