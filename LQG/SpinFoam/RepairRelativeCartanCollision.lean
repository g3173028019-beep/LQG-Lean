import LQG.SpinFoam.RepairSphericalCollisionHaar
import LQG.SpinFoam.RepairMagneticCarrierTrace

/-! Relative Cartan transport of the genuine original carrier HS norm.
Use the actual old magnetic entries for any sign of the Cartan rapidity.
Keeping the singular majorant infinite only on the measure-null identity
radius handles all pointwise coincident configurations without discarding
their neighborhoods. -/
namespace LQG.SpinFoam.Magnetic
open Finset Complex Matrix MeasureTheory Set Real LightlikePort
open scoped Matrix ComplexConjugate ENNReal
noncomputable section

lemma hsNorm_trace {I J : Type*} [Fintype I] [Fintype J] (T : Matrix I J ℂ) :
    hsNorm T ^ 2 = (Matrix.trace (Tᴴ*T)).re := by
  unfold hsNorm
  rw [Real.sq_sqrt (sum_nonneg fun _ _=>sum_nonneg fun _ _=>sq_nonneg _)]
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact sum_comm

/-- Unitary compact rotations at both actual endpoints preserve the
whole carrier HS norm, not just one coherent column. -/
theorem hsNorm_rotate {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : Matrix I I ℂ) (V : Matrix J J ℂ) (T : Matrix I J ℂ)
    (hU : Uᴴ*U=1) (hV : V*Vᴴ=1) :
    hsNorm (U*T*V)=hsNorm T := by
  have hh : hsNorm (U*T*V)^2=hsNorm T^2 := by
    rw [hsNorm_trace,hsNorm_trace]
    have he : (U*T*V)ᴴ*(U*T*V)=Vᴴ*(Tᴴ*T)*V := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
      calc
        _ = Vᴴ*(Tᴴ*((Uᴴ*U)*T))*V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU,Matrix.one_mul]
    rw [he,Matrix.trace_mul_comm,←Matrix.mul_assoc,hV,Matrix.one_mul]
  have h1 : 0≤hsNorm (U*T*V) := Real.sqrt_nonneg _
  have h2 : 0≤hsNorm T := Real.sqrt_nonneg _
  nlinarith

lemma separation_neg (r : ℝ) : separation (-r)=separation r := by
  unfold separation
  rw [show 2*(-r)=-(2*r) by ring,Real.cosh_neg]

lemma weight_neg (γ r : ℝ) (n : ℕ) {t : ℝ} (ht : 0<t) :
    weight γ (-r) n t = weight (-γ) r n t := by
  unfold weight
  have he : Real.log (length (-r) t/length r t) =
      -Real.log (length r t/length (-r) t) := by
    rw [←inv_div,Real.log_inv]
  rw [separation_neg,neg_neg,he]
  have hp : γ*((n:ℝ)/2)*(-Real.log (length r t/length (-r) t)) =
      (-γ)*((n:ℝ)/2)*Real.log (length r t/length (-r) t) := by ring
  rw [hp]

theorem magneticTransfer_neg (γ r : ℝ) (n k : ℕ) :
    magneticTransfer γ (-r) n k=magneticTransfer (-γ) r n k := by
  unfold magneticTransfer
  apply congrArg (fun x : ℂ=>((n:ℂ)+1)*x)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold magIntegrand
  rw [weight_neg γ r n ht]

lemma magneticHS_neg (γ r : ℝ) (n : ℕ) :
    magneticHS γ (-r) n=magneticHS (-γ) r n := by
  unfold magneticHS
  simp_rw [magneticTransfer_neg]

def collisionENN (g : Frame) : ℝ≥0∞ :=
  if coshDist g=1 then ⊤ else sphericalCollision g

lemma collisionENN_meas : Measurable collisionENN := by
  unfold collisionENN
  exact Measurable.ite (measurableSet_eq_fun continuous_coshDist.measurable measurable_const)
    measurable_const sphericalCollision_measurable

lemma collisionENN_inv (g : Frame) : collisionENN g⁻¹=collisionENN g := by
  unfold collisionENN
  rw [inv_coshDist,sphericalCollision_inv]

/-- The pointwise infinity value at the true diagonal does not alter the
actual hyperbolic radial integral. -/
theorem collisionENN_group_integrable :
    (∫⁻ g,collisionENN g ^ ((5:ℝ)/2) ∂haarC) < ⊤ := by
  let p : ℝ := 5/2
  let Φ := fun x : ℝ => (if x=1 then ⊤ else
    ENNReal.ofReal (sphericalBound x*collisionFactor (arcosh x)))^p
  have hm : Measurable (fun x : ℝ=>arcosh x) := by unfold arcosh; fun_prop
  have hΦ : Measurable Φ :=
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const
      (ENNReal.measurable_ofReal.comp (sphericalBound_measurable.mul (collisionFactor_meas.comp hm)))).pow_const p
  change (∫⁻ g,Φ (coshDist g) ∂haarC)<⊤
  rw [lintegral_coshDist_sinh hΦ]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  have he (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      ENNReal.ofReal (Real.sinh r^2)*Φ (Real.cosh r) = ENNReal.ofReal (collisionWeight p r) := by
    have hr' : 0<r := hr
    have hJ : 0<collisionFactor r := by unfold collisionFactor; split_ifs <;> positivity
    have hφ : 0<r/Real.sinh r := div_pos hr' (sinh_pos_iff.mpr hr')
    have hc : Real.cosh r≠1 := (one_lt_cosh.mpr hr'.ne').ne'
    simp only [Φ,hc,if_false,sphericalBound,Real.arcosh_cosh hr'.le,if_neg hr'.ne']
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hφ hJ),←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold collisionWeight radialWeight
    rw [Real.mul_rpow hφ.le hJ.le]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  exact (hasFiniteIntegral_iff_ofReal (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    exact collision_nonneg p hr)).mp (collision_radial_integrable (by norm_num [p]) (by norm_num [p])).hasFiniteIntegral

theorem full_collisionENN_finite :
    (∫⁻ G,linkProd (fun a b=>collisionENN ((gauge G a)⁻¹*gauge G b)) ∂haar4)<⊤ :=
  (lintegral_linkProd_le collisionENN_meas collisionENN_inv).trans_lt
    (ENNReal.pow_lt_top collisionENN_group_integrable)

#print axioms hsNorm_rotate
#print axioms magneticTransfer_neg
#print axioms full_collisionENN_finite
end
end LQG.SpinFoam.Magnetic
