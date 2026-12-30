import LQG.Phenomenology.QuantumDensityBulkMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # The full local spectral law far from zero volume
Extend the true translated matrix elements from fixed moments to all
continuous real readouts by polynomial approximation on the *actual*
sLQC density band. Far from the wall the spectrum seen at one site is
the arcsine law; off-diagonal Fourier coefficients retain coherences. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityMeasure
open Real Complex Filter Set MeasureTheory
open scoped Topology InnerProductSpace Interval Polynomial ENNReal
noncomputable section

def angleRead (f:C(ℝ,ℝ))(d:ℤ):ℝ:=(∫θ in (0:ℝ)..π,f (bulkEnergy θ)*Real.cos ((d:ℝ)*θ))/π
def translated (f:C(ℝ,ℝ))(i j:ℤ)(n:ℕ):ℂ:=transfer f (eye (movedSite n j)) (movedSite n i)
def pTest (p:ℝ[X]):C(ℝ,ℝ):=⟨p.eval,p.continuous⟩

theorem angle_integrable (f:C(ℝ,ℝ))(d:ℤ):
    IntervalIntegrable (fun θ:ℝ=>f (bulkEnergy θ)*Real.cos ((d:ℝ)*θ)) volume 0 π:=by
  apply Continuous.intervalIntegrable;unfold bulkEnergy;fun_prop

theorem angle_sub (f g:C(ℝ,ℝ))(d:ℤ):angleRead (f-g) d=angleRead f d-angleRead g d:=by
  unfold angleRead;simp only [sub_apply,sub_mul]
  rw [intervalIntegral.integral_sub (angle_integrable f d) (angle_integrable g d)];ring

theorem polynomial_limit (p:ℝ[X])(i j:ℤ):Tendsto (translated (pTest p) i j) atTop (𝓝 (angleRead (pTest p) (i-j):ℂ)):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    have he:pTest (p+q)=pTest p+pTest q:=by ext x;simp [pTest]
    have ha:angleRead (pTest p+pTest q) (i-j)=angleRead (pTest p) (i-j)+angleRead (pTest q) (i-j):=by
      unfold angleRead;simp only [add_apply,add_mul]
      rw [intervalIntegral.integral_add (angle_integrable _ _) (angle_integrable _ _)];ring
    rw [he,ha,Complex.ofReal_add];apply (hp.add hq).congr'
    filter_upwards [] with n;simp only [translated,map_add,FunLike.coe_add,Pi.add_apply]
  | monomial p a=>
    have he:pTest (Polynomial.monomial p a)=a • (ContinuousMap.id ℝ)^p:=by ext x;simp [pTest,Polynomial.eval_monomial]
    have ha:angleRead (a • (ContinuousMap.id ℝ)^p) (i-j)=a*angleCoeff p (i-j):=by
      unfold angleRead angleCoeff;simp only [smul_apply,smul_eq_mul,pow_apply,ContinuousMap.id_apply,mul_assoc]
      rw [intervalIntegral.integral_const_mul];ring
    rw [he,ha,Complex.ofReal_mul]
    have h:= (translated_density_moments p i j).const_mul (a:ℂ)
    apply h.congr';filter_upwards [] with n
    simp only [translated,bulkEntry,map_smul,map_pow,show transfer (ContinuousMap.id ℝ)=dimensionlessDensity from calculus_id];rfl

theorem bulkEnergy_mem (θ:ℝ):bulkEnergy θ∈Icc (0:ℝ) 1:=by
  unfold bulkEnergy;constructor <;> linarith [Real.neg_one_le_cos θ,Real.cos_le_one θ]

theorem angle_bound {ε:ℝ}(f:C(ℝ,ℝ))(d:ℤ)(hf:∀x∈Icc (0:ℝ) 1,|f x|≤ε):|angleRead f d|≤ε:=by
  have H:‖∫θ in (0:ℝ)..π,f (bulkEnergy θ)*Real.cos ((d:ℝ)*θ)‖≤ε*|π-0|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const;intro θ _
    rw [Real.norm_eq_abs,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) |>.trans (hf _ (bulkEnergy_mem θ))
  rw [sub_zero,abs_of_pos pi_pos,Real.norm_eq_abs] at H
  unfold angleRead;rw [abs_div,abs_of_pos pi_pos];exact (div_le_iff₀ pi_pos).mpr H

theorem translated_bound {ε:ℝ}(hε:0≤ε)(f:C(ℝ,ℝ))(i j:ℤ)(n:ℕ)(hf:∀x∈Icc (0:ℝ) 1,|f x|≤ε):
    ‖translated f i j n‖≤ε:=by
  have he (k:ℕ):‖eye k‖=1:=by rw [eye,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),norm_one]
  have h:‖transfer f‖≤ε:=by
    change ‖cfcHom density_selfadjoint (f.restrict (spectrum ℝ dimensionlessDensity))‖≤ε
    rw [norm_cfcHom dimensionlessDensity _ density_selfadjoint];apply (ContinuousMap.norm_le _ hε).mpr
    intro x;exact hf x (spectral_interval x)
  unfold translated;rw [←eye_test]
  exact (norm_inner_le_norm ..).trans (by rw [he,one_mul];exact ((transfer f).le_opNorm _).trans (by rw [he,mul_one];exact h))

theorem translated_density_law (f:C(ℝ,ℝ))(i j:ℤ):
    Tendsto (translated f i j) atTop (𝓝 (angleRead f (i-j):ℂ)):=by
  apply Metric.tendsto_nhds.mpr;intro ε hε
  obtain ⟨p,hp⟩:=exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn (ε/3) (by positivity)
  let g:=pTest p
  have hu:∀x∈Icc (0:ℝ) 1,|(g-f) x|≤ε/3:=fun x hx=>(hp x hx).le
  have A (n:ℕ):dist (translated f i j n) (translated g i j n)≤ε/3:=by
    rw [dist_comm,dist_eq_norm]
    simpa only [translated,map_sub,FunLike.coe_sub,Pi.sub_apply] using translated_bound (by positivity) (g-f) i j n hu
  have B:dist (angleRead g (i-j):ℂ) (angleRead f (i-j):ℂ)≤ε/3:=by
    rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←angle_sub]
    exact angle_bound _ _ hu
  have hp':=Metric.tendsto_nhds.mp (polynomial_limit p i j) (ε/3) (by positivity)
  filter_upwards [hp'] with n hn
  change dist (translated g i j n) (angleRead g (i-j):ℂ)<ε/3 at hn
  linarith [dist_triangle4 (translated f i j n) (translated g i j n) (angleRead g (i-j):ℂ) (angleRead f (i-j):ℂ),A n]

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.translated_density_law
