import LQG.SpinFoam.BoostMeasure
import LQG.SpinFoam.MelonRegularFaceLoss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact four-real-dimensional radial power integral relevant to
the regular internal-face eigenchart. The order-four majorant from the
physical dimension factors integrates to π²/(6 a² ε²). This is the
radial majorant on ℂ², not the complex oscillatory spin-foam integral.
It is finite for every positive regulator and coefficient. -/
namespace LQG.SpinFoam.Melon
open MeasureTheory MeasureTheory.Measure Set Filter Real
open scoped Topology
noncomputable section

def radialPower (ε a : ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  ((ε+a*‖z‖^2)^k)⁻¹

lemma radial_real_power_integral (ε a : ℝ) (hε : 0<ε) (ha : 0<a) (m : ℕ) :
    (∫t in Ioi (0:ℝ), ((ε+a*t)^(m+2))⁻¹)=
      ((m+1:ℕ):ℝ)⁻¹*a⁻¹*(ε^(m+1))⁻¹ := by
  let F:=fun t:ℝ=> -(((m+1:ℕ):ℝ)*a)⁻¹*((ε+a*t)^(m+1))⁻¹
  have P(t:ℝ)(ht:0≤t) : 0<ε+a*t := add_pos_of_pos_of_nonneg hε (mul_nonneg ha.le ht)
  have hma : ((m+1:ℕ):ℝ)*a≠0 := by positivity
  have d(t:ℝ)(ht:t∈Ici (0:ℝ)) :
      HasDerivAt F (((ε+a*t)^(m+2))⁻¹) t := by
    have P0:ε+a*t≠0 := (P t ht).ne'
    have Dh := ((hasDerivAt_id t).const_mul a).const_add ε
    have DH := (Dh.pow (m+1)).inv (pow_ne_zero _ P0)
    convert DH.const_mul (-(((m+1:ℕ):ℝ)*a)⁻¹) using 1
    · rfl
    · simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (ε+a*t) (m+1), pow_succ (ε+a*t) m]
      field_simp [P0,ha.ne',hma]
      ring
  have limDen : Tendsto (fun t:ℝ=>ε+a*t) atTop atTop :=
    tendsto_atTop_add_const_left atTop ε (tendsto_id.const_mul_atTop ha)
  have limPow : Tendsto (fun t:ℝ=>(ε+a*t)^(m+1)) atTop atTop :=
    (tendsto_pow_atTop (by omega : m+1≠0)).comp limDen
  have limF : Tendsto F atTop (𝓝 0) := by
    simpa [F] using limPow.inv_tendsto_atTop.const_mul (-(((m+1:ℕ):ℝ)*a)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d (fun t ht=>inv_nonneg.mpr
    (pow_nonneg (P t (le_of_lt ht)).le _)) limF]
  simp [F,mul_assoc,mul_inv_rev]
  ring

theorem radial_power_integral (ε a : ℝ) (hε : 0<ε) (ha : 0<a) (m : ℕ) :
    (∫z:ℂ,radialPower ε a (m+2) z)=
      Real.pi/(((m+1:ℕ):ℝ)*a*ε^(m+1)) := by
  rw [show (fun z:ℂ=>radialPower ε a (m+2) z)=
    (fun z:ℂ=>((ε+a*‖z‖^2)^(m+2))⁻¹) from rfl,complex_normSq_radial,
    radial_real_power_integral ε a hε ha m]
  rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  ring

lemma radial_power_integrable (ε a : ℝ) (hε : 0<ε) (ha : 0<a) (m : ℕ) :
    Integrable (radialPower ε a (m+2)) := by
  by_contra hn
  have H := radial_power_integral ε a hε ha m
  rw [integral_undef hn] at H
  have pos : 0<Real.pi/(((m+1:ℕ):ℝ)*a*ε^(m+1)) := by positivity
  linarith

def pairRadialPower (ε a : ℝ) (z : ℂ×ℂ) : ℝ :=
  ((ε+a*(‖z.1‖^2+‖z.2‖^2))^4)⁻¹

lemma pair_radial_separable (ε a : ℝ) (hε : 0<ε) (ha : 0<a) (z : ℂ×ℂ) :
    pairRadialPower ε a z ≤ radialPower ε a 2 z.1 * radialPower ε a 2 z.2 := by
  let x:=a*‖z.1‖^2
  let y:=a*‖z.2‖^2
  have X : 0≤x := by unfold x;positivity
  have Y : 0≤y := by unfold y;positivity
  have H : (ε+x)*(ε+y)≤(ε+x+y)^2 := by
    nlinarith only [mul_nonneg hε.le X,mul_nonneg hε.le Y,mul_nonneg X Y,
      sq_nonneg x,sq_nonneg y]
  have L : 0<(ε+x)^2*(ε+y)^2 := by positivity
  have E : (ε+x)^2*(ε+y)^2≤(ε+x+y)^4 := by
    calc
      _ = ((ε+x)*(ε+y))^2 := by ring
      _ ≤ ((ε+x+y)^2)^2 := pow_le_pow_left₀ (by positivity) H _
      _ = _ := by ring
  have K := inv_anti₀ L E
  unfold pairRadialPower radialPower
  change ((ε+x+y)^4)⁻¹≤((ε+x)^2)⁻¹*((ε+y)^2)⁻¹
  simpa [mul_inv_rev,mul_comm] using K

theorem pair_radial_integrable (ε a : ℝ) (hε : 0<ε) (ha : 0<a) :
    Integrable (pairRadialPower ε a) (volume.prod volume) := by
  have F:=radial_power_integrable ε a hε ha 0
  have I:=F.mul_prod F
  apply I.mono'
  · apply Continuous.aestronglyMeasurable
    unfold pairRadialPower
    apply Continuous.inv₀
    · fun_prop
    · intro z;positivity
  · exact Filter.Eventually.of_forall (fun z=>by
      rw [Real.norm_of_nonneg (by unfold pairRadialPower;positivity)]
      exact pair_radial_separable ε a hε ha z)

theorem pair_radial_exact (ε a : ℝ) (hε : 0<ε) (ha : 0<a) :
    (∫z:ℂ×ℂ,pairRadialPower ε a z ∂volume.prod volume)=
      Real.pi^2/(6*a^2*ε^2) := by
  rw [integral_prod _ (pair_radial_integrable ε a hε ha)]
  have inner(u:ℂ) : (∫v:ℂ,pairRadialPower ε a (u,v))=
      Real.pi/(3*a*(ε+a*‖u‖^2)^3) := by
    have E : (fun v:ℂ=>pairRadialPower ε a (u,v))=
        radialPower (ε+a*‖u‖^2) a 4 := by
      funext v
      unfold pairRadialPower radialPower
      congr 2;ring
    rw [E]
    simpa using radial_power_integral (ε+a*‖u‖^2) a (by positivity) ha 2
  simp_rw [inner]
  have H : (fun u:ℂ=>Real.pi/(3*a*(ε+a*‖u‖^2)^3))=
      fun u=> (Real.pi/(3*a))*radialPower ε a 3 u := by
    funext u
    unfold radialPower
    rw [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [H,integral_const_mul,radial_power_integral ε a hε ha 1]
  norm_num
  field_simp [hε.ne',ha.ne']
  ring

/-! Passing from return loss to Abel factor. For q≥1/2 the regulated
radial defect is bounded below by ε+a times distance squared, with an
explicit factor 1/2 loss of the coercivity constant. -/
theorem radial_abel_defect (q r c ρ : ℝ)
    (hq : 1/2≤q) (hr : 0≤r) (hc : 0≤c) (hρ : 0≤ρ)
    (H : c*ρ≤1-r) :
    1-q+(c/2)*ρ≤1-q*r := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (mul_nonneg hc hρ),
    mul_nonneg (by linarith : 0≤q) (sub_nonneg.mpr H)]

#print axioms radial_power_integral
#print axioms pair_radial_exact
#print axioms radial_abel_defect
end
end LQG.SpinFoam.Melon
