import LQG.Kinematics.UnresolvedWilsonActualHaar
import LQG.SpinFoam.CompactPolarMoment
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Exact compact Haar law of |U₀₀|². The moment input is the genuine
SU(2) Schur convolution from the project's spin-foam lane, not a sampled
sphere or a postulated angular density. Polynomial approximation on
[0,1] then handles every continuous test. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
open LQG.Kinematics.PetalOrientation Tetra MeasureTheory Set
open LQG.SpinFoam LQG.SpinFoam.Edge LQG.SpinFoam.Magnetic
open scoped Polynomial
def radial (g:SU2):ℝ:=Complex.normSq (g.val 0 0)
theorem radial_cont:Continuous radial:=Complex.continuous_normSq.comp (continuous_subtypeVal.matrix_elem 0 0)
theorem radial_range (g:SU2):radial g∈Icc 0 1:=by
  have h:=ray_unit g
  change Complex.normSq (g.val 0 0)+Complex.normSq (g.val 1 0)=1 at h
  exact ⟨Complex.normSq_nonneg _,by change Complex.normSq _≤1;linarith [Complex.normSq_nonneg (g.val 1 0)]⟩
theorem radial_moment (n:ℕ):(∫g:SU2,(radial g)^n ∂H)=(∫t in (0:ℝ)..1,t^n):=by
  have e:=polar_even_moment n (z:=(1,0)) (by simp [sizeSq])
  have spell (g:SU2):(radial g)^n=polarMoment (2*n) (1,0) g:=by
    simp [radial,polarMoment,herm,ray,Complex.normSq_eq_norm_sq,pow_mul]
  simp_rw [spell];rw [e,intervalIntegral.integral_pow];simp
theorem haar_int {f:SU2→ℝ} (c:Continuous f):Integrable f H:=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem radial_polynomial (p:Polynomial ℝ):
    (∫g:SU2,p.eval (radial g) ∂H)=(∫t in (0:ℝ)..1,p.eval t):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>
    simp only [Polynomial.eval_add]
    rw [integral_add (haar_int (p.continuous.comp radial_cont)) (haar_int (q.continuous.comp radial_cont)),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable ..) (q.continuous.intervalIntegrable ..),hp,hq]
  | monomial n a=>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul,intervalIntegral.integral_const_mul,radial_moment]
theorem radial_uniform (f:ℝ→ℝ) (cf:Continuous f):
    (∫g:SU2,f (radial g) ∂H)=(∫t in (0:ℝ)..1,f t):=by
  let a:=∫g:SU2,f (radial g) ∂H
  let b:=∫t in (0:ℝ)..1,f t
  change a=b
  by_contra neq
  let ε:=|a-b|/4
  have pos:0<ε:=div_pos (abs_pos.mpr (sub_ne_zero.mpr neq)) (by norm_num)
  obtain ⟨p,near⟩:=exists_polynomial_near_of_continuousOn 0 1 f cf.continuousOn ε pos
  let u:=∫g:SU2,p.eval (radial g) ∂H
  let v:=∫t in (0:ℝ)..1,p.eval t
  have same:u=v:=radial_polynomial p
  have left:|u-a|≤ε:=by
    have norm:=norm_integral_le_of_norm_le_const (μ:=H) (C:=ε) (f:=fun g:SU2=>p.eval (radial g)-f (radial g))
      (Filter.Eventually.of_forall fun g=>by simpa only [Real.norm_eq_abs] using (near _ (radial_range g)).le)
    simpa only [integral_sub (haar_int (p.continuous.comp radial_cont)) (haar_int (cf.comp radial_cont)),
      measureReal_univ_eq_one,mul_one,Real.norm_eq_abs] using norm
  have right:|v-b|≤ε:=by
    have norm:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=ε)
      (f:=fun t=>p.eval t-f t) (fun t ht=>by
        rw [uIoc_of_le (by norm_num: (0:ℝ)≤1)] at ht
        simpa only [Real.norm_eq_abs] using (near t ⟨ht.1.le,ht.2⟩).le)
    simpa only [intervalIntegral.integral_sub (p.continuous.intervalIntegrable ..) (cf.intervalIntegrable ..),
      sub_zero,abs_one,mul_one,Real.norm_eq_abs] using norm
  have bad:|a-b|≤ε+ε:=by
    calc |a-b|=|(a-u)+(v-b)|:=by rw [same];ring_nf
         _≤|a-u|+|v-b|:=abs_add_le .. 
         _≤_:=add_le_add (by simpa only [abs_sub_comm a u] using left) right
  have pos':0<|a-b|:=abs_pos.mpr (sub_ne_zero.mpr neq)
  dsimp [ε] at bad;linarith
#print axioms radial_moment
#print axioms radial_uniform
end LQG.Kinematics.Graph.WilsonMatrix.HiddenLink
