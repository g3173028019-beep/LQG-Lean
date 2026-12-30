import LQG.Phenomenology.CubicalHaarOverlap
import LQG.Phenomenology.HorizonLogCorrection
import Mathlib.Data.Nat.Choose.Sum

/-! # Radial moments for the actual normalized SU₂ Haar measure
The real scalar part of the link, a=Re(h₀₀), has even moment
binom(2n,n)/((n+1)4ⁿ). Schur orthogonality of different, actual
highest-weight matrix coefficients eliminates every off-center term
of the binomial expansion; no guess about Haar's coordinate density. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge (highest)
open Finset MeasureTheory Filter Real
open scoped Topology
noncomputable section

def scalarPart (g:SU2):ℝ:=(g.val 0 0).re
def scalarMoment (n:ℕ):ℝ:=(n.centralBinom:ℝ)/((n:ℝ)+1)/4^n

theorem continuous_z:Continuous (fun g:SU2=>g.val 0 0):=
  (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
theorem scalar_cont:Continuous scalarPart:=Complex.continuous_re.comp continuous_z

theorem hol_monomial (r s:ℕ):
    (∫g:SU2,(g.val 0 0)^r*star ((g.val 0 0)^s) ∂H)=if r=s then ((r:ℂ)+1)⁻¹ else 0:=by
  simp_rw [←highest];change moment (0:I r) 0 (0:I s) 0=_
  split_ifs with h
  · subst s;simp [schur_same]
  · exact schur_distinct h .. 

theorem scalar_binomial (n:ℕ) (g:SU2):
    (4:ℂ)^n*(scalarPart g:ℂ)^(2*n)=
    ∑r ∈ range (2*n+1),(g.val 0 0)^r*star ((g.val 0 0)^(2*n-r))*((2*n).choose r:ℂ):=by
  have h: 2*(scalarPart g:ℂ)=g.val 0 0+star (g.val 0 0):=by
    apply Complex.ext <;> simp [scalarPart,Complex.star_def,Complex.mul_re,Complex.mul_im,two_mul]
  have hh:(4:ℂ)^n=(2:ℂ)^(2*n):=by rw [pow_mul];norm_num
  rw [hh,←mul_pow,h,add_pow];simp only [star_pow]

theorem scalar_even_moment (n:ℕ):
    (∫g,scalarPart g^(2*n) ∂H) = scalarMoment n:=by
  have h (r:ℕ):Integrable (fun g:SU2=>(g.val 0 0)^r*star ((g.val 0 0)^(2*n-r))*((2*n).choose r:ℂ)) H:=by
    exact (((continuous_z.pow r).mul (continuous_z.pow (2*n-r)).star).mul_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he:(4:ℂ)^n*(∫g,(scalarPart g:ℂ)^(2*n) ∂H)=((n:ℂ)+1)⁻¹*(n.centralBinom:ℂ):=by
    rw [←integral_const_mul];simp_rw [scalar_binomial];rw [integral_finsetSum _ (fun r _=>h r)]
    simp_rw [integral_mul_const,hol_monomial]
    rw [Finset.sum_eq_single n]
    · simp [show 2*n-n=n by omega,Nat.centralBinom]
    · intro r hr hne;have hr':r≤2*n:=by simpa using hr
      simp [show r ≠ 2*n-r by omega]
    · intro hn;exact False.elim (hn (mem_range.mpr (by omega)))
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal];simp only [Complex.ofReal_pow]
  unfold scalarMoment;push_cast;field_simp at he ⊢;linear_combination he

theorem scalar_moment_limit:
    Tendsto (fun n:ℕ=>scalarMoment n*(n:ℝ)*sqrt (n:ℝ)) atTop (𝓝 (1/sqrt π)):=by
  have h:=LQG.Phenomenology.Horizon.normalized_half_limit id (by simp)
  apply h.congr;intro n
  rw [LQG.Phenomenology.Horizon.normalizedHalf,LQG.Phenomenology.Horizon.growing_level_catalan (show n ≤ id n by rfl)]
  have hcat:((n:ℝ)+1)*(catalan n:ℝ)=(n.centralBinom:ℝ):=by exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold scalarMoment;rw [←hcat];field_simp

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.scalar_even_moment
