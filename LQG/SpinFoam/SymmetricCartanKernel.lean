import LQG.SpinFoam.RadialUniformEnvelope
import LQG.SpinFoam.MagneticPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Midpoint Cartan normal form for the actual coherent Lorentzian face,
including its spin-dependent complex phase. The two opposite boosts
cancel in each surviving angular diagonal coefficient, not in the original
pointwise modulus. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section

def length (r t:ℝ):ℝ:=Real.exp r+Real.exp (-r)*t
def separation (r:ℝ):ℝ:=2*(Real.cosh (2*r)-1)
def weight (γ r:ℝ) (n:ℕ) (t:ℝ):ℂ:=
  Complex.exp (↑(γ*((n:ℝ)/2)*Real.log (length r t/length (-r) t))*I)/
    (↑(productSize (separation r) t)*(↑(Real.sqrt (productSize (separation r) t)):ℂ)^n)
def weightA (r:ℝ)(ξ:Spinor):ℂ:=(Real.exp (-(r/2)):ℝ)*ξ.1
def weightB (r:ℝ)(ξ:Spinor):ℂ:=(Real.exp (r/2):ℝ)*ξ.2
def weightC (r:ℝ)(χ:Spinor):ℂ:=(Real.exp (r/2):ℝ)*conj χ.1
def weightD (r:ℝ)(χ:Spinor):ℂ:=(Real.exp (-(r/2)):ℝ)*conj χ.2

theorem sep_nonneg(r:ℝ):0 ≤ separation r:=by unfold separation;linarith [Real.one_le_cosh (2*r)]
theorem lengths_mul(r t:ℝ):length (-r) t*length r t=productSize (separation r) t:=by
  have p : Real.exp r*Real.exp r=Real.exp (2*r):=by rw [←Real.exp_add];ring_nf
  have m : Real.exp (-r)*Real.exp (-r)=Real.exp (-(2*r)):=by rw [←Real.exp_add];ring_nf
  have z : Real.exp (-r)*Real.exp r=1:=by rw [←Real.exp_add];simp
  unfold length productSize separation
  rw [Real.cosh_eq,neg_neg,←p,←m]
  linear_combination (1+t^2)*(z)

theorem symmetric_density (γ r:ℝ)(n:ℕ)(ξ η:Spinor)(z:ℂ):
    chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z=
      weight γ r n (‖z‖^2)*(weightA r ξ+weightB r ξ*conj z)^n*(weightC r (antipode η)+weightD r (antipode η)*z)^n:=by
  have A:herm (transport (cartanFrame (-r)) (chart z)) ξ=weightA r ξ+weightB r ξ*conj z:=by
    simp [-Complex.ofReal_exp,weightA,weightB,herm,transport,chart,cartanFrame,neg_div];ring
  have B:herm (antipode η) (transport (cartanFrame r) (chart z))=weightC r (antipode η)+weightD r (antipode η)*z:=by
    simp [-Complex.ofReal_exp,weightC,weightD,herm,transport,chart,cartanFrame];ring
  unfold chartDensity eprlIntegrand coherentKernel angular
  simp only [A,B,cartanChartSize]
  change _=weight γ r n _*_*_
  have L(s:ℝ):Real.exp s+Real.exp (-s)*‖z‖^2=length s (‖z‖^2):=rfl
  simp only [L,lengths_mul,weight,div_pow,mul_pow,div_eq_mul_inv,mul_inv_rev]
  ring

theorem polarizations (r:ℝ) {ξ χ:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq χ=1):
    ‖weightA r ξ*weightC r χ‖+‖weightB r ξ*weightD r χ‖ ≤ 1 :=by
  have A (s:ℝ):Real.exp (-s)*Real.exp s=1:=by rw [←Real.exp_add];simp
  have V:weightA r ξ*weightC r χ=ξ.1*conj χ.1:=by
    unfold weightA weightC
    rw [mul_mul_mul_comm,←ofReal_mul,A];simp
  have W:weightB r ξ*weightD r χ=ξ.2*conj χ.2:=by
    unfold weightB weightD
    rw [mul_mul_mul_comm,←ofReal_mul,mul_comm (Real.exp (r/2)),A];simp
  rw [V,W,norm_mul,norm_mul,norm_conj,norm_conj]
  simp only [sizeSq,normSq_eq_norm_sq] at hx hy
  nlinarith [sq_nonneg (‖ξ.1‖*‖χ.2‖-‖ξ.2‖*‖χ.1‖),
    mul_nonneg (norm_nonneg ξ.1) (norm_nonneg χ.1),mul_nonneg (norm_nonneg ξ.2) (norm_nonneg χ.2),
    (congrArg₂ (·*·) hx hy)]

theorem weight_cap (γ r:ℝ)(n:ℕ){t:ℝ}(ht:0 ≤ t):
    ‖weight γ r n t‖*(1+t)^n=radialCap (separation r) n t:=by
  have hp:=productSize_pos (sep_nonneg r) ht
  rw [weight,norm_div,norm_exp_ofReal_mul_I,norm_mul,norm_pow,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold radialCap;ring

#print axioms symmetric_density
#print axioms polarizations
#print axioms weight_cap
end
end LQG.SpinFoam.Magnetic
