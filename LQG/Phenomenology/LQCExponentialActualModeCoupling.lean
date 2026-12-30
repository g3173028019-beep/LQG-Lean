import LQG.Phenomenology.LQCExponentialOpticalModeNorm

/-! Nonzero off-diagonal volume couplings in every pair of exact
instantaneous modes. x=q^i, y=q^j, 0<x<y<1 when i>j. All formulas
are actual nome-Fourier matrix coefficients, not a two-mode truncation
of the Hamiltonian. -/
namespace LQG.Phenomenology.ExponentialActualModeCoupling
open Lean.Grind
open LQG.Phenomenology.ExponentialOpticalModeNorm

/-- The sine (j+n) and (j-n) coefficients of
−(a ∂²+a'/2 ∂) with a single cosine in a. The sine with negative
index must be reflected, giving the sign of the sum-frequency term. -/
theorem angular_sidebands (j n : Rat) :
    j^2/2+j*n/4=j*(2*j+n)/4 ∧
    j^2/2-j*n/4=j*(2*j-n)/4 := by grind

def dm (x y : Rat) := y^2-x^2
def dp (x y : Rat) := 1-x^2*y^2

theorem gap_factors (x y : Rat) :
    dp x y+dm x y=(1-x^2)*(1+y^2) ∧
    dp x y-dm x y=(1-y^2)*(1+x^2) := by unfold dp dm; grind

theorem factors_positive (x y : Rat) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    0<dm x y ∧ 0<dp x y ∧ dm x y<dp x y := by
  have a := Rat.mul_pos (show 0<y-x by grind) (show 0<y+x by grind)
  have b := Rat.mul_pos (show 0<1-y by grind) (show 0<1+y by grind)
  have nn := OrderedRing.sq_nonneg (a:=x)
  have pos := Rat.mul_pos (show 0<1-y^2 by grind) (show 0<1+x^2 by grind)
  have split := (gap_factors x y).2
  unfold dm at *; grind

/-- K times (i+j)(i-j)xy/2 is included in C. The two unnormalized
transpose entries of N² are j·C(1/dm+1/dp) and i·C(1/dm−1/dp).
The difference sign is genuine and still gives a positive entry. -/
def upward (j C x y : Rat) := j*C*((dm x y)⁻¹+(dp x y)⁻¹)
def downward (i C x y : Rat) := i*C*((dm x y)⁻¹-(dp x y)⁻¹)

theorem row_factorization (i j C x y : Rat) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    upward j C x y*(dm x y)*(dp x y)=j*C*(1-x^2)*(1+y^2) ∧
    downward i C x y*(dm x y)*(dp x y)=i*C*(1-y^2)*(1+x^2) := by
  have pr := factors_positive x y hx hxy hy
  have a := Rat.mul_inv_cancel (dm x y) (by grind)
  have b := Rat.mul_inv_cancel (dp x y) (by grind)
  have q := gap_factors x y
  have e : ((dm x y)⁻¹+(dp x y)⁻¹)*(dm x y)*(dp x y) =
      ((dm x y)*(dm x y)⁻¹)*(dp x y)+((dp x y)*(dp x y)⁻¹)*(dm x y) := by grind
  have f : ((dm x y)⁻¹-(dp x y)⁻¹)*(dm x y)*(dp x y) =
      ((dm x y)*(dm x y)⁻¹)*(dp x y)-((dp x y)*(dp x y)⁻¹)*(dm x y) := by grind
  rw [a,b] at e f
  unfold upward downward
  grind

theorem true_positive (i j C x y : Rat) (hi : 0<i) (hj : 0<j) (hC : 0<C)
    (hx : 0<x) (hxy : x<y) (hy : y<1) :
    0<upward j C x y ∧ 0<downward i C x y := by
  have p := factors_positive x y hx hxy hy
  have a := Rat.inv_pos.mpr p.1
  have b := Rat.inv_pos.mpr p.2.1
  have inva := Rat.mul_inv_cancel (dm x y) (by grind)
  have invb := Rat.mul_inv_cancel (dp x y) (by grind)
  have h := Rat.mul_lt_mul_of_pos_right
    (Rat.mul_lt_mul_of_pos_right p.2.2 a) b
  have first : dm x y*(dm x y)⁻¹*(dp x y)⁻¹=(dp x y)⁻¹ := by rw [inva]; grind
  have second : dp x y*(dm x y)⁻¹*(dp x y)⁻¹=(dm x y)⁻¹ := by calc
    _ = (dm x y)⁻¹*((dp x y)*(dp x y)⁻¹) := by grind
    _ = _ := by rw [invb]; grind
  rw [first,second] at h
  unfold upward downward
  exact ⟨Rat.mul_pos (Rat.mul_pos hj hC) (by grind),Rat.mul_pos (Rat.mul_pos hi hC) (by grind)⟩

/-- Reciprocity is in the original physical j coth(jτ) metric, not
in flat coordinate L². Both sides become exactly
i j C (1+x²)(1+y²) after clearing positive denominators. -/
theorem norm_reciprocity (i j C x y : Rat) (hx : 0<x) (hxy : x<y) (hy : y<1) :
    watt i x*upward j C x y=watt j y*downward i C x y := by
  have p := factors_positive x y hx hxy hy
  have pr := Rat.mul_pos p.1 p.2.1
  have aa := Rat.mul_pos (show 0<1-x by grind) (show 0<1+x by grind)
  have bb := Rat.mul_pos (show 0<1-y by grind) (show 0<1+y by grind)
  have ax := Rat.mul_inv_cancel (1-x^2) (by grind)
  have byy := Rat.mul_inv_cancel (1-y^2) (by grind)
  have f := row_factorization i j C x y hx hxy hy
  have left : watt i x*upward j C x y*(dm x y*dp x y)=i*j*C*(1+x^2)*(1+y^2) := by
    calc
      _ = watt i x*(upward j C x y*(dm x y)*(dp x y)) := by grind
      _ = _ := by rw [f.1]; unfold watt; grind
  have right : watt j y*downward i C x y*(dm x y*dp x y)=i*j*C*(1+x^2)*(1+y^2) := by
    calc
      _ = watt j y*(downward i C x y*(dm x y)*(dp x y)) := by grind
      _ = _ := by rw [f.2]; unfold watt; grind
  have inv := Rat.mul_inv_cancel (dm x y*dp x y) (by grind)
  have same : (watt i x*upward j C x y-watt j y*downward i C x y)*(dm x y*dp x y)=0 := by grind
  have eq := congrArg (fun z:Rat=>z*(dm x y*dp x y)⁻¹) same
  change (watt i x*upward j C x y-watt j y*downward i C x y)*(dm x y*dp x y)*
    (dm x y*dp x y)⁻¹=0*_ at eq
  grind

/-- Low-frequency past limit a_n/a_0→2 for each *nonzero* harmonic.
Together with a_0 on the diagonal this makes the leading true
finite family of volume matrix elements a rank-one Gram matrix. -/
theorem soft_outer_product (i j a : Rat) :
    j/4*((i+j)*(2*a)+(i-j)*(2*a))=i*j*a := by grind

end LQG.Phenomenology.ExponentialActualModeCoupling
