import LQG.Geometry.GeneralCoherentCoefficientBound
import LQG.Geometry.GeneralCoherentMomentTransfer
namespace LQG.Geometry.GeneralCoherentPolynomial
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralCoherentHaar (coherent kernel)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins base FrameLower Closed)
open LQG.Geometry.GeneralCoherentInsertions (coeff normalizedMonomial insert_monomial)
open LQG.Geometry.GeneralCoherentCoefficientBound
open LQG.Geometry.CoherentGraspTransition (readPair)
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg)
open LQG.Geometry.GeneralCoherentReadout (normalized_insert reading ratio)
open LQG.Geometry.GeneralCoherentMomentTransfer (ratio_limit eventual_ratio_rate)
variable {ι α:Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def polynomial (n:ℕ) (a:α→ι→Option Axis) (w:α→ℂ) := ∑x,w x • normalizedMonomial n (a x)
def classical (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) := ∑x,w x*classicalCoeff u (a x)
def polyCoeff (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (g:SU2) := ∑x,w x*coeff u (a x) g
def polyConstant (ι:Type) [Fintype ι] (w:α→ℂ) : ℝ := (∑x,‖w x‖)*firstConstant ι

theorem polyConstant_nonneg (ι:Type) [Fintype ι] (w:α→ℂ) : 0 ≤ polyConstant ι w := by unfold polyConstant; positivity [firstConstant_nonneg ι]

theorem poly_coeff_bound (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (g:SU2) : ‖polyCoeff u a w g-classical u a w*base u g‖ ≤ polyConstant ι w*radius g := by
  have h:polyCoeff u a w g-classical u a w*base u g=∑x,w x*(coeff u (a x) g-classicalCoeff u (a x)*base u g) := by
    unfold polyCoeff classical
    rw [sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro x _;ring
  rw [h]
  calc
    _ ≤ ∑x,‖w x*(coeff u (a x) g-classicalCoeff u (a x)*base u g)‖ := norm_sum_le _ _
    _ ≤ ∑x,‖w x‖*(firstConstant ι*radius g) := by
      apply sum_le_sum;intro x _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (coeff_bound u (a x) g) (norm_nonneg _)
    _ = _ := by unfold polyConstant;rw [←sum_mul];ring

theorem poly_cont (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) : Continuous (polyCoeff u a w) := by
  unfold polyCoeff
  exact continuous_finsetSum _ (fun x _=>continuous_const.mul (coeff_cont u (a x)))

theorem insert_poly (n:ℕ) (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (g:SU2) :
  readPair (coherent (equalSpins (n+1)) u) (coherent (equalSpins (n+1)) (fun i=>g*u i)) (polynomial (n+1) a w)=polyCoeff u a w g*kernel (equalSpins n) u g := by
  let v:=coherent (equalSpins (n+1)) u
  let z:=coherent (equalSpins (n+1)) (fun i=>g*u i)
  have hh : readPair v z (polynomial (n+1) a w)=∑x,w x*readPair v z (normalizedMonomial (n+1) (a x)) := by
    simp only [polynomial,readPair,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul]
  change readPair v z _=_
  rw [hh]
  have h (x:α) : readPair v z (normalizedMonomial (n+1) (a x))=coeff u (a x) g*kernel (equalSpins n) u g := insert_monomial n u (a x) g
  simp_rw [h]
  unfold polyCoeff
  rw [sum_mul]
  apply sum_congr rfl;intro x _;ring

theorem poly_limit (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u) {γ:ℝ} (hg:0<γ) (hframe:FrameLower u γ) (a:α→ι→Option Axis) (w:α→ℂ)
    (hH:∀n:ℕ,0<n→(polynomial n a w)ᴴ=polynomial n a w)
    (hG:∀n:ℕ,0<n→∀v,gauss (geomLegs (equalSpins n)) v → gauss (geomLegs (equalSpins n)) (polynomial n a w*ᵥv)) :
    Tendsto (fun n:ℕ=>reading u (n+1) (polynomial (n+1) a w)) atTop (𝓝 (classical u a w)) := by
  have hE (n:ℕ) (g:SU2) : ‖polyCoeff u a w g-classical u a w*(base u g)^1‖ ≤ (0:ℝ)/(n+1:ℝ)+polyConstant ι w*radius g := by
    simpa only [pow_one,zero_div,zero_add] using poly_coeff_bound u a w g
  have hr:=ratio_limit u he hc hg hframe 1 (by norm_num) (fun _=>polyCoeff u a w) (fun _=>poly_cont u a w) (classical u a w) (C:=0) (D:=polyConstant ι w) (by norm_num) (polyConstant_nonneg ι w) hE
  obtain ⟨N,hN⟩:=eventual_ratio_rate u he hc hg hframe 1 (by norm_num) (fun _=>polyCoeff u a w) (fun _=>poly_cont u a w) (classical u a w) (C:=0) (D:=polyConstant ι w) (by norm_num) (polyConstant_nonneg ι w) hE
  apply hr.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (normalized_insert u (hN n hn).1 _ (hH (n+1) (Nat.succ_pos n)) (hG (n+1) (Nat.succ_pos n)) _ (insert_poly n u a w)).symm
#print axioms insert_poly
#print axioms poly_limit
end
end LQG.Geometry.GeneralCoherentPolynomial
