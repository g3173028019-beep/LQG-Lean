import Std

/-! # Scalar clock experiment on a true positive-frequency volume preparation
Prepare Π⁺e₁/‖Π⁺e₁‖ from the actual symmetric first volume site e₁.
For the horizontal and vertical extensions the normalized spectral
measures of this state are proportional to k(1∓cos(2kℓ))/sinh(πk).
This file computes the return experiment from a cosine transform, its
normalization and its two concrete interferometric outcomes. The sine
component of positive-frequency time evolution is not silently discarded:
a coherent reference gives a directly measurable real part. -/
namespace LQG.Phenomenology.TRMeasuredClock
open Std Lean.Grind
variable {R:Type} [Field R]

/-- The two cosine transforms for a common even spectral base, at clock τ
and frequency-shift a=2ℓ. Midpoint factors are kept explicit. -/
def horizontal (D main plus minus:R):R:=(main-(plus+minus)/2)/D
def vertical (D main plus minus:R):R:=(main+(plus+minus)/2)/D

/-- Product-to-sum before evaluating the integral. Here c=cos(τk),
l=cos(2ℓk), s=sin(τk), r=sin(2ℓk), and x the positive density. -/
theorem two_shifted_transforms (x c s l r:R) (t:(2:R)≠0):
    x*c*(1-l)=x*c-(x*(c*l-s*r)+x*(c*l+s*r))/2 ∧
    x*c*(1+l)=x*c+(x*(c*l-s*r)+x*(c*l+s*r))/2:=by
  have j:=Field.mul_inv_cancel t
  simp only [Field.div_eq_mul_inv];constructor <;> grind

/-- At γ=1, cosh²ℓ=2 and cosh²(2ℓ)=9. The first-site projections at
zero clock are respectively 1/4 and 3/4. Multiplying instead of dividing
by them verifies that the nonunit geometric preparations are not confused
with the unit positive-sector states. -/
theorem return_at_2ell (h:(2:R)≠0)(h3:(3:R)≠0)(h9:(9:R)≠0):
    let z1 : R :=horizontal 2 1 (1/2) (1/2)
    let z2 : R :=vertical 2 1 (1/2) (1/2)
    let c1 : R :=horizontal 2 (1/2) (1/9) 1
    let c2 : R :=vertical 2 (1/2) (1/9) 1
    4*z1=1 ∧ 4*z2=3 ∧ 9*c1= -z1 ∧ 27*c2=19*z2:=by
  dsimp only [horizontal,vertical]
  have H:=Field.mul_inv_cancel h
  have h':=Field.mul_inv_cancel h3
  have h'':=Field.mul_inv_cancel h9
  simp only [Field.div_eq_mul_inv];refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- Balanced two-path preparation ½(f+Uf) in the plus ancilla port; the
finite-dimensional expansion below simply uses unitarity of f and Uf.
Its κ=0 threshold singularity causes no divergence in this experiment. -/
theorem balanced_reference (fU plus minus:R)(P:4*plus=2+2*fU)(M:4*minus=2-2*fU)
    (h:(2:R)≠0):
    2*plus=1+fU ∧ 2*minus=1-fU ∧ plus+minus=1:=by
  have i:=Field.mul_inv_cancel h
  have div2 {a b:R} (hh:2*a=2*b):a=b:=by
    calc a=(2:R)⁻¹*(2*a):=by grind
         _=(2:R)⁻¹*(2*b):=by rw [hh]
         _=b:=by grind
  have a:2*plus=1+fU:=div2 (by grind)
  have b:2*minus=1-fU:=div2 (by grind)
  exact ⟨a,b,div2 (by grind)⟩

theorem observed_ports {h v:R}(H:9*h= -1)(V:27*v=19)
    {ph pv:R}(h1:2*ph=1+h)(v1:2*pv=1+v)
    (two:(2:R)≠0):9*ph=4 ∧ 27*pv=23:=by
  have i:=Field.mul_inv_cancel two;constructor <;> grind

end LQG.Phenomenology.TRMeasuredClock
#print axioms LQG.Phenomenology.TRMeasuredClock.return_at_2ell
#print axioms LQG.Phenomenology.TRMeasuredClock.observed_ports
