import Std

/-! # One negative direction of the original vertically projected density
The true weight d=(1+g)(1−cosθ)(cosθ−ξ) is the negative *square*
of a simple-pole disk multiplier T. Multiplication transports the
entire two-sheet current to a positive Dirichlet sum except one trace
functional η. Both its coefficient and the finite-dimensional negative
index obstruction are checked here. Entire source theorem and actual
normalizable wall-corrected states: tr-vertical-negative-index.md. -/
namespace LQG.Phenomenology.TRVerticalNegativeIndex
open Lean.Grind Std
variable {R:Type} [Field R]
def norm (u v:R):R:=u^2+v^2
def flux (u v du dv:R):R:=u*dv-v*du

/-- Product derivative identity for arbitrary complex amplitudes and
tangent derivatives on the *original* circle. -/
theorem current_product (u v du dv h j dh dj:R) :
    flux (u*h-v*j) (u*j+v*h) (du*h+u*dh-dv*j-v*dj) (du*j+u*dj+dv*h+v*dh)=
      norm u v * flux h j dh dj + norm h j * flux u v du dv := by
  unfold norm flux; grind

/-- Original low tape rows supply this completed-square defect, with
NO remaining F₀ term. A=1+g and Aξ=g−1. p, p₂ are the first two
coefficients of [(1−z)√(1−2ξz+z²)]⁻¹. Inputs h₁,h₂ are extracted
from h=η+2zF/[(1−z)√(...)]. Working on real components suffices. -/
theorem rank_one (g A ξ p p₂ η F₀ F₁ h₁ h₂ E higher:R)
    (Adef:A=1+g) (relation:A*ξ=g-1) (pdef:p=1+ξ)
    (p₂def:2*p₂=1+2*ξ+3*ξ^2)
    (h₁def:h₁=2*F₀-η*p) (h₂def:h₂=2*F₁+2*p*F₀-η*p₂)
    (current:4*E=A*(4*F₁^2+4*higher-η^2)+η*(4*g*h₁-2*A*h₂)) :
    4*A*E=A^2*((2*F₁-η)^2+4*higher)-4*g*(g+2)*η^2 := by grind

section Index
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Real-symmetric negative eigenvectors cannot span a plane on
which only one linear trace can spoil positivity. The complex
statement in this conjugation-invariant theory follows by realification
of its real eigenspaces. -/
theorem no_negative_plane (l m e f:R) (hl:l<0) (hm:m<0)
    (zeroTrace : ∀ a b:R, a*e+b*f=0 → 0≤a^2*l+b^2*m) : False := by
  by_cases he:e=0
  · have h:=zeroTrace 1 0 (by grind);grind
  · have a:=zeroTrace f (-e) (by grind)
    have nn:=OrderedRing.sq_nonneg (a:=f)
    have ne:=OrderedRing.sq_nonneg (a:=e)
    have ep:0<e^2 := by grind
    have n : f^2*l≤0 := by
      have ll:l≤0:=by grind
      have v:=OrderedRing.mul_le_mul_of_nonneg_left ll nn;grind
    have v:=OrderedRing.mul_pos ep (show 0< -m by grind)
    grind

/-- Disjoint one-sided glancing pulses carry a fixed trace correction
each but require only linearly growing squared energy. Normalize
their sum by its measured correction before testing the density.
Neither normalization nor the sign follows if the bump functions
are placed on top of one another. -/
theorem normalized_bumps (b c m n e A neg:R) (hb:0<b) (hm:0<m)
    (hc:0≤c) (hA:0<A) (tr:b*m≤n) (cost:e≤c*m)
    (enough:A*c<neg*(b^2*m)) (hn:0<neg) :
    A*e<neg*n^2 := by
  have bm := OrderedRing.mul_pos hb hm
  have p : 0≤n+b*m := by grind
  have mul:=OrderedRing.mul_nonneg p (show 0≤n-b*m by grind)
  have m1:=OrderedRing.mul_pos (show 0<neg*(b^2*m)-A*c by grind) hm
  have m2:=OrderedRing.mul_nonneg (show 0≤neg by grind) mul
  have m3:=OrderedRing.mul_le_mul_of_nonneg_left cost (show 0≤A by grind)
  grind
end Index
end LQG.Phenomenology.TRVerticalNegativeIndex
#print axioms LQG.Phenomenology.TRVerticalNegativeIndex.current_product
#print axioms LQG.Phenomenology.TRVerticalNegativeIndex.rank_one
#print axioms LQG.Phenomenology.TRVerticalNegativeIndex.no_negative_plane
#print axioms LQG.Phenomenology.TRVerticalNegativeIndex.normalized_bumps
