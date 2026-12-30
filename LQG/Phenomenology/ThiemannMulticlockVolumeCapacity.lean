import Std

/-! # Two genuine volume inspections across the two bounces
At fixed separation U their common semiclassical acceptance is the
overlap of two actual b'(z) lobes. The two crossing sheets exchange
order only beyond the true bounce-to-bounce time. This module verifies
the bare rational velocity order, the complete square-root saddle
denominator and sign, including the exact all-γ quadratic cusp factor.
The coherent-frame trace limit and the physical instrument are given
in tr-multiclock-volume-capacity.md. -/
namespace LQG.Phenomenology.TRMulticlockVolumeCapacity
open Lean.Grind Std
variable {R:Type} [Field R]

def den (g s:R) := 1+g^2+g^2*s^2
def cross (g x y:R) := g*x*den g y-g*y*den g x

/-- Exact, before division by the two positive original denominators.
For y>x the sign changes precisely when the product xy equals the
squared sinh at the cosmological bounce. -/
theorem source_branch (g x y:R) :
    cross g x y=g*(y-x)*(g^2*x*y-(1+g^2)) := by
  unfold cross den; grind

/-- Full upper/lower sheet mixed product in central coordinates:
h,H are sinh/cosh(U/2); s,S are sinh/cosh distance from centre. -/
theorem wall_product (h H s S:R) (a:H^2=1+h^2) (b:S^2=1+s^2) :
    (h*S-H*s)*(h*S+H*s)=h^2-s^2 ∧
    (h*S-H*s)^2+(h*S+H*s)^2=2*(h^2+(1+2*h^2)*s^2) := by grind

/-- The entire true integrand of the emerging centre defect after
v=sinh²(distance)/δ. Even powers only in the smooth denominator;
the numerator carries both the vanishing factors, not just δ. -/
theorem exact_central_defect (g h H s S δ:R)
    (a:H^2=1+h^2) (b:S^2=1+s^2) (delta:g^2*δ=g^2*h^2-(1+g^2)) :
    cross g (h*S-H*s) (h*S+H*s)=2*g^3*H*s*(δ-s^2) ∧
    den g (h*S-H*s)*den g (h*S+H*s)=
      (1+g^2)^2 + 2*(1+g^2)*g^2*(h^2+(1+2*h^2)*s^2)
        +g^4*(h^2-s^2)^2 := by
  have p:=wall_product h H s S a b
  constructor
  · rw [source_branch]; grind
  · unfold den; grind

/-- Critical coefficient in clock separation U (not δ), in cleared
normalization before division by π. C²−S²=1 and γ²S²=1+γ² fix
the *actual* bounce, independent of extension β. -/
theorem cusp_scale (g S C:R) (a:C^2=1+S^2) (b:g^2*S^2=1+g^2) :
    g^2*C^2=1+2*g^2 ∧
    g^2*(g^3*C*(S*C)^2)=(g*C)^3*(1+g^2) := by grind

section Order
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem strict_swap (g x y:R) (hg:0<g) (hxy:x<y) :
    0<cross g x y ↔ 1+g^2<g^2*x*y := by
  have hy:0<y-x := by grind
  have hp:=OrderedRing.mul_pos hg hy
  rw [source_branch]
  constructor
  · intro h
    by_cases k : 1+g^2<g^2*x*y
    · exact k
    · have kn:g^2*x*y-(1+g^2)≤0 := by grind
      have kp:0≤g*(y-x) := by grind
      have hh:=OrderedRing.mul_le_mul_of_nonneg_left kn kp
      grind
  · intro h
    have kn:0<g^2*x*y-(1+g^2) := by grind
    exact OrderedRing.mul_pos hp kn
end Order
end LQG.Phenomenology.TRMulticlockVolumeCapacity
#print axioms LQG.Phenomenology.TRMulticlockVolumeCapacity.exact_central_defect
#print axioms LQG.Phenomenology.TRMulticlockVolumeCapacity.cusp_scale
#print axioms LQG.Phenomenology.TRMulticlockVolumeCapacity.strict_swap
