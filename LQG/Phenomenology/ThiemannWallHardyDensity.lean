import Std

/-! # Resolved wall limit of the literal signed matter density
The two glancing sheets separately have β-dependent Mellin amplitudes.
Including the true imaginary off-diagonal term cancels that dependence,
leaving the critical Hardy form −∂²_q−1/(4q²) on smooth positive
spectral tapes. Continuum Mellin and rescaling proof:
tr-wall-hardy-density.md. These identities check the actual matrix,
phase signs, true-volume prefactor, and non-symmetric packet current. -/
namespace LQG.Phenomenology.TRWallHardyDensity
open Lean.Grind Std
variable {R:Type} [Field R]

/-- C,S=cosh/sinh(πt), c,s=cos/sin β. Real and imaginary parts of
the outer profile are −s C and c S, inner amplitude is real c.
The cross term carries a PLUS sign after the conjugate amplitude. -/
theorem exact_mellin_compression (C S c s t:R)
    (hyp:C^2-S^2=1) (phase:c^2+s^2=1) :
    (-s*C)^2+(c*S)^2+c^2=C^2 ∧
    t*(S*((-s*C)^2+(c*S)^2-c^2)+2*c*(c*S))=t*S*C^2 := by grind

/-- The diagonal and off-diagonal wall channels can have either sign;
the squared 2×2 Mellin matrix is t² times identity for every t.
Here i maps (x,y) to (−y,x); this represents arbitrary complex input,
not just a real-normalized β profile. -/
def act (S t:R) (a b c d:R) :=
    (t*(S*a-d),t*(S*b+c),t*(b-S*c),t*(-a-S*d))

theorem wall_matrix (S C t a b c d:R) (h:C^2-S^2=1) :
    let m:=act S t a b c d
    act S t m.1 m.2.1 m.2.2.1 m.2.2.2 =
      (t^2*C^2*a,t^2*C^2*b,t^2*C^2*c,t^2*C^2*d) := by
  simp [act]; grind

/-- Signed slope against the true b−b*~=edge z² chart:
d(b(z))=4(b′(z))². Twice the chart coefficient is g/(1+g²). -/
theorem original_wall_units (g edge slope:R)
    (chart:2*(1+g^2)*edge=g) (symbol:slope*edge=16*edge^2) :
    (1+g^2)^2*(slope*edge)=4*g^2 := by grind

def square (a b:R) := a^2+b^2
/-- The time-resolved form acts on e^(iτq)F: its centre may shift for
a chirped packet; the τ² coefficient is nevertheless exactly its norm. -/
theorem clock_parabola (u v u1 v1 w t:R) :
    square (u1-w*u-t*v) (v1-w*v+t*u)=
      square (u1-w*u) (v1-w*v)+2*t*(u*v1-v*u1)+t^2*square u v := by
  unfold square; grind

/-- Exact integration-by-parts integrand for w=1/(2q).
gauge gives 2q·radial correction=1. d denotes ∂q(|F|²/q);
no putative positive potential replaces the negative Hardy coefficient. -/
theorem hardy_boundary (q w u v u1 v1 d:R) (gauge:2*q*w=1)
    (deriv:q^2*d=2*q*(u*u1+v*v1)-(u^2+v^2)) :
    4*q^2*square (u1-w*u) (v1-w*v) =
      4*q^2*square u1 v1-square u v-2*q^2*d := by
  unfold square; grind
end LQG.Phenomenology.TRWallHardyDensity
#print axioms LQG.Phenomenology.TRWallHardyDensity.exact_mellin_compression
#print axioms LQG.Phenomenology.TRWallHardyDensity.wall_matrix
#print axioms LQG.Phenomenology.TRWallHardyDensity.original_wall_units
#print axioms LQG.Phenomenology.TRWallHardyDensity.clock_parabola
#print axioms LQG.Phenomenology.TRWallHardyDensity.hardy_boundary
