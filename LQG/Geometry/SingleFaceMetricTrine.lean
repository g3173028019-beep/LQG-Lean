import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.SingleFaceMetricTrine
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R:Type} [CommRing R]

def bigWedge (j g:R):R:=(j*(j+1))*((3*j-1)*(3*j))-g^2-g
/-- Actual inverse-volume length inputs for the edge touching the distinguished
large face. For two other small faces see LargeFaceMatterReadout.wedge_channels. -/
theorem large_edge_channels (j:R):
 bigWedge j (-3*j^2+2*j)=18*j^3-4*j^2-2*j ∧
 bigWedge j (-3*j^2)=6*j^3 := by
 dsimp [bigWedge];constructor <;> grind

/-- Sum of three physically compared trine edge effects; all sqrt(3) terms
cancel after the full shared triangle is used, rather than omitting one edge. -/
theorem trine (ax az bx bz r:R) (hr:r^2=3):
  (2*ax)*(2*bx)+(-ax+r*az)*(-bx+r*bz)+(-ax-r*az)*(-bx-r*bz)
  =6*(ax*bx+az*bz) := by grind
theorem end_colors (n f:R): (1-n)*f+n*(1-f)=n+f-2*n*f := by grind
#print axioms large_edge_channels
#print axioms trine
end LQG.Geometry.SingleFaceMetricTrine
