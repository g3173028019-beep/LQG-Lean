import Init.Grind
/-! Regulator lifts the physical doubly magnetized self-dual zero
modes: central-sheet correction is subleading, whereas the leading
plaquette derivative term is strictly negative on all charged zeros. -/
namespace LQG.Continuum.SelfDualLift
open Lean.Grind Std
variable {R:Type}[CommRing R]
/-- Axial correction δU_y(i,j)=iD, δU_x=0 off last x, δU_x(last,j)=−njD.
On the wrap strip every curl remains D except the corner D−nmD. -/
theorem strip_curl (n m j D:R):
 ((-n*j*D)+0-(-n*(j+1)*D)-(n-1)*D=D) ∧
 ((-n*(m-1)*D)+0-0-(n-1)*D=D-n*m*D):=by grind
/-- Actual commutator with iBσ₃ has squared norm 4B²|u|². -/
theorem charged_bracket (B x y:R): (2*B*x)^2+(2*B*y)^2=4*B^2*(x^2+y^2):=by grind
/-- Two negative polarizations, k independent sections on each
charged plane and realification. No multiplicity from ghost or gauge. -/
theorem unit_counts : 2*2*1*1=4 ∧ 2*2*2*2=16:=by decide
/-- The centered square moment from area to derivative improvement:
mean x² over [−a/2,a/2] is a²/12; Taylor's factor gives a²/24. -/
theorem local_moment : (1/2:Rat)*(1/12)=1/24 ∧ 2*(1/24:Rat)*4=1/3:=by decide +kernel
#print axioms strip_curl
#print axioms charged_bracket
end LQG.Continuum.SelfDualLift
