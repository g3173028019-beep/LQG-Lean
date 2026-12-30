import Std
namespace LQG.Geometry.TetraEnergyWindow
open Lean.Grind
variable {R : Type} [CommRing R]
abbrev V (S : Type) := S × S × S
def mv (a b c d e f : R) (x : V R) : V R :=
  (a*x.1+d*x.2.1+e*x.2.2, d*x.1+b*x.2.1+f*x.2.2, e*x.1+f*x.2.1+c*x.2.2)
def tr (a b c:R) : R := a+b+c
def s2 (a b c d e f:R) : R := a*b+a*c+b*c-d*d-e*e-f*f
def de (a b c d e f:R) : R := a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d
def ch (a b c d e f z:R) : R := z^3-tr a b c*z^2+s2 a b c d e f*z-de a b c d e f
/-- Vector Cayley-Hamilton certificate for the non-diagonal coherent tetrahedral Gram symbol. -/
theorem symbol_annihilates (a b c d e f : R) (x : V R) :
  let g:=mv a b c d e f
  let r:=tr a b c
  let s:=s2 a b c d e f
  let t:=de a b c d e f
  let y:=g x
  let z:=g y
  let w:=g z
  w.1-r*z.1+s*y.1-t*x.1=0 ∧
  w.2.1-r*z.2.1+s*y.2.1-t*x.2.1=0 ∧
  w.2.2-r*z.2.2+s*y.2.2-t*x.2.2=0 := by
  dsimp [mv,tr,s2,de]; refine ⟨?_,?_,?_⟩ <;> grind
theorem diagonal_filter (a b c z : R) :
  ch a b c 0 0 0 z=(z-a)*(z-b)*(z-c) := by dsimp [ch,tr,s2,de]; grind
/-- Mass-weighted embedding: the residual has separate stiffness and mass defects. -/
theorem resolvent_residual (st stiff0 mass mass0 lap : R) (h:stiff0=mass0*lap) :
  st-mass*lap=(st-stiff0)-(mass-mass0)*lap := by grind
#print axioms symbol_annihilates
#print axioms diagonal_filter
end LQG.Geometry.TetraEnergyWindow
