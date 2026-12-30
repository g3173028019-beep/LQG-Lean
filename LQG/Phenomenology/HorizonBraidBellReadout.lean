import Std
/-! Finite, framed doublet fidelity readout on two actual SU(2)_k cap
spaces. The true link-basis Pauli signs on the dual are essential.
See horizon-bulk-braid-bell.md for the geometric operation and domains. -/
namespace LQG.Phenomenology.HorizonBraidBellReadout
open Std Lean.Grind
variable {R:Type} [CommRing R]
def geom (r:R):Nat→R
| 0=>0
| n+1=>geom r n+r^n
theorem telescope (r:R)(n:Nat): (r-1)*geom r n=r^n-1:=by
  induction n with
  | zero=>simp [geom] <;> grind
  | succ n ih=>simp only [geom,Semiring.pow_succ];grind
/-- Removing the first and second Fourier modes of the actual cyclic
pure windings needs both inverses. Order two is NOT covered. -/
theorem cyclic_moments (r p v:R)(n:Nat)(per:r^n=1)(per₂:(r*r)^n=1)
    (inv:(r-1)*p=1)(inv₂:(r*r-1)*v=1):geom r n=0 ∧ geom (r*r) n=0:=by
  have h:=telescope r n
  have k:=telescope (r*r) n
  rw [per] at h;rw [per₂] at k
  constructor
  · calc
      geom r n = ((r-1)*p)*geom r n :=by rw [inv];grind
      _ = p*((r-1)*geom r n) :=by grind
      _ = 0 :=by rw [h];grind
  · calc
      geom (r*r) n = ((r*r-1)*v)*geom (r*r) n :=by rw [inv₂];grind
      _ = v*((r*r-1)*geom (r*r) n) :=by grind
      _ = 0 :=by rw [k];grind
/-- Four times the axial variances. The unnormalized weights of the
one and two true random winding paths are 1-3*l^2 and 2. -/
theorem chirality_axis_quadrature (l:R):
  (1-3*l^2)*2+2*(1+l^2)=4*(1-l^2) ∧
  (1-3*l^2)*0+2*(2*(1-l^2))=4*(1-l^2) ∧
  (1-3*l^2)+2=3*(1-l^2):=by constructor <;> first | grind | (constructor <;> grind)
def xx (f:Bool→Bool→R)(a b:Bool):R:=f (!a) (!b)
def yyDual (f:Bool→Bool→R)(a b:Bool):R:=if a=b then f (!a) (!b) else -(f (!a) (!b))
def zz (f:Bool→Bool→R)(a b:Bool):R:=if a=b then f a b else -f a b
def fourBellMinusId (f:Bool→Bool→R)(a b:Bool):R:=
  if a=b then 2*(f false false+f true true)-f a b else -f a b
theorem calibrated_two_qubit_response (f:Bool→Bool→R)(a b:Bool):
    xx f a b + yyDual f a b + zz f a b = fourBellMinusId f a b:=by
  cases a <;> cases b <;> simp [xx,yyDual,zz,fourBellMinusId] <;> grind
end LQG.Phenomenology.HorizonBraidBellReadout
#print axioms LQG.Phenomenology.HorizonBraidBellReadout.cyclic_moments
#print axioms LQG.Phenomenology.HorizonBraidBellReadout.calibrated_two_qubit_response
