import Std.Tactic
/-! The physical m=1 torus sector on the unit SU(2) three-sphere.
In Hopf radius x=r² the Haar marginal is dx. Rodrigues IBP gives
the half-power derivative multiplier and beta-integral recurrences
below, not arbitrary spectral weights. This checks their exact
product, its normalized square and the full finite-cutoff law. -/
namespace LQG.Kinematics.HopfMagneticTail
open Lean.Grind
variable {R:Type} [Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def level : Nat→R | 0=>1 | n+1=>level n+2
theorem positive (n:Nat):0<(level n:R):=by induction n with | zero=>dsimp [level];grind | succ n h=>dsimp [level];grind
def phase : Nat→R | 0=>1 | n+1=> -phase n
theorem phase_sq (n:Nat):(phase n:R)*phase n=1:=by induction n with | zero=>dsimp [phase];grind | succ n h=>dsimp [phase];grind
/-- d^n(x^-1/2)/n!, after removing x^-n-1/2. -/
def powerFactor:Nat→R | 0=>1 | n+1=> -(powerFactor n*level n*((level n+1)⁻¹))
/-- Integral of x^(1/2)(1-x)^n dx. -/
def betaFactor:Nat→R | 0=>2*(3:R)⁻¹ | n+1=> betaFactor n*(level n+1)*((level n+4)⁻¹)
def moment (n:Nat):R:=powerFactor n*betaFactor n
theorem moment_step (n:Nat):moment (n+1)*(level n+4)= -(moment n*level n:R):=by
 have p:=positive (R:=R) n
 have i:=Field.mul_inv_cancel (show (level n+1:R)≠0 by grind)
 have j:=Field.mul_inv_cancel (show (level n+4:R)≠0 by grind)
 dsimp [moment,powerFactor,betaFactor];grind
theorem projected (n:Nat):moment n*level n*(level n+2)=2*(phase n:R):=by
 induction n with
 | zero=>dsimp [moment,level,powerFactor,betaFactor,phase];have i:=Field.mul_inv_cancel (show (3:R)≠0 by grind);grind
 | succ n h=>
   have b:=moment_step (R:=R) n
   dsimp only [level,phase];grind
def prob (n:Nat):R:=(level n+1)*moment n*moment n
def tail (n:Nat):R:=(level n)⁻¹*(level n)⁻¹
theorem prob_scaled (n:Nat):prob n*(level n*level n)*((level n+2)*(level n+2))=4*(level n+1:R):=by
 have a:=projected (R:=R) n;have b:=phase_sq (R:=R) n
 have c:=congrArg (fun t:R=>t*t) a
 dsimp [prob];grind
theorem drop (n:Nat):(prob n:R)=tail n-tail (n+1):=by
 have p:=positive (R:=R) n
 have i:=Field.mul_inv_cancel (show (level n:R)≠0 by grind)
 have j:=Field.mul_inv_cancel (show (level n+2:R)≠0 by grind)
 have e:=congrArg (fun t:R=>t*((level n)⁻¹*(level n)⁻¹)*((level n+2)⁻¹*(level n+2)⁻¹)) (prob_scaled (R:=R) n)
 dsimp only [tail,level];grind
def massTo:Nat→R | 0=>0 | n+1=>massTo n+prob n
theorem finiteMass (n:Nat):(massTo n:R)=1-tail n:=by
 induction n with
 | zero=>dsimp [massTo,tail,level];have i:=Field.mul_inv_cancel (show (1:R)≠0 by grind);grind
 | succ n h=>rw [massTo,h,drop];grind
def areaSquared (n:Nat):R:=level n*(level n+2)*(4:R)⁻¹
theorem energy_atom (n:Nat):
 2*(prob n*areaSquared n)=(level n)⁻¹+(level n+2:R)⁻¹:=by
 have p:=positive (R:=R) n
 have i:=Field.mul_inv_cancel (show (level n:R)≠0 by grind)
 have j:=Field.mul_inv_cancel (show (level n+2:R)≠0 by grind)
 have k:=Field.mul_inv_cancel (show (4:R)≠0 by grind)
 have w:=drop (R:=R) n
 dsimp only [tail,level] at w
 dsimp [areaSquared];grind
#print axioms projected
#print axioms finiteMass
#print axioms energy_atom
end LQG.Kinematics.HopfMagneticTail
