import LQG.Kinematics.WilsonGraphFrame
/-! A true matter reference rotates the kick itself at its midpoint;
it is not equivalent to averaging bare flux axes in a singlet state.
The local axial stabilizer and the nonconstant rotation's exact
Sobolev Fourier-band defect are included. -/
namespace LQG.Kinematics.GaussCovariantTriadFrames
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier
section
variable {G:Type}[One G][Mul G][Inv G][Laws G]
def lab (a U b:G):G:=a*U*b⁻¹
theorem relational_kick (a r b U V g:G):
 lab a U r*(r*g*r⁻¹)*lab r V b=lab a (U*g*V) b:=by
 simp only [lab,Laws.assoc,inv_left]
theorem dressed_invariant (a b U ga gb:G):
 (ga*a)⁻¹*(ga*(a*U*b⁻¹)*gb⁻¹)*(gb*b)=U:=by
 simp only [inv_mul,Laws.assoc,inv_left,Laws.inverseL,Laws.unitR]
end
variable {R:Type}[CommRing R]
def axle (u:V R):Q R:=⟨0,u⟩
theorem actual_halfturn (u x:V R)(unit:u.dot u=1):
 (((axle u).prod ⟨0,x⟩).prod (axle u).bar).v =
 (V.scale (2*(u.dot x)) u).plus x.neg:=by
 apply V.ext <;>
   dsimp [axle,Q.prod,Q.bar,V.dot,V.scale,V.plus,V.neg,V.cross] at * <;>grind
theorem fixed_halfturn (u x:V R)(unit:u.dot u=1)
 (cancel:∀a b:R,2*a=2*b→a=b)
 (fixed:(((axle u).prod ⟨0,x⟩).prod (axle u).bar).v=x):
 x=V.scale (u.dot x) u:=by
 rw [actual_halfturn u x unit] at fixed
 have xx:=congrArg V.x fixed;have yy:=congrArg V.y fixed;have zz:=congrArg V.z fixed
 apply V.ext <;>apply cancel <;>dsimp [V.scale,V.plus,V.neg] at * <;>grind

/-- With A=1+|k+m|² and B=1+|k|² this is the exact Fourier entry
for the H⁶ covariance mismatch, after multiplying by A³ B³. -/
theorem fourier_mismatch (A B:R):
 A^6-B^6=(A-B)*(A^5+A^4*B+A^3*B^2+A^2*B^3+A*B^4+B^5):=by grind
theorem shift_band (k m:V R):
 (1+(k.plus m).dot (k.plus m))-(1+k.dot k) =2*(k.dot m)+m.dot m:=by
 dsimp [V.plus,V.dot];grind
#print axioms relational_kick
#print axioms dressed_invariant
#print axioms fixed_halfturn
#print axioms fourier_mismatch
end LQG.Kinematics.GaussCovariantTriadFrames

