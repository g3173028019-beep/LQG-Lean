import Std.Tactic
/-! The polar-phase current in the physical, one-circle SU(2)
gauge-invariant character space is not a postulated sign operator.
It is the commutator of the actual Wilson trace with the integer
order extracted from a transverse AL area squared. -/
namespace LQG.Kinematics.WilsonAreaPhase
open Lean.Grind
abbrev Seq (R:Type):=Nat→R
section
variable {R:Type}[CommRing R]
def index : Nat→R
 | 0=>0
 | n+1=>index n+1
def up (f:Seq R):Seq R
 | 0=>0
 | n+1=>f n
def down (f:Seq R):Seq R:=fun n=>f (n+1)
def hol (f:Seq R):Seq R:=fun n=>up f n+down f n
def skew (f:Seq R):Seq R:=fun n=>up f n-down f n
def orderOp (f:Seq R):Seq R:=fun n=>index n*f n
def vac (f:Seq R):Seq R
 | 0=>f 0
 | n+1=>0
theorem physical_readout (f:Seq R)(n:Nat):
 orderOp (hol f) n-hol (orderOp f) n=skew f n ∧
 orderOp (skew f) n-skew (orderOp f) n=hol f n:=by
 cases n <;> simp only [orderOp,hol,skew,up,down,index] <;>grind
theorem contact (f:Seq R)(n:Nat):
 hol (skew f) n-skew (hol f) n=2*vac f n:=by
 cases n <;> simp only [hol,skew,up,down,vac] <;>grind
theorem circle_radius (f:Seq R)(n:Nat):
 hol (hol f) n-skew (skew f) n=4*f n-2*vac f n:=by
 cases n <;> simp only [hol,skew,up,down,vac] <;>grind
theorem from_area (n:Nat):
 (index n+1:R)^2=1+index n*(index n+2):=by grind
/-- At fixed non-real boost r, the peak of the physical magnetic
weight is n=2r/s; one-index overlap costs precisely s/8 in the
normalized coherent vector convention. These polynomial identities
precede the Gaussian/Haar asymptotics, which are in the analysis. -/
theorem peak (s r n:R):
 s*(-s*n^2+4*n*r)=4*r^2-(s*n-2*r)^2:=by grind
theorem overlap (n c k:R):
 2*((n-c)^2+(n+k-c)^2)=(2*(n-c)+k)^2+k^2:=by grind
theorem polar_noise (v:R):
 1+v^2-2*v=(1-v)^2 ∧ 1-v^2=(1-v)*(1+v):=by grind
end
#print axioms physical_readout
#print axioms contact
#print axioms circle_radius
#print axioms overlap
end LQG.Kinematics.WilsonAreaPhase
