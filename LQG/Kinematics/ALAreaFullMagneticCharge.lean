import Std.Tactic
/-! A finite menu of actual normal-germ AL area probes on a
fixed colored graph measures the *full* local matter Casimir,
not merely its central character. Matrix elements below allow
arbitrary complex off-diagonal responses of the chosen states:
polarization does not suppose the different areas commute. -/
namespace LQG.Kinematics.LocalMagneticCharge
open Lean.Grind
variable {R:Type}[CommRing R]
structure Entry (R:Type) where
 background:R
 first:R
 second:R
 aa:R
 bb:R
 ab:R
 ba:R
/-- For signed options s,t=±1 this is the matrix coefficient of
four times squared local area of J_rest + s J_i + t J_j. -/
def surface (e:Entry R)(s t:R):R:=
 e.background+s*e.first+t*e.second+s*s*e.aa+t*t*e.bb+s*t*e.ab+t*s*e.ba
def fourcut (e:Entry R):R:=surface e 1 1-surface e 1 (-1)-surface e (-1) 1+surface e (-1) (-1)
theorem pair_read (e:Entry R):fourcut e=4*(e.ab+e.ba):=by dsimp [fourcut,surface];grind
def sum (f:I→R): List I→R | []=>0 | i::xs=>f i+sum f xs
/-- The ordered cross entries need not be equal (if evaluated
off-diagonal); their anticommutator is exactly what the Casimir
requires. Each full-surface reading uses its own unaffected rest. -/
theorem read_many (xs:List I)(signals:I→Entry R):
 sum (fun i=>fourcut (signals i)) xs=
 4*sum (fun i=>(signals i).ab+(signals i).ba) xs:=by
 induction xs with
 | nil=>dsimp [sum];grind
 | cons x xs h=>dsimp only [sum];rw [pair_read,h];grind
def charge (privateSquares:R)(xs:List I)(u:I→Entry R):R:=
 privateSquares+sum (fun i=>(u i).ab+(u i).ba) xs
theorem reconstruct (privateSquares:R)(xs:List I)(u:I→Entry R):
 4*charge privateSquares xs u=4*privateSquares+sum (fun i=>fourcut (u i)) xs:=by
 rw [read_many];dsimp [charge];grind
/-- A pair with a fictitious dual spin is redundant in the
recoupling-algebra proof on any fixed total-charge eigenspace:
J_i·J_virtual = −J_i²−sum_{j≠i} J_i·J_j. -/
theorem anchor_redundant (diagonal mixed:R)(xs:List I)(pair:I→R)
 (gauss:diagonal+sum pair xs+mixed=0):mixed= -diagonal-sum pair xs:=by grind
#print axioms pair_read
#print axioms reconstruct
end LQG.Kinematics.LocalMagneticCharge
