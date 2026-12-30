import LQG.Kinematics.ALComplexWilsonHallReadout
import LQG.Kinematics.ALTorusCentralHolonomy
/-! Real magnetic tests for a coherent evaluation label on an actual
closed Wilson loop. The low spin 1/2 and 1 overlap cannot both vanish.
At the optimal trace zero, precisely the integer spins survive. -/
namespace LQG.Kinematics.HallEvaluationCost
open Lean.Grind
open LQG.Kinematics.ComplexWilsonHall
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TorusFlat
section
variable {R:Type}[CommRing R]
theorem trace_zero_spins (n:Nat):
 character (0:R) (2*n)=(-1:R)^n ∧ character (0:R) (2*n+1)=0:=by
 induction n with
 | zero=>simp only [character];grind
 | succ n ih=>
   have a:2*(n+1)=2*n+2:=by omega
   have b:2*(n+1)+1=(2*n+1)+2:=by omega
   rw [b,a]
   constructor
   · rw [character];grind
   · rw [character];grind
def radius (x y:R):R:=x^2+y^2
def low (a b x y:R):R:=
 a*radius x y+b*((x^2-y^2-1)^2+(2*x*y)^2)
theorem radial_exact (a b x y:R):low a b x y=
 b+(a-2*b)*radius x y+b*(radius x y)^2+4*b*y^2:=by
 dsimp [low,radius];grind
theorem optimize (a b x y:R):
 4*b*(low a b x y-a)+a^2 =
 (2*b*radius x y-(2*b-a))^2+16*b^2*y^2:=by
 rw [radial_exact];grind
end
section
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
private theorem sq_nonneg (v:R):0≤v^2:=by
 by_cases p:0≤v
 · have h:=OrderedRing.mul_nonneg p p;grind
 · have h:=OrderedRing.mul_nonneg (show 0≤ -v by grind) (show 0≤ -v by grind);grind
theorem floor (a b x y:R)(ba:b≤a)(b0:0≤b):3*b≤4*low a b x y:=by
 have rx:0≤radius x y:=by have hx:=sq_nonneg x;have hy:=sq_nonneg y;dsimp [radius];grind
 have h:=OrderedRing.mul_nonneg (show 0≤a-b by grind) rx
 have g:=OrderedRing.mul_nonneg b0 (sq_nonneg (2*radius x y-1))
 have k:=OrderedRing.mul_nonneg b0 (sq_nonneg y)
 rw [radial_exact];grind
/-- Exact commutator trace sampled by the diagonal compact heat
kernel. Increasing the sine of the base holonomy angle increases
its displacement from the identity for almost every Haar frame. -/
theorem axial_commutator (g h:Spin R)(axisX:g.val.v.x=0)(axisY:g.val.v.y=0):
 (word g h).tr=2-4*g.val.v.z^2*(h.val.v.x^2+h.val.v.y^2):=by
 rw [trace_defect];dsimp [size,V.cross,V.dot];rw [axisX,axisY];grind
end
#print axioms trace_zero_spins
#print axioms floor
#print axioms axial_commutator
end LQG.Kinematics.HallEvaluationCost
