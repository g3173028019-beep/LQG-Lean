import Std.Tactic
/-! Exact eight flat rectangular three-torus winding branches for
a pair of genuine fundamental sources. For each real displacement
in one period, enumerate *every* even/odd wrap, not just the
nearest two candidate lengths. -/
namespace LQG.Kinematics.TorusCenterBands
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def wind (L:R):Nat→R|0=>0|n+1=>wind L n+L
theorem positive (L:R)(p:0≤L)(k:Nat):0≤wind L k:=by
 induction k with
 | zero=>dsimp [wind];grind
 | succ k ih=>dsimp only [wind];grind
theorem square_mono (a b:R)(ha:0≤a)(ab:a≤b):a^2≤b^2:=by
 have h:=OrderedRing.mul_nonneg (show 0≤b-a by grind) (show 0≤b+a by grind)
 grind
theorem bands (L x:R)(lo:0≤x)(hi:x≤L)(k:Nat):
 x^2≤(x+2*wind L k)^2 ∧ x^2≤(x-2*L-2*wind L k)^2 ∧
 (L-x)^2≤(x+L+2*wind L k)^2 ∧ (L-x)^2≤(x-L-2*wind L k)^2:=by
 have pos:=positive L (show 0≤L by grind) k
 have a:=square_mono x (x+2*wind L k) lo (by grind)
 have b:=square_mono x (2*L+2*wind L k-x) lo (by grind)
 have c:=square_mono (L-x) (x+L+2*wind L k) (by grind) (by grind)
 have d:=square_mono (L-x) (L+2*wind L k-x) (by grind) (by grind)
 grind
def coord (p:Bool)(L x:R):R:=if p then L-x else x
theorem period_permutation (p:Bool)(L x:R):coord p L (L-x)=coord (!p) L x:=by
 cases p <;>dsimp [coord] <;>grind
theorem crossing (L x y:R)(p:0<L):
 (L-x)^2+y=x^2+y ↔ 2*x=L:=by
 constructor
 · intro eq
   have z:L*(L-2*x)=0:=by grind
   by_cases h:2*x=L
   · exact h
   · have z':L-2*x≠0:=by grind
     grind
 · intro eq;grind
theorem uncharged_pythagoras (a b c:R):
 (3/4:R)^2*(a^2+b^2+c^2)=((3/4)*a)^2+((3/4)*b)^2+((3/4)*c)^2:=by grind
#print axioms bands
#print axioms crossing
#print axioms period_permutation
end LQG.Kinematics.TorusCenterBands
