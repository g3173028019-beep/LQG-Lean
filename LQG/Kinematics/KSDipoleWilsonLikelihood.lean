import Std.Tactic

/-! True rank-three midpoint in the quaternion configuration space of
the oriented unmarked dipole. All entries are the actual displayed
vectors multiplied by their common normalization. -/
namespace LQG.Kinematics.KS.DipoleWilsonLikelihood

def e (i k : Fin 4) : Int := if i=k then 1 else 0
def mid (i k : Fin 4) : Int := 4*e i k-1
def opp (i k : Fin 4) : Int := 2*e i k-1

def dot (a b : Fin 4 → Int) : Int :=
  a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3
def coordSum (a : Fin 4 → Int) : Int := a 0+a 1+a 2+a 3

/-- Columns of 2I−J and 4I−J represent, respectively, the opposite
handed unit frame (denominator 2) and tetrahedral midpoint
(denominator sqrt 12). The midpoint lies in the common hyperplane. -/
theorem midpoint_actual (i j : Fin 4) :
    coordSum (mid i)=0 ∧
    dot (opp i) (opp j)=(if i=j then 4 else 0) ∧
    dot (mid i) (mid j)=(if i=j then 12 else -4) ∧
    dot (mid i) (e i)=3 ∧
    dot (mid i) (opp i)=6 := by
  revert i j
  decide +kernel

/-- Reflection through the common tetrahedral hyperplane fixes each
midpoint vector, not merely its Gram matrix. -/
theorem reflection_fixes_mid (i k : Fin 4) :
    dot (mid i) (opp k)=2*mid i k := by
  revert i k
  decide +kernel

end LQG.Kinematics.KS.DipoleWilsonLikelihood
