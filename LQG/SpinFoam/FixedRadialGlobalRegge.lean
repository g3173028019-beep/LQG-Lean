import Std.Tactic
/-! Finite bookkeeping for true fixed-radial global coherent shape
stationary points. The companion proves the actual gauge-reduced
nondegeneracy and orientation interference sieve analytically. -/
namespace LQG.SpinFoam.FixedRadialGlobalRegge
open Lean.Grind Std

/-- 24 local vertices each have 4 relative SL2C variables and
10 CP1 spinors. The 36 actual internal side tetrahedra have
8 raw coherent angular coordinates minus 3 rotations. -/
theorem reduced_dimension :
    (24*(4*6+10*2)+36*(4*2-3):Nat)=1236 := by decide

theorem raw_measure_power :
    (24*10+36*4:Nat)=384 := by decide

theorem stationary_power :
    (-(1236/2)+384:Int)= -234 := by decide

/-- At fixed peripheral squared spokes s, the one unknown
longitudinal length S is fixed infinitesimally by its true area
derivative (s-2S), nonzero in the regular geometric regime. -/
theorem longitudinal_linear_rigidity (s S d:Int)
    (hs:0<s-2*S) (h:(s-2*S)*d=0): d=0 := by
  by_cases hd:d=0
  · exact hd
  · by_cases hp:0<d
    · have p:=Int.mul_pos hs hp
      omega
    · have hn:0< -d:=by omega
      have p:=Int.mul_pos hs hn
      grind

#print axioms reduced_dimension
#print axioms longitudinal_linear_rigidity
end LQG.SpinFoam.FixedRadialGlobalRegge
