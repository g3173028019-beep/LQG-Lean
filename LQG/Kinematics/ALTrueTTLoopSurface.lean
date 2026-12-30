import LQG.Kinematics.ALTrueTTBarberoCovariance
/-! True linear GR TT contraction for three real internal-color
readouts.  One channel has a non-topological projector; their sum
recovers the transverse one-form projector, which acts identically on
a closed loop current. The sharp surface depends on its boundary. -/
namespace LQG.Kinematics.TTLoopSurface
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TTBarberoReadout
variable {R:Type}[CommRing R]
def ex:V R:=⟨1,0,0⟩
def ey:V R:=⟨0,1,0⟩
def ez:V R:=⟨0,0,1⟩
theorem one_matched_color (n a b u:V R):
 twiceTT n a u b u=plane n a b*plane n u u:=by
 have sym:plane n b u=plane n u b:=by dsimp [plane,V.dot];grind
 dsimp [twiceTT];grind
theorem trace_transverse (n a b:V R)(unit:n.dot n=1):
 twiceTT n a ex b ex+twiceTT n a ey b ey+twiceTT n a ez b ez=2*plane n a b:=by
 rw [one_matched_color,one_matched_color,one_matched_color]
 have ht:plane n ex ex+plane n ey ey+plane n ez ez=2:=by
   dsimp [plane,ex,ey,ez,V.dot] at *;grind
 grind
theorem closed_current (n a b:V R)(unit:n.dot n=1)(closed:n.dot a=0):
 twiceTT n a ex b ex+twiceTT n a ey b ey+twiceTT n a ez b ez=2*(a.dot b):=by
 rw [trace_transverse n a b unit];dsimp [plane];rw [closed];grind
theorem boundary_energy (n a:V R)(unit:n.dot n=1):
 (n.cross a).dot (n.cross a)=plane n a a:=by
 rw [V.cross_gram,unit];dsimp [plane];grind [V.dot_comm n a]
theorem perimeter_sum (t:V R)(unit:t.dot t=1):
 (1+(t.dot ex)^2)+(1+(t.dot ey)^2)+(1+(t.dot ez)^2)=4:=by
 dsimp [ex,ey,ez,V.dot] at *;grind
#print axioms trace_transverse
#print axioms closed_current
#print axioms boundary_energy
#print axioms perimeter_sum
end LQG.Kinematics.TTLoopSurface

