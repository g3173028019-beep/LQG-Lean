import Lean
namespace LQG.SpinFoam.PhysicalVacuumSheet
theorem sphereFaces (F E V : Int) (euler : F-E+V=2) (loc : 2*E=3*V) : 2*F=V+4 := by omega
theorem cupEuler (F E V M chi : Int) (h : F+V-E=chi) (links : M=2*E) : 2*F+2*V-M=2*chi := by omega
theorem sameBoundary (t V : Nat) (h : V=2*t+2) : V-2=2*t := by omega
theorem strictVacuumGap : 60*999*(28^3-27^3)>6103*28^3 := by decide
theorem marginalFraction : 37*2592*6103=999*(37*2592+319*1536) := by decide
theorem minimumAreaSummation (d : Nat) (p : 2 ≤ d) : d ≤ 2*(d-1) := by omega
#print axioms sphereFaces
#print axioms strictVacuumGap
end LQG.SpinFoam.PhysicalVacuumSheet
