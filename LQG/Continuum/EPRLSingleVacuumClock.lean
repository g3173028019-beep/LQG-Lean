import Init.Grind

namespace LQG.Continuum.EPRLSingleVacuumClock

abbrev V := Rat × Rat × Rat
def cap : List V := [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def rot (j : Nat) (v : V) : V := match j with
 | 0 => (-v.1,-v.2.1,v.2.2)
 | 1 => (-v.2.1,-v.2.2,v.1)
 | _ => (-v.2.2,-v.1,v.2.1)
def dist (u v : V) : Rat :=
 (u.1-v.1)^2+(u.2.1-v.2.1)^2+(u.2.2-v.2.2)^2

theorem regularCap :
 cap.all (fun u=>cap.all (fun v=>decide (u=v ∨ dist u v=8)))=true := by decide +kernel

theorem sameActualWeld :
 (List.range 3).all (fun j=>cap.all (fun v=>cap.contains (rot j v)))=true := by decide +kernel

theorem trueClockInterval :
 (0:Rat)<13/4608 ∧ (13/4608:Rat)<129/38912 ∧ (129/38912:Rat)<1/256 ∧
 (851269397/249892864:Rat)>3 := by decide +kernel

theorem feedbackLower :
 (526/100000:Rat)<(1782/100000000)*(15040343/346112)*(5975731/6250000)/(18*(1/128)) :=
 by decide +kernel

theorem timeBookkeeping (K h t : Rat) : K*(3*(2*t))*h=6*K*h*t := by grind

end LQG.Continuum.EPRLSingleVacuumClock
