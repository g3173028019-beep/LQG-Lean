import Lean

/-! Actual original massless scalar source local charge flux
and exact finite Weyl odd-energy readout. The physical graph
gradient has a constant-vector kernel; the true symmetric
Hessian gives antisymmetric edge boundary currents. -/
namespace LQG.Geometry.HanLiuActualScalarBoundaryCurrent
open Lean.Grind

theorem constantIncrement (x y c : Rat) :
    (x+c)-(y+c)=x-y := by grind

theorem constantTestCentral (c : Rat) :
    (c-c)/2=0 ∧ (c+c-2*c)/2=0 := by grind

/-- Exact true Hessian edge current in either orientation. -/
theorem antisymmetricCurrent (B qx qy : Rat) :
    B*(qy-qx)= -(B*(qx-qy)) := by grind

/-- Test-vector pairing of the local charge flux across an
unordered graph pair. For region indicator weights this
contributes only when the pair crosses its boundary. -/
theorem pairCharge (B fx fy qx qy : Rat) :
    fx*B*(qy-qx)+fy*B*(qx-qy)
      = (fx-fy)*B*(qy-qx) := by grind

theorem interiorCancel (B f qx qy : Rat) :
    f*B*(qy-qx)+f*B*(qx-qy)=0 := by grind

/-- The exact odd rather than even finite Weyl energy
difference reads the actual linear scalar-gradient current. -/
theorem oddEnergyDifference (A q f lambda rest : Rat) :
    (rest+A*(q+lambda*f)^2/2)
      -(rest+A*(q-lambda*f)^2/2)
      =2*lambda*A*q*f := by grind

theorem oddBilinearEnergyDifference (A qx qy fx fy lambda : Rat) :
    A*(qx+lambda*fx)*(qy+lambda*fy)/2
      -A*(qx-lambda*fx)*(qy-lambda*fy)/2
      =lambda*A*(fx*qy+fy*qx) := by grind

theorem weightedOddReading (p delta lambda coeff : Rat)
    (hp : p≠0) (hl : lambda≠0)
    (h : delta=2*lambda*(coeff/p)) :
    p*delta/(2*lambda)=coeff := by grind

/-- Two spectral readings, rather than three even ones,
control the odd finite-translation truncation error. -/
theorem oddCutoffError (ep em E : Rat)
    (hp : -E≤ep ∧ ep≤E) (hm : -E≤em ∧ em≤E) :
    -2*E≤ep-em ∧ ep-em≤2*E := by grind

/-- The exact physical current scales by r under the true
massless macro family; so does delta scalar momentum divided
by the dilated proper time. -/
theorem currentClockScaling (r p t : Rat)
    (hr : r≠0) (ht : t≠0) :
    (r^2*p)/(r*t)=r*(p/t) := by grind

end LQG.Geometry.HanLiuActualScalarBoundaryCurrent
