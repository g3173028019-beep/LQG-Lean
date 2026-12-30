import Std

namespace LQG.Canonical.CubicDustCrossingVolumeClock
open Lean.Grind

inductive Axis where | x | y | z
deriving DecidableEq

def axes := [Axis.x,Axis.y,Axis.z]

def eps : Axis → Axis → Axis → Int
  | .x,.y,.z | .y,.z,.x | .z,.x,.y => 1
  | .x,.z,.y | .z,.y,.x | .y,.x,.z => -1
  | _,_,_ => 0

def delta (a b : Axis) : Int := if a=b then 1 else 0

/-- Bare two-flux contraction, leaving the fundamental open index
unpolarized or in any pure axial direction. -/
theorem remainingSpin :
    axes.all (fun c => axes.all (fun d =>
      (axes.map (fun a => (axes.map (fun b => eps a b c*eps a b d)).sum)).sum
        == 2*delta c d))=true := by decide

theorem oppositePair (j : Rat) :
    2*(j*(j+1))+2*(j*(j+1))=4*j*(j+1) := by grind

/-- Open fundamental insertion: its second signed-volume moment is
(8/3)J² in the convention Q=epsilon(Px,Py,Pz), J=j(j+1). -/
theorem openMoment (J : Rat) :
    6*((4*J/3)^2)*(1/4)=(8/3)*J^2 := by grind

/-- A real closed fundamental Wilson line crossing the two old loops
inserts a spin-half singlet pair, not one unphysical magnetic half-edge. -/
theorem physicalMoment (J : Rat) :
    6*((4*J/3)^2)*((4/3)*(1/2)*(1/2+1))=(32/3)*J^2 := by grind

/-- Three large independent singlet pairs. The normalization
(2 sqrt J)^3 of Q squared is 64 J³. -/
theorem allLargeMoment (J : Rat) :
    6*(4*J/3)^3=(2/9)*(64*J^3) := by grind

/-- A finite-band second moment together with the absolute spectral
bound gives a nonzero first absolute moment. No lower volume gap. -/
theorem firstAbsFloor (J meanAbsolute bound : Rat) (hJ : 0<J)
    (h : (8/3)*J^2≤bound*meanAbsolute) (hb : bound≤12*J)
    (hm : 0≤meanAbsolute) : (2/9)*J≤meanAbsolute := by
  have hw : bound*meanAbsolute≤12*J*meanAbsolute := by
    have hdiff : 0≤12*J-bound := by grind
    have hprod := Rat.mul_nonneg hdiff hm
    grind
  by_cases hg : (2/9)*J≤meanAbsolute
  · exact hg
  · have hp : 0<(2/9)*J-meanAbsolute := by grind
    have hj : 0<12*J := OrderedRing.mul_pos (by decide +kernel) hJ
    have hmul := OrderedRing.mul_pos hp hj
    grind

/-- The distribution of the determinant of three independent
sphere directions is not the single-plane rotation law. -/
theorem determinantMoment (u2 v2 : Rat) (hu : 3*u2=1) (hv : 3*v2=1) :
    (1-u2)*v2=2/9 := by grind

end LQG.Canonical.CubicDustCrossingVolumeClock
