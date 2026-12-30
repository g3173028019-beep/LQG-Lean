import LQG.Kinematics.KSQSDProbabilisticTick

/-! Endpoint balance for a regional gravitational clock on one genuine
connected older graph. Mixed proper rates at the cut, not a silently
discarded interface, recover the local ordinary E/T energy. -/
namespace LQG.Kinematics.KS.QSDRegionalEuler
open Lean.Grind
section
variable {F : Type} [CommRing F]

/-- Twice the contribution of one actual old edge. The two weights
are attached to the endpoints, not duplicated in the edge count. -/
theorem endpoint_split (left right a b : F) :
    (left+right)*(a+b)=2*(left*a+right*b)+(right-left)*(a-b) := by grind

/-- Complementary regions have opposite transfer on a shared edge. -/
theorem complement_boundary (left right a b : F) :
    ((1-right)-(1-left))*(a-b) = -((right-left)*(a-b)) := by grind

/-- Summed squared-frequency insertion at a genuine star: both the
gravity degree one half and volume/densitization degree three halves. -/
theorem radial_local (totalV totalS localV localS dv ds : F)
    (hv : 2*dv=3*localV) (hs : 2*ds=localS) :
    2*(totalV*ds+dv*totalS)=totalV*localS+3*localV*totalS := by
  calc
    _ = totalV*(2*ds)+(2*dv)*totalS := by grind
    _ = _ := by rw [hs,hv]

/-- Inverse formula after measuring the whole-graph and regional
proper rates and only the cut insertion. No local energy on the
right side is used as an additional input. -/
theorem read_region (v s mr sr h w cut : F)
    (hu : w=2*s) (hr : v*h=v*sr+3*mr*s-cut) :
    2*v*h-3*mr*w+2*cut=2*v*sr := by
  rw [hu]
  calc
    _ = 2*(v*h)-6*mr*s+2*cut := by grind
    _ = _ := by rw [hr]; grind

/-- For a spatially closed component the calibrated clock share is
three quarters of its volume share plus one quarter of its actual
original gravitational energy share. Complementarity is exact. -/
theorem closed_component_share (r d : Rat) :
    (r+3*d)/4+((1-r)+3*(1-d))/4=1 := by grind

/-- A same-volume split with unequal gravitational densities advances
at visibly different rates, even under the same homogeneous clock. -/
theorem equal_volume_example :
    ((3/4:Rat)+3*(1/2))/4=9/16 ∧
    ((1/4:Rat)+3*(1/2))/4=7/16 := by decide +kernel
end
end LQG.Kinematics.KS.QSDRegionalEuler
