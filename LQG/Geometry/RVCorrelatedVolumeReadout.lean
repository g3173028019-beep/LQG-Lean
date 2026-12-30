import Std
namespace LQG.Geometry.RVCorrelatedVolumeReadout
open Lean.Grind
variable {R : Type} [CommRing R]
-- Geometric volume mean matched by two orthogonal magnetic channels.
theorem secondMoment (u v w p : R) (h:p*u+(1-p)*w=v) :
 p*u^2+(1-p)*w^2-v^2=(v-u)*(w-v) := by
 have ht := congrArg (fun x:R => (u+w)*x) h
 grind
-- Unique minimal path product between the two outer slabs, before averaging
-- the middle slab. Difference of expectations detects their shared color.
theorem endpointPair (fa fb q : R) :
 2*(fa^2+fb^2)*q-(fa+fb)^2*q=(fa-fb)^2*q := by grind
-- Clear 4 b (a+b) in the difference of exact ground-mode probabilities.
theorem groundDifference (a b : R) :
 b*(a+b)+a*(a+b)-4*a*b=(b-a)^2 := by grind
theorem chosenContrast : ((11:Rat)-4)^2/(4*11*(4+11))=49/660 := by decide +kernel
#print axioms secondMoment
#print axioms chosenContrast
end LQG.Geometry.RVCorrelatedVolumeReadout
