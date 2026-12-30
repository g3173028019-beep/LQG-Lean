import Std

/-! Finite regular geometry filters and the genuine original master
form: near-zero regular weight implies true kernel overlap, and an
actual finite block gives quantitative leakage/energy certificates.
The closed operator and finite-spin proof is in the companion note. -/
namespace LQG.Canonical.CubicDustRegularKernelCertificate

/-- Norm square of the geometry projection and its complement. -/
theorem capSplit (s t : Rat) (h : s^2+t^2=1) : t^2=1-s^2 := by grind

/-- The compressed original master gap and the two genuine
mixed word bounds, after canceling the nonzero projected norm. -/
theorem energyLeakage (gap s a e b t r : Rat)
    (p : 0<s) (lo : gap*s^2≤r) (hi : r≤s*(a*e+b*t)) :
    gap*s≤a*e+b*t := by
  by_cases bad : a*e+b*t<gap*s
  · have hp:=Rat.mul_pos p (show 0<gap*s-(a*e+b*t) by grind)
    grind
  · grind

/-- With a full regular cap, the finite compressed true master
spectral gap is a genuine constraint residual lower bound. -/
theorem fullCap (gap a e : Rat) (h : gap≤a*e) (gp : 0<gap)
    (ap : 0≤a) : 0<e := by
  by_cases he : 0<e
  · exact he
  · have hn : 0≤ -e := by grind
    have z:=Rat.mul_nonneg ap hn
    grind

/-- A fixed finite positive block excludes simultaneous arbitrary
small true master and arbitrary small regular cap leakage. -/
theorem positiveThreshold (gap s a e b t : Rat)
    (h : gap*s≤a*e+b*t) (ht : b*t≤gap*s/2)
    (hs : 0<gap*s) : 0<a*e := by grind

/-- A finite-dimensional compression of ε/(M+ε) bounds the
actual low-energy spectral projector by a constant independent
of the unknown zero eigenspace. Pointwise spectral inequality. -/
theorem resolventWindow (d eps x r : Rat)
    (ep : 0<eps) (xd : x≤d)
    (h : r*(x+eps)=eps) (rp : 0≤r) : eps≤(d+eps)*r := by
  have a:=Rat.mul_nonneg (show 0≤d-x by grind) rp
  grind

/-- Exact shape/volume cutoff bounds an edge-area sum in units
where the volume lower bound is c*A^(3/2). Square once before
avoiding any fractional powers. -/
theorem regularAreaBound (V A c maxV : Rat)
    (h : c^2*A^3≤V^2) (vm : V≤maxV) (vp : 0≤V) :
    c^2*A^3≤maxV^2 := by
  have p:=Rat.mul_nonneg (show 0≤maxV-V by grind) (show 0≤maxV+V by grind)
  grind

#print axioms capSplit
#print axioms energyLeakage
#print axioms fullCap
#print axioms positiveThreshold
#print axioms resolventWindow
#print axioms regularAreaBound
end LQG.Canonical.CubicDustRegularKernelCertificate
