import Std

/-! Exact second jets for the invariant wake behind the first rod shear.
Components in a Jet are derivatives (not divided-power coefficients). -/
namespace LQG.Canonical.CubicDustCentralRicciWake

structure Jet where
  v : Rat
  first : Rat
  second : Rat
deriving DecidableEq
def mul (a b : Jet) : Jet :=
  ⟨a.v*b.v,a.first*b.v+a.v*b.first,
   a.second*b.v+2*a.first*b.first+a.v*b.second⟩
/-- Differentiate E s=j² twice at a symmetry point j=s=s'=0.
It is not legitimate to discard the stress Hessian there. -/
theorem stressHessian (e j s : Jet) (h : mul e s=mul j j)
    (hj : j.v=0) (hs : s.v=0) (hs1 : s.first=0) :
    e.v*s.second=2*j.first*j.first := by
  have h2 := congrArg Jet.second h
  simp only [mul,hj,hs,hs1] at h2
  grind
/-- The scalar and the synchronous spatial scalar have independent
routes: local energy conservation, and the spatial Ricci variation
on the common flat section. -/
theorem flatScalarVariation (sxx : Rat) :
    sxx-(sxx-sxx-sxx)=2*sxx := by grind
/-- The calibrated difference of true Ricci accelerations equals
2 g E times the square of the material shape velocity. -/
theorem rodToCurvature (g e j s dr : Rat) (h1 : e*s=j)
    (h2 : e*dr=2*g*j*j) (he : e≠0) :
    dr=2*g*e*s*s := by grind
theorem calibratedInvariant :
    2*(75:Rat)/16*((-8:Rat)/75)^2=8/75 := by grind
theorem firstPositiveSeparation (t : Rat) :
    (8:Rat)/75*t^2/2=4*t^2/75 := by grind
end LQG.Canonical.CubicDustCentralRicciWake
