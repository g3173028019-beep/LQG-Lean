import Std

/-! Fixed physical Planck macroscopic radiative vacuum transport with
actual proper-volume-weighted combined master. The true unmodified
physical HLL clocks and uncompressed vector control scale exactly;
physical total volume grows. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustFixedPlanckRadiativeMaster

/-- Under the original Λ=0 homothety the cell energy scales by R,
volume by R³, and the physical inverse-volume weight by R^-3. -/
theorem properMasterWeight (R c d w target : Rat) (rp : R≠0)
    (h : target*R^3=((R*c)^2+(R*d)^2)*w) :
    target*R=(c^2+d^2)*w := by grind

/-- Time and microscopic action scale consistently for the exact
same Hilbert-space physical unitary. -/
theorem freePhase (R T E h phase : Rat) (rp : R≠0) (hh : h≠0)
    (eq : phase*(R^2*h)=(R*T)*(R*E)) : phase*h=T*E := by grind

/-- The genuine coordinate-vector control has one additional
co-triad scale R, so its dimensionless parameter is unchanged. -/
theorem vectorPhase (R s B h phase : Rat) (rp : R≠0) (hh : h≠0)
    (eq : phase*(R^2*h)=s*(R^2*B)) : phase*h=s*B := by grind

/-- The actual physical density compared to the correctly rescaled
curvature scale retains precisely the regulator-small factor. -/
theorem physicalDensity (R mu c v rho : Rat) (rp : R≠0) (vp : v≠0)
    (eq : rho*(R^3*v)=R*mu^2*c) : (R^2*rho)*v=mu^2*c := by grind

/-- Cell volumes scale by μ³, while squared genuine local scalar/vector
constraint errors scale by μ^10; proper master weight yields μ⁴
once the number of cells has been included. -/
theorem meshMaster (mu n c d w m : Rat) (count : n*mu^3=1)
    (h : m=n*mu^7*(c^2+d^2)*w) : m=mu^4*(c^2+d^2)*w := by grind

/-- Scaling the actual positive master spectral center AND width
maintains its strictly positive lower endpoint. -/
theorem scaledBand (R a b lo : Rat) (rp : 0<R)
    (hb : b<a) (h : R*lo=a-b) : 0<lo := by
  by_cases q : 0<lo
  · exact q
  · have p:=Rat.mul_nonneg (show 0≤R by grind) (show 0≤ -lo by grind)
    grind

#print axioms properMasterWeight
#print axioms freePhase
#print axioms vectorPhase
#print axioms physicalDensity
#print axioms meshMaster
#print axioms scaledBand
end LQG.Canonical.CubicDustFixedPlanckRadiativeMaster
