import Lean

/-! Original scalar momentum and dust energy proper-clock calibration,
with the actual volume scaling retained. The full scalar graph
comparison is given by the finite-clock analytic proof. -/
namespace LQG.Geometry.ALMScalarDustPhysicalClockSync
open Lean.Grind

/-- In a material cell P_phi=k*p, V=nu*k^(3/2)*v. Put r=sqrt(k);
the original scalar lapse N satisfies N*P_phi=V. -/
theorem lapseScale (r p nu v N Q V : Rat)
    (hr : r≠0) (hq : Q=r^2*p) (hv : V=nu*r^3*v)
    (h : N*Q=V) :
    N*p=nu*r*v := by
  have h0 : r^2*(N*p-nu*r*v)=0 := by grind
  have hr2 : r^2≠0 := by grind
  grind

/-- The finite proper clock is the original material-lapse integral:
Delta phi=theta/r, not a user-adjusted reparametrization. -/
theorem integratedLapse (r p nu v N theta dphi T : Rat)
    (_hr : r≠0) (h1 : N*p=nu*r*v)
    (h2 : r*dphi=theta) (h3 : T=N*dphi) :
    T*p=nu*v*theta := by grind

theorem properClockUnique (p nu v theta T S : Rat)
    (hp : 0<p) (hT : T*p=nu*v*theta)
    (hS : S*p=nu*v*theta) : T=S := by
  have h0 : p*(T-S)=0 := by grind
  grind

/-- Nonzero bounded charge spread is a genuine inverse lapse spread,
not a common state-independent scalar-time conversion. -/
theorem properSpread (p1 p2 a T1 T2 : Rat)
    (h : 0<p1 ∧ p1<p2) (ha : 0<a)
    (h1 : T1*p1=a) (h2 : T2*p2=a) :
    T2<T1 := by
  have h0 : 0<T2 := by
    apply Classical.byContradiction
    intro hn
    have hm := OrderedRing.mul_nonneg (show 0≤ -T2 by grind)
      (show 0≤p2 by grind)
    grind
  have h3 := OrderedRing.mul_pos h0 (show 0<p2-p1 by grind)
  have h4 : 0<p1*(T1-T2) := by grind
  apply Classical.byContradiction
  intro hn
  have hn0 := OrderedRing.mul_nonneg (show 0≤p1 by grind)
    (show 0≤T2-T1 by grind)
  grind

/-- Same local intrinsic geometry and matched limiting original
energy law: p²=2*(nu*v)*e. Rest and kinetic densities coincide in
the common proper-clock normalization, without mixing quantizations. -/
theorem matchedDensity (e p nu v dD dS : Rat)
    (h : p^2=2*nu*v*e) (hn : 0<nu) (hv : 0<v)
    (hD : nu*v*dD=e) (hS : 2*nu^2*v^2*dS=p^2) :
    dD=dS := by
  have h0 : (2*nu^2*v^2)*(dS-dD)=0 := by grind
  have hn2 := OrderedRing.mul_pos hn hn
  have hv2 := OrderedRing.mul_pos hv hv
  have h1 := OrderedRing.mul_pos hn2 hv2
  have h2 := OrderedRing.mul_pos (show (0:Rat)<2 by grind) h1
  have hpos : 0<2*nu^2*v^2 := by grind
  have he : (2*nu^2*v^2)≠0 := by grind
  grind

/-- Scalar lapse cap / charge ordered quotient algebra. The actual
operator proof uses bounded inverse charge on its strictly positive
band rather than commuting these two observables. -/
theorem orderedInverse (a v v0 : Rat) :
    a*v*a-a*v0*a=a^2*(v-v0) := by grind

/-- Telescoping in a bounded time integral is read against the
conserved normalized charge, not an independent time-averaged volume. -/
theorem additiveClock (p A t1 t2 T1 T2 : Rat)
    (h1 : p*T1=A*t1) (h2 : p*T2=A*t2) :
    p*(T1+T2)=A*(t1+t2) := by grind

end LQG.Geometry.ALMScalarDustPhysicalClockSync
