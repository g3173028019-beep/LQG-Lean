import LQG.Canonical.ADMCurvedWarpedSlice
/-! The same example has genuine spatial curvature; the individual
Ricci components are evaluated from the nonlinear connection formula.
This is not a flat coordinate system with manufactured Christoffels. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
theorem derivative_neg (A:AlgDer R)(a:R):A.d (-a)= -(A.d a) :=by
  have h:(0:R)-a= -a:=by grind
  rw [←h,A.sub,d_zero];grind

theorem warped_ricci_components (D:Derivs R)(a b half:R)(un:b*a=1)(hh:half+half=1)
    (ay:D.d .y a=0)(az:D.d .z a=0):
    let ric:=coordRicci D (conn D (warped a b half un hh))
    ric .x .x= -(b*D.d .x (D.d .x a)) ∧
    ric .y .y= -(a*D.d .x (D.d .x a)) ∧ ric .z .z=0 :=by
  rw [warped_conn D a b half un hh ay az]
  have z i:D.d i 0=0:=d_zero (spatialDer D i)
  have dn i x:D.d i (-x)= -(D.d i x):=derivative_neg (spatialDer D i) x
  have db:D.d .x b= -(b*b*D.d .x a):=actual_inverse_volume_derivative (spatialDer D .x) a b un
  have w:=congrArg (fun t:R=>t*(D.d .x a)*(D.d .x a)) un
  simp only [coordRicci,three,warpGamma,z,dn,D.mul,db];grind

theorem warped_curvature_density (D:Derivs R)(a b half:R)(un:b*a=1)(hh:half+half=1)
    (ay:D.d .y a=0)(az:D.d .z a=0):
    potential D (warped a b half un hh)= -2*D.d .x (D.d .x a) :=by
  let m:=warped a b half un hh
  obtain ⟨xx,yy,zz⟩:=warped_ricci_components D a b half un hh ay az
  change pair (sm a (diag3 1 (b*b) 1)) (coordRicci D (conn D m))=_
  have h1:=congrArg (fun t:R=>t*D.d .x (D.d .x a)) un
  have h2:=congrArg (fun t:R=>t*t*D.d .x (D.d .x a)) un
  change coordRicci D (conn D m) .x .x=_ at xx
  change coordRicci D (conn D m) .y .y=_ at yy
  change coordRicci D (conn D m) .z .z=_ at zz
  simp only [pair,sm,three,diag3,xx,yy,zz];grind

#print axioms warped_curvature_density
end LQG.Canonical.CurvedADM
