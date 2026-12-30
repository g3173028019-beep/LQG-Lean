import LQG.Canonical.ADMCurvedTangentBracket
/-! Nonflat nonconformal chart example to test the off-shell identity.
q=diag(1,a(x)^2,1), π^{yy}=1, N=1, M=a(x)^2/2 (chosen as a fixed
lapse at this background). Unlike pure trace and homogeneous data,
this chart gives a strictly nonzero canonical bracket wherever a a′
does not vanish; the raw boundary current vanishes identically. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def diag3 (a b c:R):Mat R
  | .x,.x=>a | .y,.y=>b | .z,.z=>c | _,_=>0
def axisX (a:R):Vec R | .x=>a | _=>0
def warped (a b half:R)(un:b*a=1)(hh:half+half=1):MetricData R where
  q:=diag3 1 (a*a) 1
  u:=diag3 1 (b*b) 1
  ρ:=a
  inv:=b
  half:=half
  qs i j:=by cases i <;>cases j <;>rfl
  us i j:=by cases i <;>cases j <;>rfl
  qu:=by
    have h:=congrArg (fun x:R=>x*x) un
    funext i j;cases i <;>cases j <;>simp [prod,three,diag3,Id] <;>grind
  uq:=by
    have h:=congrArg (fun x:R=>x*x) un
    funext i j;cases i <;>cases j <;>simp [prod,three,diag3,Id] <;>grind
  vol:=by simp only [detMetric,adjMetric,adv,three,diag3];grind
  unit:=un
  halves:=hh

def transverseMomentum :Mat R:=diag3 0 1 0
theorem transverse_sym (i j:Ix):transverseMomentum (R:=R) i j=transverseMomentum j i:=by cases i <;>cases j <;>rfl

theorem warped_beta (D:Derivs R)(a half:R)(hh:half+half=1)(ay:D.d .y a=0)(az:D.d .z a=0):
    beta D 1 (half*(a*a))=axisX (a*D.d .x a) :=by
  have h0 i:D.d i 1=0:=d_one (spatialDer D i)
  have hc i:D.d i half=0:=d_half (spatialDer D i) half hh
  have t:=congrArg (fun v:R=>v*(a*D.d .x a)) hh
  funext i;cases i <;>simp only [beta,D.mul,h0,hc,axisX,ay,az] <;>grind

def warpGamma (aa ba:R):Gamma R
  | .x,.y,.y=> -aa | .y,.x,.y=>ba | .y,.y,.x=>ba | _,_,_=>0

theorem warped_conn (D:Derivs R)(a b half:R)(un:b*a=1)(hh:half+half=1)
    (ay:D.d .y a=0)(az:D.d .z a=0):
    conn D (warped a b half un hh)=warpGamma (a*D.d .x a) (b*D.d .x a) := by
  have h0 i:D.d i 0=0:=d_zero (spatialDer D i)
  have h1 i:D.d i 1=0:=d_one (spatialDer D i)
  have t:=congrArg (fun v:R=>v*(a*D.d .x a)) hh
  have ub:=congrArg (fun v:R=>v*(b*D.d .x a)) un
  have hb:=congrArg (fun v:R=>v*(b*b*(a*D.d .x a))) hh
  funext k i j;cases k <;>cases i <;>cases j <;>
    simp only [conn,leviCivita,firstKind,warped,three,diag3,D.mul,h0,h1,ay,az,warpGamma] <;>grind

theorem warped_divx (D:Derivs R)(a b half:R)(un:b*a=1)(hh:half+half=1)
    (ay:D.d .y a=0)(az:D.d .z a=0):
    divMomentum D (conn D (warped a b half un hh)) transverseMomentum .x= -(a*D.d .x a) :=by
  let m:=warped a b half un hh
  have gs:=levi_torsion D m.q m.u m.half m.qs
  change divMomentum D (conn D m) _ .x=_
  rw [momentum_density D (conn D m) gs]
  have g:=warped_conn D a b half un hh ay az
  change conn D m=_ at g
  rw [g]
  have z i:D.d i 0=0:=d_zero (spatialDer D i)
  simp only [reducedDiv,three,transverseMomentum,diag3,warpGamma,z];grind

theorem transverse_flux_zero (s:R)(i:Ix):flux (transverseMomentum (R:=R)) (axisX s) i=0:=by
  cases i <;>simp only [flux,three,axisX,transverseMomentum,diag3] <;>grind

/-- This is the *actual constructed* canonical bracket, rather than
a nonzero value of the momentum constraint considered in isolation. -/
theorem curved_nonzero_formula (D:Derivs R)(a b half:R)(un:b*a=1)(hh:half+half=1)
    (ay:D.d .y a=0)(az:D.d .z a=0):
    canonicalJet D (warped a b half un hh) transverseMomentum 1 (half*(a*a))=
      2*(a*D.d .x a)*(a*D.d .x a) :=by
  let m:=warped a b half un hh
  rw [curved_HH_jet D m transverseMomentum transverse_sym,shift_pairing,
    warped_beta D a half hh ay az]
  have e:(fun i=> -2*flux (transverseMomentum (R:=R)) (axisX (a*D.d .x a)) i)=(fun _=>0):=by
    funext i;rw [transverse_flux_zero];grind
  rw [e]
  have xx:=warped_divx D a b half un hh ay az
  change divMomentum D (conn D m) transverseMomentum .x=_ at xx
  have z i:D.d i 0=0:=d_zero (spatialDer D i)
  simp only [ordinaryDiv,three,axisX,xx,z];grind

#print axioms curved_nonzero_formula
end LQG.Canonical.CurvedADM
