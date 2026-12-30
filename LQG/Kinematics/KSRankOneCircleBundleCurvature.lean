import LQG.Kinematics.KSRankOneFibreAutomorphism
import LQG.Kinematics.KSCartanJacobianDensity
/-! The circle-angle current c ds - s dc is globally defined and
closed even with no real lift. On a genuine nontrivial circle
fibration, wedging it with the connection curvature becomes a true
Stokes boundary term, hence kills fibre winding. -/
namespace LQG.Kinematics.KS.OneRank.Winding.CircleBundle
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
open Cartan Cartan.Chart
variable {R:Type}[CommRing R]
def current (c s:R)(dc ds:V R):V R :=
 (V.scale c ds).minus (V.scale s dc)
def derivative (c s:R)(dc ds:V R)(ddc dds:Frame R):Frame R:=fun a=>
 ((V.scale (Cartan.Chart.get dc a) ds).plus (V.scale c (dds a))).minus
 ((V.scale (Cartan.Chart.get ds a) dc).plus (V.scale s (ddc a)))
theorem curl_current (c s:R)(dc ds:V R)(ddc dds:Frame R)
 (cSym:∀a b,Cartan.Chart.get (ddc a) b=Cartan.Chart.get (ddc b) a)(sSym:∀a b,Cartan.Chart.get (dds a) b=Cartan.Chart.get (dds b) a):
 d (derivative c s dc ds ddc dds)=V.scale 2 (dc.cross ds):=by
 have c1:=cSym .y .z;have c2:=cSym .z .x;have c3:=cSym .x .y
 have s1:=sSym .y .z;have s2:=sSym .z .x;have s3:=sSym .x .y
 apply V.ext <;> dsimp [Cartan.Chart.get,d,derivative,V.scale,V.plus,V.minus,V.cross] at * <;> grind
theorem wedge_tangent (c s p q u v:R)(un:c*c+s*s=1)
 (tp:c*p+s*q=0)(tu:c*u+s*v=0):p*v-q*u=0:=by
 have h:(c*c+s*s)*(p*v-q*u)=(c*p+s*q)*(c*v-s*u)-(c*u+s*v)*(c*q-s*p):=by grind
 rw [un,tp,tu] at h;grind
theorem closed_current (c s:R)(dc ds:V R)(ddc dds:Frame R)
 (un:c*c+s*s=1)(tan:∀a,c*Cartan.Chart.get dc a+s*Cartan.Chart.get ds a=0)
 (cSym:∀a b,Cartan.Chart.get (ddc a) b=Cartan.Chart.get (ddc b) a)(sSym:∀a b,Cartan.Chart.get (dds a) b=Cartan.Chart.get (dds b) a):
 d (derivative c s dc ds ddc dds)=V.zero:=by
 rw [curl_current _ _ _ _ _ _ cSym sSym]
 have x:=wedge_tangent c s _ _ _ _ un (tan .y) (tan .z)
 have y:=wedge_tangent c s _ _ _ _ un (tan .z) (tan .x)
 have z:=wedge_tangent c s _ _ _ _ un (tan .x) (tan .y)
 apply V.ext <;> dsimp [Cartan.Chart.get,V.scale,V.cross,V.zero] at * <;> grind
def div (j:Frame R):R:=(j .x).x+(j .y).y+(j .z).z
def wedgeJet (u v:V R)(du dv:Frame R):Frame R:=fun a=>
 ((du a).cross v).plus (u.cross (dv a))
theorem local_stokes (u v:V R)(du dv:Frame R):
 div (wedgeJet u v du dv)=v.dot (d du)-u.dot (d dv):=by
 dsimp [div,wedgeJet,d,V.plus,V.dot,V.cross];grind
theorem fibre_curvature (c s:R)(dc ds:V R)(ddc dds:Frame R)
 (un:c*c+s*s=1)(tan:∀a,c*Cartan.Chart.get dc a+s*Cartan.Chart.get ds a=0)
 (cSym:∀a b,Cartan.Chart.get (ddc a) b=Cartan.Chart.get (ddc b) a)(sSym:∀a b,Cartan.Chart.get (dds a) b=Cartan.Chart.get (dds b) a)
 (A:V R)(dA:Frame R):
 (current c s dc ds).dot (d dA)=
 -div (wedgeJet (current c s dc ds) A (derivative c s dc ds ddc dds) dA):=by
 rw [local_stokes,closed_current _ _ _ _ _ _ un tan cSym sSym,V.dot_comm A V.zero,V.dot_zero];grind
#print axioms closed_current
#print axioms fibre_curvature
end LQG.Kinematics.KS.OneRank.Winding.CircleBundle
