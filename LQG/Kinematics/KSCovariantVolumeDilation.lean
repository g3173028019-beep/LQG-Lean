import LQG.Kinematics.KSRankTwoPhysicalCharts
/-! Constant rescaling of the actual electric density and its
intrinsic KS phase. A positive triad scaling λ=k² acts on the
recovered coframe by k, on the volume by k³, and on the genuine
Cartan or projective-normal primitive by λ. -/
namespace LQG.Kinematics.KS.Radial
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V)
open Cartan
variable {R:Type}[CommRing R]
def scaleF (k:R)(E:Frame R):Frame R:=fun a=>V.scale k (E a)
def scaleJ (k:R)(j:Jet R):Jet R:=fun a b=>V.scale k (j a b)
theorem det (E:Frame R)(r:R):jac (scaleF r E)=r*r*r*jac E:=by
 dsimp [jac,scaleF,V.vol,V.dot,V.scale,V.cross];grind
theorem primitive (e:Frame R)(de:Jet R)(k:R):
 form (scaleF k e) (scaleJ k de)=k*k*form e de:=by
 dsimp [form,scaleF,scaleJ,V.scale,V.dot];grind
theorem recovered (E:Frame R)(l k u:R)(inverse:k*u=1)(a:Axis):
 coframe (scaleF (k*k) E) (l*u*u*u) a=V.scale k (coframe E l a):=by
 change V.scale (l*u*u*u) (biv (fun b=>V.scale (k*k) (E b)) a)=V.scale k (V.scale l (biv E a))
 rw [cof_scale]
 apply V.ext <;> dsimp [V.scale] <;> grind
theorem volume (E:Frame R)(v k:R)(positive:v*v=jac E):
 (k*k*k*v)*(k*k*k*v)=jac (scaleF (k*k) E):=by
 rw [det,←positive];grind
theorem pair (E W:Frame R)(r:R):pair3 (scaleF r E) W=r*pair3 E W:=by
 dsimp only [pair3,scaleF];rw [V.dot_scale,V.dot_scale,V.dot_scale];grind
theorem rank_two (E:Frame R)(n:V R)(dn:Frame R)(r:R):
 TwoRank.dens (scaleF r E) n dn=r*TwoRank.dens E n dn:=pair _ _ _
/-- The dressing (s−1)Θ before a unitary s-rescaling compensates
the actual changed KS phase. This is equality of real phases. -/
theorem covariant_phase (s H H' α:R)(coc:H'-H=α):
 (s-1)*H+s*α=α+(s-1)*H':=by grind
theorem group (s t H:R):(t-1)*H+(s-1)*(t*H)=(s*t-1)*H:=by grind
#print axioms recovered
#print axioms rank_two
#print axioms covariant_phase
end LQG.Kinematics.KS.Radial
