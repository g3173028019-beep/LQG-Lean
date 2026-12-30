import LQG.Canonical.ScalarClockBranch
import LQG.Canonical.SphereHamiltonian
/-! The actual radial ADM energy and shift, and the two nested square
roots of the Klein–Gordon clock density. Positive a,b give spatial
volume ab and qʳʳ=a²/b² (the standard angular integration suppressed). -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
structure Point where
  a:ℝ
  b:ℝ
  p:ℝ
  k:ℝ
  u:ℝ
  v:ℝ
  s:ℝ
  t:ℝ
def contract (r z:Point):ℝ:=r.a*z.a+r.b*z.b+r.p*z.p+r.k*z.k+r.u*z.u+r.v*z.v+r.s*z.s+r.t*z.t
def C (x:Point):ℝ:= -(1+x.k^2)*x.b/(2*x.a)-x.p*x.k+3*x.a*x.u^2/(2*x.b)+x.a^2*x.v/x.b-x.a^2*x.u*x.s/x.b^2
def D (x:Point):ℝ:=x.b*x.t-x.p*x.u
def H (x:Point):ℝ:=C x/(x.a*x.b)
def F (x:Point):ℝ:=D x^2/x.b^4
def density (x:Point):ℝ:=x.a*x.b*ScalarClock.value (H x) (F x)
theorem original_ADM (x:Point)(ha:x.a≠0)(hb:x.b≠0):
    C x= -1/2*Sphere.original 1 x.a x.b x.p x.u x.v x.s (x.k^2) x.k:=by
  unfold C Sphere.original Sphere.spin;field_simp [ha,hb];ring
def gradC (x:Point):Point:=
  ⟨(1+x.k^2)*x.b/(2*x.a^2)+3*x.u^2/(2*x.b)+2*x.a*x.v/x.b-2*x.a*x.u*x.s/x.b^2,
  -(1+x.k^2)/(2*x.a)-3*x.a*x.u^2/(2*x.b^2)-x.a^2*x.v/x.b^2+2*x.a^2*x.u*x.s/x.b^3,
  -x.k,-x.b*x.k/x.a-x.p,3*x.a*x.u/x.b-x.a^2*x.s/x.b^2,x.a^2/x.b,-x.a^2*x.u/x.b^2,0⟩
def gradD (x:Point):Point:=⟨0,x.t,-x.u,0,-x.p,0,0,x.b⟩
structure Tangent (r:ℝ→Point)(z:Point)(x:ℝ):Prop where
  a:HasDerivAt (fun t=>(r t).a) z.a x
  b:HasDerivAt (fun t=>(r t).b) z.b x
  p:HasDerivAt (fun t=>(r t).p) z.p x
  k:HasDerivAt (fun t=>(r t).k) z.k x
  u:HasDerivAt (fun t=>(r t).u) z.u x
  v:HasDerivAt (fun t=>(r t).v) z.v x
  s:HasDerivAt (fun t=>(r t).s) z.s x
  t:HasDerivAt (fun t=>(r t).t) z.t x
theorem c_jet {r:ℝ→Point}{z:Point}{t:ℝ}(e:Tangent r z t)(ha:(r t).a≠0)(hb:(r t).b≠0):
    HasDerivAt (fun y=>C (r y)) (contract (gradC (r t)) z) t:=by
  have c1:=((((e.k.pow 2).const_add 1).neg.mul e.b).div (e.a.const_mul 2) (mul_ne_zero (by norm_num) ha))
  have c2:=e.p.mul e.k
  have c3:=((e.a.const_mul 3).mul (e.u.pow 2)).div (e.b.const_mul 2) (mul_ne_zero (by norm_num) hb)
  have c4:=((e.a.pow 2).mul e.v).div e.b hb
  have c5:=(((e.a.pow 2).mul e.u).mul e.s).div (e.b.pow 2) (pow_ne_zero _ hb)
  apply HasDerivAt.congr_deriv ((((c1.sub c2).add c3).add c4).sub c5)
  simp only [contract,gradC,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.neg_apply];field_simp [ha,hb];ring
theorem d_jet {r:ℝ→Point}{z:Point}{t:ℝ}(e:Tangent r z t):HasDerivAt (fun y=>D (r y)) (contract (gradD (r t)) z) t:=by
  apply HasDerivAt.congr_deriv ((e.b.mul e.t).sub (e.p.mul e.u));simp [contract,gradD];ring
def alpha (x:Point):ℝ:=ScalarClock.hSlope (H x) (F x)
def beta (x:Point):ℝ:=2*x.a*D x/x.b^3*ScalarClock.fSlope (H x) (F x)
def explicitA (x:Point):ℝ:=x.b*(ScalarClock.value (H x) (F x)-H x*alpha x)
def explicitB (x:Point):ℝ:=x.a*(ScalarClock.value (H x) (F x)-H x*alpha x-4*F x*ScalarClock.fSlope (H x) (F x))
def combine (x:Point)(A B R S:ℝ):Point:=
  ⟨A*(gradC x).a+B*(gradD x).a+R,A*(gradC x).b+B*(gradD x).b+S,A*(gradC x).p+B*(gradD x).p,
    A*(gradC x).k+B*(gradD x).k,A*(gradC x).u+B*(gradD x).u,A*(gradC x).v+B*(gradD x).v,
    A*(gradC x).s+B*(gradD x).s,A*(gradC x).t+B*(gradD x).t⟩
def partials (x:Point):Point:=combine x (alpha x) (beta x) (explicitA x) (explicitB x)
theorem contract_combo (x z:Point)(A B R S:ℝ):contract (combine x A B R S) z=
    A*contract (gradC x) z+B*contract (gradD x) z+R*z.a+S*z.b:=by unfold contract combine;ring
theorem material {r:ℝ→Point}{z:Point}{t:ℝ}(e:Tangent r z t)(ha:(r t).a≠0)(hb:(r t).b≠0)
    (reg:ScalarClock.regular (H (r t)) (F (r t))):HasDerivAt (fun y=>density (r y)) (contract (partials (r t)) z) t:=by
  have vol:=e.a.mul e.b
  have dH:=(c_jet e ha hb).div vol (mul_ne_zero ha hb)
  have dF:=((d_jet e).pow 2).div (e.b.pow 4) (pow_ne_zero _ hb)
  have h:=ScalarClock.material dH dF reg
  apply HasDerivAt.congr_deriv (vol.mul h)
  rw [partials,contract_combo];unfold explicitA explicitB beta alpha
  change (z.a*(r t).b+(r t).a*z.b)*ScalarClock.value (H (r t)) (F (r t))+
    (r t).a*(r t).b*(ScalarClock.hSlope (H (r t)) (F (r t))*
      ((contract (gradC (r t)) z*((r t).a*(r t).b)-C (r t)*(z.a*(r t).b+(r t).a*z.b))/((r t).a*(r t).b)^2)+
    ScalarClock.fSlope (H (r t)) (F (r t))*
      ((2*D (r t)^1*contract (gradD (r t)) z*(r t).b^4-D (r t)^2*(4*(r t).b^3*z.b))/((r t).b^4)^2))=_
  generalize ScalarClock.value (H (r t)) (F (r t))=W
  generalize ScalarClock.hSlope (H (r t)) (F (r t))=A
  generalize ScalarClock.fSlope (H (r t)) (F (r t))=B
  unfold H F; field_simp [ha,hb];ring
#print axioms original_ADM
#print axioms c_jet
#print axioms material
end
end LQG.Canonical.Sphere.Clock
