import LQG.Canonical.RadialEulerAction
import LQG.Canonical.SphereScalar

/-! Both functional gradients of the matter field are obtained from
the actual radial integral with an endpoint term. Consequently the
coefficient of D_m, unlike that of D_g, is the *undeformed* inverse
metric. The signs use {φ,Π}=1. -/
namespace LQG.Canonical.Sphere.Matter
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
structure Scalar where
  phi:Fld
  pi:Fld
  U:Fld
variable (d:Radial) (s:Scalar) (N:Fld)
def Aφ (x:ℝ):ℝ:=d.A x^3*s.phi.dx x/d.B x
def Aφd (x:ℝ):ℝ:=(3*d.A x^2*d.A.dx x*s.phi.dx x+d.A x^3*s.phi.dx.dx x)/d.B x-
    d.A x^3*s.phi.dx x*d.B.dx x/d.B x^2
theorem Aφ_deriv (x:ℝ):HasDerivAt (Aφ d s) (Aφd d s x) x:=by
  have h:=((((d.A.hd x).pow 3).mul (s.phi.dx.hd x)).div (d.B.hd x) (d.bPos x).ne')
  apply HasDerivAt.congr_deriv h
  unfold Aφd;simp only [Pi.mul_apply,Pi.pow_apply];field_simp [(d.bPos _).ne'];ring
def sAction (lo hi:ℝ) (u v:Fld) (t:ℝ):ℝ:=∫x in lo..hi,H (N x) (d.A x) (d.B x)
   (s.pi x+t*v x) (s.phi.dx x+t*u.dx x) (s.U (s.phi x+t*u x))
def gradQ (x:ℝ):ℝ:=ephi (N x) (N.dx x) (d.A x) (d.B x) (s.phi.dx x) (Aφd d s x)
    (s.U.dx (s.phi x))
def gradP (x:ℝ):ℝ:=dP (N x) (d.A x) (d.B x) (s.pi x)
attribute [local fun_prop] Fld.sm
theorem functional_grad (lo hi:ℝ) (u v:Fld):
    HasDerivAt (sAction d s N lo hi u v)
      ((∫x in lo..hi,gradQ d s N x*u x+gradP d s N x*v x)+
         N hi*Aφ d s hi*u hi-N lo*Aφ d s lo*u lo) 0:=by
  let F (t x:ℝ):ℝ:=H (N x) (d.A x) (d.B x) (s.pi x+t*v x) (s.phi.dx x+t*u.dx x) (s.U (s.phi x+t*u x))
  have ss:ContDiff ℝ ∞ F.uncurry:=by
    unfold F Function.uncurry H
    have h (p:ℝ×ℝ):d.A p.2*d.B p.2≠0:=mul_ne_zero (d.aPos _).ne' (d.bPos _).ne'
    have b (p:ℝ×ℝ):d.B p.2≠0:=(d.bPos _).ne'
    fun_prop (disch := assumption)
  let D (x:ℝ):ℝ:=dP (N x) (d.A x) (d.B x) (s.pi x)*v x+
    dU (N x) (d.A x) (d.B x) (s.phi.dx x)*u.dx x+
    N x*d.A x*d.B x*s.U.dx (s.phi x)*u x
  have derivD (x:ℝ):deriv (fun t=>F t x) 0=D x:=by
    have ξ (c z:ℝ):HasDerivAt (fun t:ℝ=>c+t*z) z 0:=by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const z).const_add c)
    have V:HasDerivAt s.U.val (s.U.dx (s.phi x)) (s.phi x+0*u x):=by simpa using s.U.hd (s.phi x)
    simpa [F,D] using (scalar_jet _ _ _ (d.aPos x).ne' (d.bPos x).ne' (ξ (s.pi x) (v x))
      (ξ (s.phi.dx x) (u.dx x)) (ξ (s.phi x) (u x)) V).deriv
  let J (x:ℝ):ℝ:=gradQ d s N x*u x+gradP d s N x*v x
  have eq (x:ℝ):HasDerivAt (fun z=>N z*Aφ d s z*u z) (D x-J x) x:=by
    apply HasDerivAt.congr_deriv (((N.hd x).mul (Aφ_deriv d s x)).mul (u.hd x))
    unfold D J gradP gradQ ephi dU Aφ
    simp only [Pi.mul_apply];ring
  have ib (x:ℝ):d.B x≠0:=(d.bPos _).ne'
  have ibs (x:ℝ):d.B x^2≠0:=pow_ne_zero _ (ib x)
  have iab (x:ℝ):d.A x*d.B x≠0:=mul_ne_zero (d.aPos _).ne' (ib x)
  have cD:Continuous D:=by unfold D dP dU;fun_prop (disch := assumption)
  have cJ:Continuous J:=by unfold J gradQ gradP ephi dP Aφd;fun_prop (disch := assumption)
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>eq x) ((cD.intervalIntegrable lo hi).sub (cJ.intervalIntegrable lo hi))
  rw [intervalIntegral.integral_sub (cD.intervalIntegrable lo hi) (cJ.intervalIntegrable lo hi)] at I
  have t:=param_integral (ss.of_le (by norm_num)) lo hi
  simp_rw [derivD] at t
  apply HasDerivAt.congr_deriv t
  change (∫x in lo..hi,D x)= (∫x in lo..hi,J x)+N hi*Aφ d s hi*u hi-N lo*Aφ d s lo*u lo
  linarith
#print axioms Aφ_deriv
#print axioms functional_grad
end
end LQG.Canonical.Sphere.Matter
