import LQG.Canonical.SphereFields
/-! A radial Hamiltonian may depend on a″, b′, k′ but not p′.
Euler variation and the antisymmetric double-smear bracket, with its
real surface current. Suitable for the scalar-clock density, which is
not a polynomial in these derivatives. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open Set MeasureTheory
structure J where
  a:Fld
  b:Fld
  p:Fld
  k:Fld
  u:Fld
  v:Fld
  s:Fld
  t:Fld
structure Var where
  a:Fld
  b:Fld
  p:Fld
  k:Fld
def first (j:J)(N:Fld)(z:Var)(x:ℝ):ℝ:=N x*(j.a x*z.a x+j.b x*z.b x+j.p x*z.p x+j.k x*z.k x+
  j.u x*z.a.dx x+j.v x*z.a.dx.dx x+j.s x*z.b.dx x+j.t x*z.k.dx x)
def ga (j:J)(N:Fld)(x:ℝ):ℝ:=N x*(j.a x-j.u.dx x+j.v.dx.dx x)+N.dx x*(-j.u x+2*j.v.dx x)+N.dx.dx x*j.v x
def gb (j:J)(N:Fld)(x:ℝ):ℝ:=N x*(j.b x-j.s.dx x)-N.dx x*j.s x
def gk (j:J)(N:Fld)(x:ℝ):ℝ:=N x*(j.k x-j.t.dx x)-N.dx x*j.t x
def gp (j:J)(N:Fld)(x:ℝ):ℝ:=N x*j.p x
def weak (j:J)(N:Fld)(z:Var)(x:ℝ):ℝ:=ga j N x*z.a x+gb j N x*z.b x+gp j N x*z.p x+gk j N x*z.k x
def surface (j:J)(N:Fld)(z:Var)(x:ℝ):ℝ:=
  (N x*j.u x-N.dx x*j.v x-N x*j.v.dx x)*z.a x+N x*j.v x*z.a.dx x+N x*j.s x*z.b x+N x*j.t x*z.k x
theorem first_deriv (j:J)(N:Fld)(z:Var)(x:ℝ):
    HasDerivAt (surface j N z) (first j N z x-weak j N z x) x:=by
  have vv:= (N.hd x).mul (j.v.hd x)
  have e:=((((((N.hd x).mul (j.u.hd x)).sub ((N.dx.hd x).mul (j.v.hd x))).sub
    ((N.hd x).mul (j.v.dx.hd x))).mul (z.a.hd x)).add (vv.mul (z.a.dx.hd x))).add
    (((N.hd x).mul (j.s.hd x)).mul (z.b.hd x))
  apply HasDerivAt.congr_deriv (e.add (((N.hd x).mul (j.t.hd x)).mul (z.k.hd x)))
  dsimp [first,weak,ga,gb,gk,gp];ring
theorem weak_form (j:J)(N:Fld)(z:Var)(lo hi:ℝ):
    (∫x in lo..hi,first j N z x)=(∫x in lo..hi,weak j N z x)+surface j N z hi-surface j N z lo:=by
  have ci:Continuous (first j N z):=by unfold first;fun_prop
  have cw:Continuous (weak j N z):=by unfold weak ga gb gk gp;fun_prop
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>first_deriv j N z x)
    ((ci.sub cw).intervalIntegrable (μ:=volume) (a:=lo) (b:=hi))
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable ..) (cw.intervalIntegrable ..)] at e;linarith
def pb (j:J)(N M:Fld)(x:ℝ):ℝ:=gp j N x*ga j M x-ga j N x*gp j M x+gk j N x*gb j M x-gb j N x*gk j M x
def coeff (j:J)(x:ℝ):ℝ:=j.p x*j.v.dx x-j.v x*j.p.dx x+j.s x*j.t.dx x-j.t x*j.s.dx x-
  j.p x*j.u x+j.t x*j.b x-j.s x*j.k x
def current (j:J)(N M:Fld)(x:ℝ):ℝ:=W N M x*j.p x*j.v x
theorem bracket_deriv (j:J)(N M:Fld)(x:ℝ):
    HasDerivAt (current j N M) (pb j N M x-W N M x*coeff j x) x:=by
  apply HasDerivAt.congr_deriv (((wronskian_deriv N M x).mul (j.p.hd x)).mul (j.v.hd x))
  dsimp [pb,gp,ga,gk,gb,W,DW,coeff];ring
theorem integrated (j:J)(N M:Fld)(lo hi:ℝ):
    (∫x in lo..hi,pb j N M x)=(∫x in lo..hi,W N M x*coeff j x)+current j N M hi-current j N M lo:=by
  have cp:Continuous (pb j N M):=by unfold pb gp ga gk gb;fun_prop
  have cc:Continuous (fun x=>W N M x*coeff j x):=by unfold coeff W;fun_prop
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>bracket_deriv j N M x)
    ((cp.sub cc).intervalIntegrable (μ:=volume) (a:=lo) (b:=hi))
  rw [intervalIntegral.integral_sub (cp.intervalIntegrable ..) (cc.intervalIntegrable ..)] at e;linarith
#print axioms weak_form
#print axioms integrated
end
end LQG.Canonical.Sphere.Clock
