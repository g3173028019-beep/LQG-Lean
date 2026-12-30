import LQG.Canonical.SphereFields

/-! Vacuum mass function and its relation to the independent radial
diffeomorphism and Hamiltonian generators. This provides an Abelianized
observable only after the holonomy potentials obey the condition already
found by varying H, not a replacement of the nontrivial H–H test.
Bojowald–Brahma–Reyes, arXiv:1507.00329, §3.1–3.2. -/
namespace LQG.Canonical.Sphere.Mass
noncomputable section
open Filter Topology
def gammaDx (a b u du db:ℝ):ℝ:= -(u^2+a*du)/b+a*u*db/b^2
def value (a b u f:ℝ):ℝ:=a/2*(1+f-spin a b u^2)
def massDx (a b u du db f df dk:ℝ):ℝ:=
  u/2*(1+f-spin a b u^2)+a/2*(df*dk-2*spin a b u*gammaDx a b u du db)
theorem abs_connection (d:Radial) (x:ℝ):
    HasDerivAt (fun t=> spin (d.A t) (d.B t) (d.A.dx t))
       (gammaDx (d.A x) (d.B x) (d.A.dx x) (d.A.dx.dx x) (d.B.dx x)) x:=by
  have h:=(((d.A.hd x).neg.mul (d.A.dx.hd x)).div (d.B.hd x) (d.bPos x).ne')
  apply HasDerivAt.congr_deriv h
  unfold gammaDx;simp only [Pi.neg_apply,Pi.mul_apply];field_simp [(d.bPos x).ne'];ring
theorem observable_deriv (d:Radial) (x:ℝ):
    HasDerivAt (fun t=>value (d.A t) (d.B t) (d.A.dx t) (d.f (d.K t)))
      (massDx (d.A x) (d.B x) (d.A.dx x) (d.A.dx.dx x) (d.B.dx x)
        (d.f (d.K x)) (d.f.dx (d.K x)) (d.K.dx x)) x:=by
  have c:=(((d.f.hd (d.K x)).comp x (d.K.hd x)).const_add 1)
  have b:=c.sub ((abs_connection d x).pow 2)
  have h:=((d.A.hd x).div_const 2).mul b
  apply HasDerivAt.congr_deriv h
  unfold massDx;simp only [Pi.pow_apply,Pi.sub_apply,Function.comp_apply];ring

theorem mass_constraint (a b p u du db f df g dk:ℝ) (ha:a≠0) (hb:b≠0):
    massDx a b u du db f df dk=
      -(a*u/b)*(-1/2*original 1 a b p u du db f g)+
      a*g/b*(b*dk-p*u)+a/2*(df-2*g)*dk:=by
  unfold massDx gammaDx original spin;field_simp [ha,hb];ring
theorem constant_in_vacuum (d:Radial) (compat:∀k,d.f.dx k=2*d.g k)
    (vacH:∀x,original 1 (d.A x) (d.B x) (d.P x) (d.A.dx x) (d.A.dx.dx x)
       (d.B.dx x) (d.f (d.K x)) (d.g (d.K x))=0)
    (vacD:∀x,d.B x*d.K.dx x-d.P x*d.A.dx x=0) (x y:ℝ):
    value (d.A x) (d.B x) (d.A.dx x) (d.f (d.K x))=
    value (d.A y) (d.B y) (d.A.dx y) (d.f (d.K y)):=by
  let v (t:ℝ):ℝ:=value (d.A t) (d.B t) (d.A.dx t) (d.f (d.K t))
  have zero (t:ℝ):HasDerivAt v 0 t:=by
    have hh:=observable_deriv d t
    rw [mass_constraint _ _ _ _ _ _ _ _ (d.g (d.K t)) _ (d.aPos t).ne' (d.bPos t).ne',
      compat,vacH,vacD,sub_self] at hh
    simpa only [mul_zero,zero_mul,add_zero] using hh
  exact is_const_of_deriv_eq_zero (fun z=>(zero z).differentiableAt) (fun z=>(zero z).deriv) x y
#print axioms mass_constraint
#print axioms constant_in_vacuum
end
end LQG.Canonical.Sphere.Mass
