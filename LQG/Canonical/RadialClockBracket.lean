import LQG.Canonical.RadialClockFields
/-! Strong, off-shell vanishing of the two KG-clock densities in
inhomogeneous spherical GR, derived as an Euler bracket of the actual
density. A nonvanishing surface current is kept on an open interval. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
open MeasureTheory
theorem four_derivs (d:Radial)(r:Rules)(x:ℝ):
    let j:=jet d r;let z:=point d x
    j.p.dx x=dp z (r.A x) (r.B x) (r.A.dx x) (r.B.dx x) ∧
    j.v.dx x=dv z (r.A x) (r.A.dx x) ∧ j.s.dx x=ds z (r.A x) (r.A.dx x) ∧ j.t.dx x=dt z (r.B x) (r.B.dx x):=by
  dsimp only
  have hb:= (d.bPos x).ne'
  have ep: (jet d r).p.val=fun t=> -(r.A t*d.K t)-r.B t*d.A.dx t:=by
    funext t;change r.A t*(-d.K t)+r.B t*(-d.A.dx t)=_;ring
  have ev: (jet d r).v.val=fun t=>r.A t*d.A t^2/d.B t:=by
    funext t;change r.A t*(d.A t^2/d.B t)+r.B t*0=_;ring
  have es: (jet d r).s.val=fun t=> -(r.A t*d.A t^2*d.A.dx t)/d.B t^2:=by
    funext t;change r.A t*(-(d.A t)^2*d.A.dx t/d.B t^2)+r.B t*0=_;ring
  have et: (jet d r).t.val=fun t=>r.B t*d.B t:=by funext t;change r.A t*0+r.B t*d.B t=_;ring
  constructor
  · change deriv (jet d r).p.val x=_;rw [ep];apply ((((r.A.hd x).mul (d.K.hd x)).neg).sub ((r.B.hd x).mul (d.A.dx.hd x))).deriv.trans
    dsimp only [dp,point];ring
  constructor
  · change deriv (jet d r).v.val x=_;rw [ev];apply (((r.A.hd x).mul ((d.A.hd x).pow 2)).div (d.B.hd x) hb).deriv.trans
    dsimp only [dv,point,Pi.mul_apply,Pi.pow_apply];field_simp [hb];ring
  constructor
  · have negProd:=(((r.A.hd x).mul ((d.A.hd x).pow 2)).mul (d.A.dx.hd x)).neg
    have hder:=negProd.div ((d.B.hd x).pow 2) (pow_ne_zero _ hb)
    change deriv (jet d r).s.val x=_
    rw [es];apply hder.deriv.trans
    dsimp only [ds,point,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply];field_simp [hb];ring
  · change deriv (jet d r).t.val x=_;rw [et];exact ((r.B.hd x).mul (d.B.hd x)).deriv
theorem actual_symbol (d:Radial)(r:Rules)(x:ℝ):
    coeff (jet d r) x=symbol (point d x) (r.A x) (r.B x) (r.R x) (r.S x) (r.A.dx x) (r.B.dx x):=by
  obtain ⟨p,v,s,t⟩:=four_derivs d r x; unfold coeff
  rw [p,v,s,t];rfl
theorem bulk_zero (d:Radial)(h:Patch d)(x:ℝ):coeff (clockJet d h) x=0:=by
  obtain ⟨A,B,R,S⟩:=rule_values d h x
  rw [clockJet,actual_symbol,A,B,R,S]
  exact vanishes _ _ _ (d.aPos x).ne' (d.bPos x).ne' (h x)
theorem boundary_only (d:Radial)(h:Patch d)(N M:Fld)(lo hi:ℝ):
    (∫x in lo..hi,pb (clockJet d h) N M x)=current (clockJet d h) N M hi-current (clockJet d h) N M lo:=by
  rw [integrated]; simp only [bulk_zero,mul_zero,intervalIntegral.integral_zero,zero_add]
theorem abelian (d:Radial)(h:Patch d)(N M:Fld)(lo hi:ℝ)(hl:W N M lo=0)(hh:W N M hi=0):
    (∫x in lo..hi,pb (clockJet d h) N M x)=0:=by
  rw [boundary_only];simp [current,hl,hh]
#print axioms actual_symbol
#print axioms boundary_only
#print axioms abelian
end
end LQG.Canonical.Sphere.Clock
