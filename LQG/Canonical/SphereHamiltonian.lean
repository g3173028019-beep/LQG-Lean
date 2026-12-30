import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Spherically symmetric vacuum on the positive-triad patch:
a=√Eˣ, b=Eφ, p=a Kₓ, k=Kφ, u=a′. We use {p,a}={k,b}=1.
The input is the real-connection holonomy-corrected spherical gravitational
constraint of Bojowald–Brahma–Reyes, arXiv:1507.00329, §3.2.1 Eq. 14.
No deformed bracket is assumed. All densities here omit the common −1/2. -/
namespace LQG.Canonical.Sphere
noncomputable section
/-- Γφ = −(Eˣ)′/(2 Eφ) on the positive spatial-triad branch. -/
def spin (a b u:ℝ):ℝ:= -a*u/b
def original (n a b p u du db f g:ℝ):ℝ:=
  n*((1+f-spin a b u^2)*b/a+2*p*g+2*a*(-(u^2+a*du)/b+a*u*db/b^2))
def lag (n dn a b p u f g:ℝ):ℝ:=
  n*((1+f)*b/a+2*p*g+a*u^2/b)+dn*(2*a^2*u/b)
def firstBoundary (n dn a b u du db:ℝ):ℝ:=
  2*dn*a^2*u/b+2*n*(2*a*u^2+a^2*du)/b-2*n*a^2*u*db/b^2
theorem reduce (n dn a b p u du db f g:ℝ) (ha:a≠0) (hb:b≠0):
    original n a b p u du db f g+firstBoundary n dn a b u du db=lag n dn a b p u f g:=by
  unfold original spin firstBoundary lag;field_simp [ha,hb];ring
/-- The discarded term is the derivative of a genuine boundary expression. -/
theorem boundary_derivative {n a b u:ℝ→ℝ} {x dn da db du:ℝ}
    (hn:HasDerivAt n dn x) (ha:HasDerivAt a da x) (hu:HasDerivAt u du x)
    (hb:HasDerivAt b db x) (hb0:b x≠0) (hd:u x=da):
    HasDerivAt (fun t=>2*n t*(a t)^2*u t/b t)
       (firstBoundary (n x) dn (a x) (b x) (u x) du db) x:=by
  have h:=((((hn.const_mul 2).mul (ha.pow 2)).mul hu).div hb hb0)
  convert h using 1
  unfold firstBoundary;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Function.comp_apply];rw [hd];field_simp [hb0];ring

def jacA (n dn a b u f:ℝ):ℝ:=n*(-(1+f)*b/a^2+u^2/b)+dn*4*a*u/b
def jacB (n dn a b u f:ℝ):ℝ:=n*((1+f)/a-a*u^2/b^2)-dn*2*a^2*u/b^2
def jacK (n a b p df dg:ℝ):ℝ:=n*(df*b/a+2*p*dg)
def jacP (n g:ℝ):ℝ:=2*n*g
def jacU (n dn a b u:ℝ):ℝ:=n*2*a*u/b+dn*2*a^2/b
/-- Derivative along an arbitrary differentiable variation of all four
canonical fields and the spatial derivative u. The variation u̇ is
independent at this jet level. -/
theorem jet {f g a b k p u:ℝ→ℝ} {x df dg da db dk dp du:ℝ} (n dn:ℝ)
    (hf:HasDerivAt f df (k x)) (hg:HasDerivAt g dg (k x))
    (ha:HasDerivAt a da x) (hb:HasDerivAt b db x) (hk:HasDerivAt k dk x)
    (hp:HasDerivAt p dp x) (hu:HasDerivAt u du x) (a0:a x≠0) (b0:b x≠0):
    HasDerivAt (fun t=>lag n dn (a t) (b t) (p t) (u t) (f (k t)) (g (k t)))
      (jacA n dn (a x) (b x) (u x) (f (k x))*da+
       jacB n dn (a x) (b x) (u x) (f (k x))*db+
       jacK n (a x) (b x) (p x) df dg*dk+jacP n (g (k x))*dp+
       jacU n dn (a x) (b x) (u x)*du) x:=by
  have F:=hf.comp x hk
  have G:=hg.comp x hk
  have h:=((((((F.const_add 1).mul hb).div ha a0).add ((hp.const_mul 2).mul G)).add
    ((ha.mul (hu.pow 2)).div hb b0)).const_mul n).add
    (((((ha.pow 2).const_mul 2).mul hu).div hb b0).const_mul dn)
  apply HasDerivAt.congr_deriv h
  unfold jacA jacB jacK jacP jacU;simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.div_apply,Function.comp_apply];field_simp [a0,b0];ring
#print axioms reduce
#print axioms boundary_derivative
#print axioms jet
end
end LQG.Canonical.Sphere
