import LQG.Canonical.ChangingSpinSpineGreen
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open Finset
def m (g c r:ℝ)(hr:0<r):ℂ:=sol g c r hr 0 []
def rho (g c r:ℝ)(hr:0<r):ℂ:=ratio (sol g c r hr 0)
def geom (s:ℂ)(n:ℕ):ℂ:=∑k∈range (n+1),s^(2*k)
theorem geom_succ (s:ℂ)(n:ℕ):geom s (n+1)=geom s n+s^(2*(n+1)):=by unfold geom;rw [sum_range_succ]
theorem column_zero (g c r:ℝ)(hr:0<r)(n:ℕ):sol g c r hr 0 (spine n)=rho g c r hr^n*m g c r hr:=
 resolvent_profile g (by simp [spectralZ,hr.ne']) (solves g c r hr 0) n
theorem row_zero (g c r:ℝ)(hr:0<r)(n:ℕ):sol g c r hr n []=rho g c r hr^n*m g c r hr:=by
 induction n with
 | zero=>simp [m]
 | succ n ih=>
   rw [next];change S (sol g c r hr n) []-(sol g c r hr n []*(dn:ℂ))*m g c r hr=_
   rw [shifted_root,ih,pow_succ];change _=_*(-(m g c r hr*(dn:ℂ)))*_;ring
theorem entry_step (g c r:ℝ)(hr:0<r)(i n:ℕ):
 sol g c r hr (n+1) (spine (i+1))=sol g c r hr n (spine i)+(rho g c r hr)^(i+n+2)*m g c r hr:=by
 rw [next];change S (sol g c r hr n) (spine (i+1))-(sol g c r hr n []*(dn:ℂ))*sol g c r hr 0 (spine (i+1))=_
 have h:S (sol g c r hr n) (spine (i+1))=sol g c r hr n (spine i):=by rw [←spine_step,shifted_at]
 rw [h,row_zero,column_zero,show i+n+2=n+(i+1)+1 by omega,pow_succ (rho g c r hr) (n+(i+1)),pow_add (rho g c r hr) n (i+1)]
 have R:rho g c r hr= -(m g c r hr*(dn:ℂ)):=rfl
 rw [R];ring
theorem below (g c r:ℝ)(hr:0<r)(n d:ℕ):sol g c r hr n (spine (d+n))=rho g c r hr^d*m g c r hr*geom (rho g c r hr) n:=by
 induction n with
 | zero=>simpa [geom] using column_zero g c r hr d
 | succ n ih=>
   rw [show d+(n+1)=d+n+1 by omega,entry_step,ih,geom_succ,show d+n+n+2=d+2*(n+1) by omega,pow_add];ring
theorem above (g c r:ℝ)(hr:0<r)(n d:ℕ):sol g c r hr (d+n) (spine n)=rho g c r hr^d*m g c r hr*geom (rho g c r hr) n:=by
 induction n with
 | zero=>simpa [geom] using row_zero g c r hr d
 | succ n ih=>
   rw [show d+(n+1)=d+n+1 by omega,entry_step,ih,geom_succ,show n+(d+n)+2=d+2*(n+1) by omega,pow_add];ring
theorem diagonal (g c r:ℝ)(hr:0<r)(n:ℕ):sol g c r hr n (spine n)=m g c r hr*geom (rho g c r hr) n:=by simpa using below g c r hr n 0
#print axioms below
#print axioms above
#print axioms diagonal
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
