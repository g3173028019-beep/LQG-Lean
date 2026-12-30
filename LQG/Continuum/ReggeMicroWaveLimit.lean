import Init.Grind
/-! Alternating actual null cuts whose curvature averages to zero
but whose accumulated ray and scalar dynamics need not. The matrix,
iterated recurrence, cell-locked path, and canonical symbol average
are exact. The angular/temporal limit is a separate analytic argument. -/
namespace LQG.Continuum.ReggeMicroWave
open Std Lean.Grind
variable {R:Type} [CommRing R]
def drift (d:R)(z:R × R):R × R:=(z.1+d*z.2,z.2)
def lens (g:R)(z:R × R):R × R:=(z.1,z.2+g*z.1)
def patch (w:R)(z:R × R):R × R:=(z.1,z.2+w)
def cell (d g:R)(z:R × R):R × R:=
 lens g (drift d (lens (-2*g) (drift d (lens g z))))
def locked (d w:R)(z:R × R):R × R:=
 patch w (drift d (patch (-2*w) (drift d (patch w z))))
def C (d g:R):R:=1-2*d^2*g^2
def B (d g:R):R:=2*d*(1-d*g)
def D (d g:R):R:= -2*d*g^2*(1+d*g)
theorem matrix (d g:R)(z:R × R):
 cell d g z=(C d g*z.1+B d g*z.2,D d g*z.1+C d g*z.2):=by
 unfold cell drift lens C B D;simp;congr 1 <;> grind
theorem symplectic (d g:R):C d g*C d g-B d g*D d g=1:=by unfold C B D;grind
def iter (d g x p:R):Nat → R × R
| 0 => (x,p)
| n+1 => cell d g (iter d g x p n)
theorem position_recurrence (d g x p:R)(n:Nat):
 (iter d g x p (n+2)).1=
 2*C d g*(iter d g x p (n+1)).1-(iter d g x p n).1:=by
 simp only [iter,matrix]
 have e:=symplectic d g
 grind
theorem patch_exact (d w x p:R):locked d w (x,p)=(x+2*d*p,p):=by
 unfold locked drift patch;simp;congr 1 <;> grind
theorem patch_forever (d w x:R)(n:Nat):
 Nat.rec (x,0) (fun _ z=>locked d w z) n=(x,0):=by
 induction n with
 | zero => rfl
 | succ n ih => simp only [Nat.rec,ih];rw [patch_exact];congr 1 <;> grind
/-- Weyl averaging also cancels mixed anticommutators at operator
level; this is the resulting exact canonical polynomial. -/
theorem momentum_sum (px py k g x y:R):
 (px+k*g*x)^2+(py-k*g*y)^2+(px-k*g*x)^2+(py+k*g*y)^2=
 2*(px^2+py^2+k^2*g^2*(x^2+y^2)):=by grind
#print axioms position_recurrence
#print axioms patch_forever
end LQG.Continuum.ReggeMicroWave
