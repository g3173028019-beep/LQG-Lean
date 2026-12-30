import Std
/-! The true Hessian distribution of the affine interpolant to x²
is not postulated. First integrate by parts in each flat strip and
then telescope the endpoint data. Every interior hinge contributes
2h times the test value and no derivatives-of-delta survive. This
is the algebraic boundary term for the Regge/Penrose null wave; seam
and physical-boundary terms are kept explicitly until tests vanish. -/
namespace LQG.Continuum.HingeComb
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R:Type}[CommRing R]
def knot (h:R)(n:Nat):R:=(n:R)*h
def slope (h:R)(n:Nat):R:=(2*(n:R)+1)*h
def strip (h:R)(f df:Nat→R)(n:Nat):R:=
 (knot h (n+1))^2*df (n+1)-(knot h n)^2*df n-slope h n*(f (n+1)-f n)
def through (f:Nat→R):Nat→R | 0=>0 | n+1=>through f n+f n
def internal (f:Nat→R)(n:Nat):R:=through (fun j=>f (j+1)) n
theorem telescopes (h:R)(f df:Nat→R)(n:Nat):
 through (strip h f df) (n+1)=
 (knot h (n+1))^2*df (n+1)-slope h n*f (n+1)+h*f 0+2*h*internal f n:=by
 induction n with
 | zero=>simp only [through,strip,internal,knot,slope,Semiring.natCast_zero];grind
 | succ n ih=>
   rw [through,ih];change _= _-_*_+_+2*h*(internal f n+f (n+1))
   simp only [strip,knot,slope,Semiring.natCast_succ];grind only
theorem no_boundary_sources (h:R)(f df:Nat→R)(n:Nat)(left:f 0=0)
 (right:f (n+1)=0)(normal:df (n+1)=0):
 through (strip h f df) (n+1)=2*h*internal f n:=by
 rw [telescopes,left,right,normal];grind
/-- Fits a genuine two-dimensional separated field F(x,y)=f(x)g(y).
Quadrature errors on the two oriented physical hinge sheets enter
with OPPOSITE signs in Ricci and the SAME sign in the wave response. -/
theorem dual_window (A fx fy X Y:R):
 2*A*(X*fy-fx*Y)=2*A*((X-fx)*fy-fx*(Y-fy)) ∧
 2*A*(X*fy+fx*Y)-4*A*fx*fy=2*A*((X-fx)*fy+fx*(Y-fy)):=by grind
#print axioms telescopes
#print axioms no_boundary_sources
end LQG.Continuum.HingeComb
