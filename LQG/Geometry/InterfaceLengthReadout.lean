import Std
namespace LQG.Geometry.InterfaceLengthReadout
open Lean.Grind
variable {R : Type} [CommRing R]
structure W (R : Type) where
 a:R
 b:R
 c:R
 d:R
def plus (v w:W R):W R:=⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩
def sc (s:R) (v:W R):W R:=⟨s*v.a,s*v.b,s*v.c,s*v.d⟩
def delta (x z:R) (v:W R):W R:=⟨3*x*(v.c-v.b),2*z*v.b+3*x*v.d-x*v.a,x*v.a-2*z*v.c-3*x*v.d,x*(v.b-v.c)⟩
def sqd (x z:R) (v:W R):W R:=delta x z (delta x z v)
def h4 (v:W R):W R:=⟨3*v.a-9*v.d,9*v.b-3*v.c,9*v.c-3*v.b,3*v.d-v.a⟩
theorem three_measured (v:W R) : plus (sqd 0 2 v) (plus (sqd 1 (-1) v) (sqd (-1) (-1) v))=sc 4 (h4 v) := by
 simp only [plus,sqd,delta,sc,h4,W.mk.injEq];grind
theorem bell (v:W R):let w:=h4 v; w.a+3*w.d=0 ∧ w.a-3*w.d=6*(v.a-3*v.d) ∧ w.b+w.c=6*(v.b+v.c) ∧ w.b-w.c=12*(v.b-v.c):=by
 simp only [h4];grind
theorem product_sos (x z u w:R):2*(1-x*u-z*w)=(1-x^2-z^2)+(1-u^2-w^2)+(x-u)^2+(z-w)^2:=by grind
theorem unmatched : 2*((3:Rat)/4+4/3)-2*((8:Rat)/9+9/8)=(5:Rat)/36:=by decide +kernel
#print axioms three_measured
#print axioms bell
#print axioms product_sos
#print axioms unmatched
end LQG.Geometry.InterfaceLengthReadout
