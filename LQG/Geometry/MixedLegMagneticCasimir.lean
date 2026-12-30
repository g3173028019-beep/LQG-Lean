import Std
/-! The arbitrary-spin third leg in a measured 1/2,1/2,j volume triad.
Two oscillator occupancies, unnormalised Schwinger basis. Coordinate
fluxes are 2J, so the Casimir polynomial is n(n+2), not j(j+1). -/
namespace LQG.Geometry.MixedLegMagneticCasimir
open Lean.Grind Std
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
abbrev Wave (R:Type):=Nat→Nat→R
def E (f:Wave R):Wave R | 0,_=>0 | p+1,q=>((q:R)+1)*f p (q+1)
def F (f:Wave R):Wave R | _,0=>0 | p,q+1=>((p:R)+1)*f (p+1) q
def X (f:Wave R):Wave R:=fun p q=>E f p q+F f p q
def Y (i:R) (f:Wave R):Wave R:=fun p q=> -i*(E f p q-F f p q)
def Z (f:Wave R):Wave R:=fun p q=>((p:R)-(q:R))* f p q
def C (f:Wave R):Wave R:=fun p q=>((p:R)+(q:R))*((p:R)+(q:R)+2)*f p q
def comb (r s:R) (f h:Wave R):Wave R:=fun p q=>r*f p q+s*h p q
theorem eLin (r s:R) (f h:Wave R):E (comb r s f h)=comb r s (E f) (E h):=by
 funext p q;cases p <;> simp only [E,comb] <;> grind
theorem fLin (r s:R) (f h:Wave R):F (comb r s f h)=comb r s (F f) (F h):=by
 funext p q;cases q <;> simp only [F,comb] <;> grind
theorem eF (f:Wave R) (p q:Nat):E (F f) p q=(p:R)*((q:R)+1)*f p q:=by
 cases p <;> simp only [E,F,Semiring.natCast_zero,Semiring.natCast_succ] <;> grind
theorem fE (f:Wave R) (p q:Nat):F (E f) p q=(q:R)*((p:R)+1)*f p q:=by
 cases q <;> simp only [F,E,Semiring.natCast_zero,Semiring.natCast_succ] <;> grind
theorem car (i:R) (ii:i*i= -1) (f:Wave R) (p q:Nat):
 X (X f) p q+Y i (Y i f) p q+Z (Z f) p q=C f p q:=by
 have a:X f=comb 1 1 (E f) (F f):=by funext x y;unfold X comb;grind
 have b:Y i f=comb (-i) i (E f) (F f):=by funext x y;unfold Y comb;grind
 change E (X f) p q+F (X f) p q+ -i*(E (Y i f) p q-F (Y i f) p q)+Z (Z f) p q=_
 rw [a,b];simp only [eLin,fLin,comb,eF,fE,Z,C];grind
theorem eC (f:Wave R):E (C f)=C (E f):=by
 funext p q;cases p <;> simp only [E,C,Semiring.natCast_succ] <;> grind
theorem fC (f:Wave R):F (C f)=C (F f):=by
 funext p q;cases q <;> simp only [F,C,Semiring.natCast_succ] <;> grind
theorem xC (f:Wave R):X (C f)=C (X f):=by funext p q;simp only [X,eC,fC,C];grind
theorem yC (i:R) (f:Wave R):Y i (C f)=C (Y i f):=by funext p q;simp only [Y,eC,fC,C];grind
theorem zC (f:Wave R):Z (C f)=C (Z f):=by funext p q;simp only [Z,C];grind
#print axioms car
end LQG.Geometry.MixedLegMagneticCasimir
