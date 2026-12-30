import LQG.Geometry.MixedLegMagneticCasimir
import LQG.Geometry.PhysicalPauliPermutations
/-! One traced half-spin coupled to arbitrary Schwinger occupation.
The real magnetic dot operator T=4J_half·J_heavy satisfies T²+2T=C
with the actual doubled Casimir C=n(n+2), on *all* occupations. -/
namespace LQG.Geometry.HalfHeavyPairOperator
open Lean.Grind Std LQG.Geometry.MixedLegMagneticCasimir
open LQG.Geometry.PhysicalPauliPermutations (pauli)
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
abbrev Node (R:Type):=Bool→Wave R
def T (f:Node R):Node R
 | false=>fun p q=> Z (f false) p q+2*F (f true) p q
 | true=>fun p q=>2*E (f false) p q-Z (f true) p q
def raw (i:R) (f:Node R) (b:Bool) (p q:Nat):R:=
 pauli i .x (fun k=>X (f k) p q) b+pauli i .y (fun k=>Y i (f k) p q) b+pauli i .z (fun k=>Z (f k) p q) b
theorem from_pauli (i:R) (ii:i*i= -1) (f:Node R) (b:Bool) (p q:Nat):raw i f b p q=T f b p q:=by
 cases b <;> simp only [raw,T,pauli,X,Y] <;> grind
theorem mag_square (f:Node R) (b:Bool) (p q:Nat):
 T (T f) b p q+2*T f b p q=C (f b) p q:=by
 have fz:F (Z (f true)) p q=Z (F (f true)) p q+2*F (f true) p q:=by
   cases q <;> simp only [F,Z,Semiring.natCast_succ,Semiring.natCast_zero] <;> grind
 have ez:E (Z (f false)) p q=Z (E (f false)) p q-2*E (f false) p q:=by
   cases p <;> simp only [E,Z,Semiring.natCast_succ,Semiring.natCast_zero] <;> grind
 have h:T f true=comb 2 (-1) (E (f false)) (Z (f true)):=by funext a c;simp only [T,comb];grind
 have k:T f false=comb 1 2 (Z (f false)) (F (f true)):=by funext a c;simp only [T,comb];grind
 cases b
 · change Z (T f false) p q+2*F (T f true) p q+2*T f false p q=_
   rw [h,fLin];simp only [comb,fE,fz,Z,C,T];grind
 · change 2*E (T f false) p q-Z (T f true) p q+2*T f true p q=_
   rw [k,eLin];simp only [comb,eF,ez,Z,C,T];grind
#print axioms from_pauli
#print axioms mag_square
end LQG.Geometry.HalfHeavyPairOperator
