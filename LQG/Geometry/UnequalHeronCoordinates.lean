import LQG.Geometry.UnequalVolumeColumns
import LQG.Geometry.FourSpinLabelGap
/-! Reconstitute the two physical triangular areas from independent
magnetic face labels and the measured signed-volume coefficients. -/
namespace LQG.Geometry.UnequalHeronCoordinates
open Lean.Grind Std
open LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.FourSpinLabelGap
open LQG.Geometry.HeronReducedFlux (triangle)
def n (m:Spins):Rat:=rankDegree m
def a (m:Spins):Rat:=A m
def c (m:Spins):Rat:=C m
def e (m:Spins):Rat:=E m
def g (m:Spins):Rat:=c m+e m
def left0 (m:Spins):=half (lo (m .a) (m .b) (m .c) (m .d))
def left1 (m:Spins):=half (low (m .a) (m .b) (m .c) (m .d))
def right0 (m:Spins):=half (hi (m .a) (m .b) (m .c) (m .d))+1
def right1 (m:Spins):=half (high (m .a) (m .b) (m .c) (m .d))+1

theorem difsq (C E:Nat):((dif C E:Nat):Rat)^2=((C:Rat)-(E:Rat))^2:=by
 by_cases h:C≤E
 · have q:=congrArg (fun x:Nat=>(x:Rat)) (show (E-C)+C=E by omega)
   simp only [Semiring.natCast_add] at q
   simp only [dif,ite_eq_left h];grind
 · have q:=congrArg (fun x:Nat=>(x:Rat)) (show (C-E)+E=C by omega)
   simp only [Semiring.natCast_add] at q
   simp only [dif,ite_eq_right h];grind

theorem sides (m:Spins) (T:Nat) (h:admissible m T):
 2*left0 m=g m ∧ (2*left1 m)^2=(c m-e m)^2 ∧
 right0 m=n m+left0 m+1 ∧ right1 m=n m+left0 m+a m+1:=by
 have L:=lower m T h;have U:=upper m T h
 have lo:=half_id (lo (m .a) (m .b) (m .c) (m .d));rw [←L.1,Semiring.natCast_add] at lo
 have mi:=half_id (low (m .a) (m .b) (m .c) (m .d));rw [←L.2] at mi
 have hi:=half_id (hi (m .a) (m .b) (m .c) (m .d));rw [←U.1] at hi
 have ma:=half_id (high (m .a) (m .b) (m .c) (m .d));rw [←U.2] at ma
 simp only [Semiring.natCast_add,Semiring.natCast_mul] at hi ma
 simp only [left0,left1,right0,right1,←L.1,←L.2,←U.1,←U.2,g,e,c,n,a]
 exact ⟨lo,by rw [mi,difsq],by grind,by grind⟩

theorem factors (m:Spins) (T:Nat) (h:admissible m T) (b:Rat):
 let j:=left0 m+b
 j^2-(left0 m)^2=b*(b+g m) ∧ j^2-(left1 m)^2=(b+c m)*(b+e m) ∧
 (right0 m)^2-j^2=(n m+1-b)*(n m+b+g m+1) ∧
 (right1 m)^2-j^2=(n m+a m+1-b)*(n m+a m+b+g m+1):=by
 have h:=sides m T h
 have V:=h.2.1;have U:=h.1;have A:=h.2.2.1;have B:=h.2.2.2
 let u:=left0 m;let v:=left1 m;change 2*u=g m at U
 change (2*v)^2=(c m-e m)^2 at V
 have H:2*u=c m+e m:=U
 have sq:=congrArg (fun x:Rat=>x^2) H
 dsimp only;rw [A,B];change (u+b)^2-u^2=_ ∧ (u+b)^2-v^2=_ ∧ (_+u+1)^2-(u+b)^2=_ ∧ (_+u+_+1)^2-(u+b)^2=_
 refine ⟨?_,?_,?_,?_⟩
 · rw [←U];grind
 · have z:u^2-v^2=c m*e m:=by grind
   rw [show (u+b)^2-v^2=b^2+2*u*b+(u^2-v^2) by grind,z,H];grind
 · rw [←U];grind
 · rw [←U];grind

theorem reorder (p q r s:Rat):(p*q)*(r*s)=(q*s)*(p*r):=by grind
theorem product (m:Spins) (T:Nat) (h:admissible m T) (b:Rat):
 let j:=left0 m+b
 triangle (half (m .a)) (half (m .b)) j*triangle (half (m .c)) (half (m .d)) j=
 (b*(b+c m)*(b+e m)*(b+g m))*
 ((n m+1-b)*(n m+a m+1-b)*(n m+b+g m+1)*(n m+a m+b+g m+1)):=by
 let j:=left0 m+b
 have l:=sorted_difference (m .a) (m .b) (m .c) (m .d) j
 have u:=sorted_sum (m .a) (m .b) (m .c) (m .d) j
 change (j^2-(left0 m)^2)*(j^2-(left1 m)^2)=_ at l
 change ((right0 m)^2-j^2)*((right1 m)^2-j^2)=_ at u
 have F:=factors m T h b
 change j^2-(left0 m)^2=_ ∧ j^2-(left1 m)^2=_ ∧ (right0 m)^2-j^2=_ ∧ (right1 m)^2-j^2=_ at F
 dsimp only
 calc _=((j^2-(left0 m)^2)*(j^2-(left1 m)^2))*(((right0 m)^2-j^2)*((right1 m)^2-j^2)):=by
       rw [l,u];exact reorder _ _ _ _
      _=_:=by rw [F.1,F.2.1,F.2.2.1,F.2.2.2];grind
#print axioms product
end LQG.Geometry.UnequalHeronCoordinates
