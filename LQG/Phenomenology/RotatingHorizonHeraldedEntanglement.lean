import Std
namespace LQG.Phenomenology.HorizonHeraldedEntanglement
open Lean.Grind Std
def fac:Nat→Nat | 0=>1 | n+1=>(n+1)*fac n
def shellDen (m j:Nat):Nat:=fac m*fac (m+2*j+1)
theorem shell_step (m j:Nat):
    (m+1)*shellDen m (j+1)=(m+2*j+3)*shellDen (m+1) j:=by
  unfold shellDen
  rw [show m+2*(j+1)+1=(m+2*j+2)+1 by omega,show m+1+2*j+1=m+2*j+2 by omega]
  rw [show fac ((m+2*j+2)+1)=((m+2*j+2)+1)*fac (m+2*j+2) from rfl,
      show fac (m+1)=(m+1)*fac m from rfl];grind
theorem last_antisymmetric (r:Nat):shellDen 1 r=fac (2*(r+1)):=by
  unfold shellDen;rw [show 1+2*r+1=2*(r+1) by omega];change 1*_= _;omega
theorem original_T_rows (v w x y p q r:Rat) (norm:v+w+x+y=1)
    (g0:4*p=v)(g1:20*q=9*v+6*w)(g2:4*r=v+2*w+2*x):
    y=1-2*p-2*r ∧ 9*y+6*x=9+6*p-20*q-6*r ∧
    y+2*x+2*w=1-6*p+2*r ∧ y+4*x+10*w+20*v=1+34*p+20*q+6*r:=by grind
theorem ppt_simplex (p q r:Rat)(hp:0≤p)(hq:0≤q)(hr:0≤r)
    (h0:2*(p+r)≤1)(h1:20*q≤9+6*p-6*r)(h2:6*p≤1+2*r):
    p+q+r≤1 ∧ 0≤1+34*p+20*q+6*r:=by grind
theorem product_prism (p r:Rat)(hp:0≤p)(hr:p≤r)(h:2*(p+r)≤1):
    let u:=1-2*p-2*r;let v:=2*r-2*p;let w:=4*p
    0≤u ∧ 0≤v ∧ 0≤w ∧ u+v+w=1 ∧ 2*v+w=4*r ∧ 9*u+6*v+9*w=9+6*p-6*r:=by
  dsimp;grind
def prim (a b r:Rat):Rat:=3*((9*a+3*a^2)*r+(9*b-6*a+6*a*b)*r^2/2+b*(b-2)*r^3)/10
def lowerPPT:Rat:=prim (1/6) (1/3) (1/4)
def upperPPT:Rat:=prim (1/2) (-1) (1/2)-prim (1/2) (-1) (1/4)
def boundEntangled:Rat:=lowerPPT-prim 0 1 (1/4)
theorem Haar_fractions :lowerPPT=53/384 ∧ upperPPT=9/128 ∧
    1-lowerPPT-upperPPT=19/24 ∧ boundEntangled=7/120 ∧
    lowerPPT+upperPPT-boundEntangled=3/20 ∧
    boundEntangled/(lowerPPT+upperPPT)=7/25:=by decide +kernel
theorem four_magnetic_rows :
    (let p:Rat:=1/8;let q:Rat:=0;let r:Rat:=0
     (1-2*p-2*r)/4=3/16 ∧ (9+6*p-20*q-6*r)/60=13/80 ∧
     (1-6*p+2*r)/20=1/80 ∧ (1+34*p+20*q+6*r)/140=3/80 ∧
     1/4-p-(1-2*p-2*r)/4= -1/16 ∧ (1+1/7)/4=(2/7:Rat)):=by decide +kernel
end LQG.Phenomenology.HorizonHeraldedEntanglement
#print axioms LQG.Phenomenology.HorizonHeraldedEntanglement.original_T_rows
#print axioms LQG.Phenomenology.HorizonHeraldedEntanglement.Haar_fractions
#print axioms LQG.Phenomenology.HorizonHeraldedEntanglement.four_magnetic_rows
