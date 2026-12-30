import Std
namespace LQG.Phenomenology.ThiemannVerticalWeakLimit
open Lean.Grind Std
def cubic (u:Rat):Rat:=16-52*u+57*u^2-15*u^3
def bern (a b:Rat):Rat:=16*a^5+28*b*a^4+9*b^2*a^3+4*b^3*a^2+13*b^4*a+6*b^5
theorem exact_two_modes (u:Rat):
 16*(3*u-1)-8*u*(9*u+1)+3*u*(5*u^2+5*u+4)= -cubic u ∧ cubic u=bern (1-u) u:=by unfold cubic bern;grind
private theorem positive_bern (a b:Rat)(ha:0<a)(hb:0<b):0<bern a b:=by
 have a2:=OrderedRing.mul_pos ha ha;have a3:=OrderedRing.mul_pos a2 ha;have a4:=OrderedRing.mul_pos a3 ha;have a5:=OrderedRing.mul_pos a4 ha
 have b2:=OrderedRing.mul_pos hb hb;have b3:=OrderedRing.mul_pos b2 hb;have b4:=OrderedRing.mul_pos b3 hb;have b5:=OrderedRing.mul_pos b4 hb
 have z1:=OrderedRing.mul_pos hb a4;have z2:=OrderedRing.mul_pos b2 a3;have z3:=OrderedRing.mul_pos b3 a2;have z4:=OrderedRing.mul_pos b4 ha
 unfold bern;grind
theorem all_couplings (u:Rat)(hp:0<u)(hq:u<1):0<cubic u:=by
 rw [(exact_two_modes u).2];exact positive_bern _ _ (by grind) hp
theorem odd_block_jet (i j k b:Rat)(hk:2*k=i-j)(hb:2*b=i+j):
 -2*(i+j)*(-2*k-2*(k+1))-(4*b*(i+j)+6*(i+j)+2*(i^2+j^2-i-j))= -4*j*(2*j+i):=by grind
theorem weak_positive_split (g n2 cc cr:Rat):
 (1+3*g)*n2+g*cr-(1+g)*cc=(1+2*g)*(n2-cc)+g*(n2+cr+cc):=by grind
def firstMoment (a:Nat→Rat):Nat→Rat | 0=>0 | k+1=>firstMoment a k+(2*(k:Rat)+1)*(a k-a (k+1))
def prefixTail (a:Nat→Rat):Nat→Rat | 0=>0 | k+1=>prefixTail a k+a (k+1)
theorem repair_trace (a:Nat→Rat)(k:Nat):firstMoment a k=a 0+2*prefixTail a k-(2*(k:Rat)+1)*a k:=by
 induction k with
 | zero=>simp only [firstMoment,prefixTail,Rat.natCast_ofNat];grind
 | succ k ih=>simp only [firstMoment,prefixTail,Semiring.natCast_succ,ih];grind
theorem jacobi_variation (k lam l m r:Rat):
 (2*k+1)*(m-r)-(2*k-1)*(l-m)=8*k*lam*m ↔
 (2*k+1)*r+(2*k-1)*l=4*k*(1-2*lam)*m:=by grind
theorem true_boundary (lam x K E:Rat)(hx:x=2*lam-1)(hp:0<lam):
 x*K-(x+1)*E=(lam-1)*K ↔ K=2*E:=by
 rw [hx];constructor
 · intro h
   have z:lam*(K-2*E)=0:=by grind
   have v:=Rat.mul_eq_zero.mp z;grind
 · intro h;rw [h];grind
end LQG.Phenomenology.ThiemannVerticalWeakLimit
#print axioms LQG.Phenomenology.ThiemannVerticalWeakLimit.all_couplings
#print axioms LQG.Phenomenology.ThiemannVerticalWeakLimit.odd_block_jet
#print axioms LQG.Phenomenology.ThiemannVerticalWeakLimit.repair_trace
#print axioms LQG.Phenomenology.ThiemannVerticalWeakLimit.true_boundary
