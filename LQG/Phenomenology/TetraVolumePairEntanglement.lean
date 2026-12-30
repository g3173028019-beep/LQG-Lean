import Std
namespace LQG.Phenomenology.TetraVolumePairEntanglement
open Lean.Grind Std
variable {R:Type} [CommRing R]
def parity (p:Nat→R):Nat→R | 0=>p 0 | n+1=>p (n+1)-parity p n
theorem finite_volume_parity (p u:Nat→R)(q:R)(n:Nat)(zero:u 0=0)(rows:∀k,q*p k=u k+u (k+1)) : q*parity p n=u (n+1) := by
 induction n with
 | zero=>change q*p 0=u 1;have h:=rows 0;rw [zero] at h;grind
 | succ n ih=>change q*(p (n+1)-parity p n)=u (n+2);have h:=rows (n+1);grind
def hop (n k:Rat):Rat:=k^4*((n+1)^2-k^2)^2/(16*(4*k^2-1))
theorem spectral_projectors :
 (let a:=hop 3 1;let b:=hop 3 2;let c:=hop 3 3;let lo:Rat:=27/16;let hi:Rat:=315/16
  a=75/16 ∧ b=48/5 ∧ c=567/80 ∧ a+b+c=lo+hi ∧ a*c=lo*hi ∧ hi-lo=18 ∧
  (a-lo)/18=1/6 ∧ (a+b-lo)/18=7/10 ∧ (b+c-lo)/18=5/6 ∧ (c-lo)/18=3/10 ∧
  a*b/18^2=5/36 ∧ b*c/18^2=21/100):=by decide +kernel
theorem sharp_high (e p q r:Rat)(h0:6*p=e)(h1:10*q=7*(1-e))(h2:6*r=5*e):
 1-2*p-2*r=1-2*e ∧ 9+6*p-20*q-6*r=10*e-5 ∧ 3*(1-6*p+2*r)=3+2*e ∧
 (0≤1-2*p-2*r ∧ 0≤9+6*p-20*q-6*r ↔ 2*e=1):=by grind
theorem sharp_low (e p q r:Rat)(he:0≤e)(h0:6*p=5*e)(h1:10*q=3*(1-e))(h2:6*r=e):
 1-2*p-2*r=1-2*e ∧ 9+6*p-20*q-6*r=3+10*e ∧ 3*(1-6*p+2*r)=3-14*e ∧
 (0≤1-2*p-2*r ∧ 0≤1-6*p+2*r ↔ 14*e≤3) ∧ (p≤r ↔ e=0):=by grind
theorem commuting_mixture (w p q r t:Rat)(hp:12*p=5-4*w)(hq:20*q=3+4*w)(hr:12*r=1+4*w)(ht:20*t=7-4*w):
 1-2*p-2*r=0 ∧ 9+6*p-20*q-6*r=8*(1-w) ∧ 3*(1-6*p+2*r)=4*(2*w-1) ∧
 3*(1+34*p+20*q+6*r)=56-16*w ∧ (p≤r ↔ 1≤2*w) ∧ 2*q+6*r+12*t=5 ∧
 4*q+36*r+144*t=54-16*w:=by grind
def positive (x:Rat):Rat:=if 0≤x then x else 0
def twelveNeg (e:Rat):Rat:=positive (14*e-3)+3*positive (2*e-1)
private theorem bounds (x:Rat):0≤positive x ∧ x≤positive x:=by unfold positive;split <;> grind
theorem pair_exclusion (x y:Rat)(h:1≤2*(x+y)):¬(14*x≤3 ∧ 14*y≤3):=by grind
theorem three_readouts (x y z:Rat)(h:2*(x+y+z)=3):
 12≤twelveNeg x+twelveNeg y+twelveNeg z ∧
 (twelveNeg x+twelveNeg y+twelveNeg z=12→2*x=1 ∧ 2*y=1 ∧ 2*z=1):=by
 have a:=bounds (14*x-3);have b:=bounds (14*y-3);have c:=bounds (14*z-3)
 have d:=bounds (2*x-1);have e:=bounds (2*y-1);have f:=bounds (2*z-1)
 unfold twelveNeg;grind
end LQG.Phenomenology.TetraVolumePairEntanglement
#print axioms LQG.Phenomenology.TetraVolumePairEntanglement.finite_volume_parity
#print axioms LQG.Phenomenology.TetraVolumePairEntanglement.spectral_projectors
#print axioms LQG.Phenomenology.TetraVolumePairEntanglement.commuting_mixture
#print axioms LQG.Phenomenology.TetraVolumePairEntanglement.three_readouts
