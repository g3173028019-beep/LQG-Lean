import LQG.Canonical.ChangingSpinThreshold
/-! A finite variational witness on the signed changing-spin tree.
A rational upper envelope is a certificate for the energy of a
CONSTRUCTED vector, not an assumption about the unknown true Schur
pivots. Only the trace of the constructed vector at its root is fixed
to one. This works even if an earlier true pivot was already negative. -/
namespace LQG.Canonical.RiccatiTrial
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def valid(n t:Nat):Prop:=n≤24 ∧ t+n≤30
instance(n t:Nat):Decidable (valid n t):=inferInstanceAs (Decidable (_∧_))
theorem down_valid(n t:Nat)(b:Bool)(ok:valid (n+1) t):valid n (nextT t b):=by
  dsimp only [valid] at *;unfold nextT ShellRates.next;cases b <;>simp <;>omega
def gRat:Rat:=203/100
abbrev coeff(U:Nat→Nat→Rat)(n t:Nat)(b:Bool):Rat:=(U n (nextT t b))⁻¹
def stepBound(D:Nat→Rat)(U:Nat→Nat→Rat)(n t:Nat):Rat:=
  let k:=fun b=>coeff U n t b
  D t + ShellRates.rate (t+1) true*((k true)^2*U n (nextT t true)-2*k true) +
        ShellRates.rate (t+1) false*((k false)^2*U n (nextT t false)-2*k false)
def test {J:RatLift R}(Q:Roots J)(U:Nat→Nat→Rat):(n:Nat)→(t:Nat)→V n→R
  | _,_,.root=>1
  | n+1,t,.child b p=> -(signed Q t b*J.f (coeff U n t b))*test Q U n (nextT t b) p
private theorem Jsq(J:RatLift R)(x:Rat):J.f (x^2)=J.f x^2:=by
  rw [show x^2=x*x by grind,J.times];grind
private theorem Jsub(J:RatLift R)(x y:Rat):J.f (x-y)=J.f x-J.f y:=by
  have e:=J.plus (x-y) y;rw [show x-y+y=x by grind] at e;grind
private theorem Jtwo(J:RatLift R):J.f 2=2:=by rw [show (2:Rat)=1+1 by decide +kernel,J.plus,J.one];grind
private theorem hop2{J:RatLift R}(Q:Roots J)(t:Nat)(b:Bool):(signed Q t b)^2=J.f (ShellRates.rate (t+1) b):=by
  have e:=Q.square _ (Rat.le_of_lt (ShellRates.all_positive (t+1) b))
  cases b <;>simp only [signed,ite_true,ite_false,Bool.false_eq_true] <;>grind

theorem energy_cert {J:RatLift R}(Q:Roots J)(D:Nat→Rat)(U:Nat→Nat→Rat)
    (upper:∀t,t≤30→J.f gRat*onSite Q t≤J.f (D t))
    (start:∀t,t≤30→D t≤U 0 t)
    (step:∀n t,valid (n+1) t→stepBound D U n t≤U (n+1) t)
    (n t:Nat)(ok:valid n t):
    eng Q (J.f gRat) n t (test Q U n t)≤J.f (U n t):=by
  induction n generalizing t with
  | zero=>
    have h:=upper t (by have b:=ok.2;omega)
    have e:=J_mono J _ _ (start t (by have b:=ok.2;omega))
    simp only [eng,energy,test,hopping,weighted];grind
  | succ n ih=>
    have p:=upper t (by have a:=ok.2;omega)
    let a:=signed Q t;let k:=fun b=>J.f (coeff U n t b);let C:=fun b:Bool=>test Q U n (nextT t b)
    let E:=fun b:Bool=>eng Q (J.f gRat) n (nextT t b) (C b)
    have est(b:Bool): (a b*k b)^2*E b≤(a b*k b)^2*J.f (U n (nextT t b)):=
      OrderedRing.mul_le_mul_of_nonneg_left (ih _ (down_valid n t b ok)) OrderedRing.sq_nonneg
    have node:eng Q (J.f gRat) (n+1) t (test Q U (n+1) t)=
        J.f gRat*onSite Q t-2*(a true)^2*k true-2*(a false)^2*k false+
        (a true*k true)^2*E true+(a false*k false)^2*E false:=by
      dsimp only [eng,energy,E,C,a,k]
      simp only [weighted,hopping,test,w_scale,h_scale]
      grind
    have lift:=J_mono J _ _ (step n t ok)
    unfold stepBound at lift
    simp only [J.plus,J.times,Jsq,Jsub,Jtwo,←hop2 Q] at lift
    have e:=est true;have f:=est false
    change J.f (D t)+(a true)^2*((k true)^2*J.f (U n (nextT t true))-2*k true)+
      (a false)^2*((k false)^2*J.f (U n (nextT t false))-2*k false)≤_ at lift
    rw [node];grind
#print axioms energy_cert
end LQG.Canonical.RiccatiTrial
