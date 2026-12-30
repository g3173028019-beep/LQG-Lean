import LQG.Geometry.SchwingerShapeReduction
/-! Exact arbitrary-spin shape transfer in homogeneous bracket matchings.
For n=2j choose F_k=u^(n−k)v^k. The 01 and 02 area measurements act
triangularly in opposite directions (coefficients k² and (n−k)²);
the 12 measurement is their tridiagonal complement. -/
namespace LQG.Geometry.EqualSpinShapeTransfer
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourSpinorJets
set_option maxHeartbeats 1600000
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def first : Nat→R→R
 | 0,_=>0 | n+1,x=>((n:R)+1)*x^n
def second : Nat→R→R
 | 0,_=>0 | 1,_=>0 | n+2,x=>((n:R)+2)*((n:R)+1)*x^n

theorem euler1 (n:Nat) (x:R) : x*first n x=(n:R)*x^n := by
 cases n <;> simp only [first,Semiring.pow_succ,Semiring.natCast_succ] <;> grind
theorem euler2 (n:Nat) (x:R) : x*second n x+first n x=(n:R)*first n x := by
 cases n with
 | zero=>simp [first,second];grind
 | succ n=>cases n <;> simp only [first,second,Semiring.pow_succ,Semiring.natCast_succ] <;> grind
theorem eulerSq (n:Nat) (x:R) : x^2*second n x=(n:R)*((n:R)-1)*x^n := by
 calc x^2*second n x = x*((x*second n x+first n x)-first n x) := by grind
      _ = (n:R)*(x*first n x)-x*first n x := by rw [euler2];grind
      _ = _ := by rw [euler1];grind

def powP (f:Poly R) : Nat→Poly R | 0=>.c 1 | n+1=>.mul (powP f n) f
def mon (a b:Nat) : Poly R := .mul (powP .u a) (powP .v b)
theorem du (n:Nat) (x y:R) : bEval (powP .u n) x y=⟨x^n,first n x,0,second n x,0,0⟩ := by
 induction n with
 | zero=>simp [bEval,powP,first,second,bc];grind
 | succ n ih=>
   rw [powP,bEval,ih]
   have e:=euler1 n x;have ee:=euler2 n x
   cases n with
   | zero=>simp [bEval,bu,bm,first,second];grind
   | succ n=>
     simp only [bEval,bu,bm,B.mk.injEq,Semiring.pow_succ,Semiring.natCast_succ,
       first,second] at e ee ⊢;grind
theorem dv (n:Nat) (x y:R) : bEval (powP .v n) x y=⟨y^n,0,first n y,0,0,second n y⟩ := by
 induction n with
 | zero=>simp [bEval,powP,first,second,bc];grind
 | succ n ih=>
   rw [powP,bEval,ih]
   have e:=euler1 n y;have ee:=euler2 n y
   cases n with
   | zero=>simp [bEval,bv,bm,first,second];grind
   | succ n=>
     simp only [bEval,bv,bm,B.mk.injEq,Semiring.pow_succ,Semiring.natCast_succ,
       first,second] at e ee ⊢;grind
theorem exponents (a b:Nat) (u v:R) : bEval (mon a b) u v=
  ⟨u^a*v^b,first a u*v^b,u^a*first b v,second a u*v^b,first a u*first b v,u^a*second b v⟩ := by
 simp only [mon,bEval,du,dv,bm,B.mk.injEq];grind

def lo (a b:Nat) (u v:R) := u^(a+1)*((b:R)*first b v)
def hi (a b:Nat) (u v:R) := v^(b+1)*((a:R)*first a u)
theorem lower_step (a b:Nat) (u v:R) : lo a (b+1) u v=((b:R)+1)^2*(u^(a+1)*v^b) := by
 simp only [lo,first,Semiring.natCast_succ];grind
theorem upper_step (a b:Nat) (u v:R) : hi (a+1) b u v=((a:R)+1)^2*(u^a*v^(b+1)) := by
 simp only [hi,first,Semiring.natCast_succ];grind

theorem chain01 (a b:Nat) (u v:R) :
   contractB (radial .ab u v) (bEval (mon a b) u v)=
   (a:R)*((a:R)+2*(b:R)+1)*(u^a*v^b)+lo a b u v := by
 rw [exponents];unfold contractB radial lo
 calc _ = 2*(u*first a u)*v^b+(u^2*second a u)*v^b+2*(u*first a u)*(v*first b v)+
           (u^a*u)*(v*second b v+first b v) := by grind
      _ = _ := by rw [euler1,eulerSq,euler1,euler2,Semiring.pow_succ];grind

theorem chain02 (a b:Nat) (u v:R) :
   contractB (radial .ac u v) (bEval (mon a b) u v)=
   (b:R)*(2*(a:R)+(b:R)+1)*(u^a*v^b)+hi a b u v := by
 rw [exponents];unfold contractB radial hi
 calc _ = 2*(v*first b v)*u^a+(v^2*second b v)*u^a+2*(u*first a u)*(v*first b v)+
           (v^b*v)*(u*second a u+first a u) := by grind
      _ = _ := by rw [euler1,eulerSq,euler1,euler2,Semiring.pow_succ];grind

theorem chain12 (a b:Nat) (u v:R) :
   contractB (radial .bc u v) (bEval (mon a b) u v)=
   ((a:R)^2+(b:R)^2)*(u^a*v^b)-hi a b u v-lo a b u v := by
 rw [exponents];unfold contractB radial hi lo
 calc _ = (u*first a u)*v^b+(u^2*second a u)*v^b+(v*first b v)*u^a+(v^2*second b v)*u^a-
             (v^b*v)*(u*second a u+first a u)-(u^a*u)*(v*second b v+first b v) := by grind
      _ = _ := by rw [euler1,eulerSq,euler1,eulerSq,euler2,euler2,Semiring.pow_succ,Semiring.pow_succ];grind

theorem physical_transfer (z:Boundary R) (a b:Nat) :
  let u:=U z; let v:=V z; let m:=u^a*v^b
  pairAct z .ab (mon a b)=(a:R)*((a:R)+2*(b:R)+1)*m+lo a b u v ∧
  pairAct z .ac (mon a b)=(b:R)*(2*(a:R)+(b:R)+1)*m+hi a b u v ∧
  pairAct z .bc (mon a b)=((a:R)^2+(b:R)^2)*m-hi a b u v-lo a b u v := by
 simp only [radial_action,chain01,chain02,chain12,and_self]
#print axioms physical_transfer
end LQG.Geometry.EqualSpinShapeTransfer
