import LQG.Kinematics.WilsonTwoPetalMatrix
/-! Binary polynomial model of the actual spin-j holonomy (n=2j). Two formal
derivatives are taken on the syntax, with Euler homogeneity, equality of mixed
partials and the matrix substitution chain rule proved, not tensor assumptions.
Physical SU(2) is a subgroup of the determinant-one matrices treated here. -/
namespace LQG.Kinematics.Matter.Binary
open Lean.Grind TwoPetal
variable {K:Type} [CommRing K]
inductive Poly (K:Type) where
 | c (k:K) | x | y | add (l r:Poly K) | mul (l r:Poly K)
def eval (x y:K):Poly K→K
 | .c t=>t | .x=>x | .y=>y | .add p q=>eval x y p+eval x y q | .mul p q=>eval x y p*eval x y q
def deriv (d:Bool):Poly K→Poly K
 | .c _=>.c 0 | .x=>.c (if d then 0 else 1) | .y=>.c (if d then 1 else 0)
 | .add p q=>.add (deriv d p) (deriv d q)
 | .mul p q=>.add (.mul (deriv d p) q) (.mul p (deriv d q))
inductive Hom : Nat→Poly K→Prop
 | zero (n:Nat):Hom n (.c 0)
 | constant (t:K):Hom 0 (.c t)
 | x:Hom 1 .x | y:Hom 1 .y
 | add {a p q}:Hom a p→Hom a q→Hom a (.add p q)
 | mul {a b p q}:Hom a p→Hom b q→Hom (a+b) (.mul p q)
def countK (K:Type) [CommRing K]:Nat→K | 0=>0 | t+1=>countK K t+1
theorem count_add (a b:Nat):countK K (a+b)=countK K a+countK K b:=by
 induction b with
 | zero=>dsimp [countK];grind
 | succ b ih=>simp only [Nat.add_succ,countK,ih];grind
def D (d:Bool) (x y:K) (p:Poly K):K:=eval x y (deriv d p)
theorem euler {n:Nat} {p:Poly K} (h:Hom n p) (x y:K):
 x*D false x y p+y*D true x y p=countK K n*eval x y p:=by
 induction h with
 | zero|constant|x|y=>dsimp [D,deriv,eval,countK];grind
 | add a b ha hb=>dsimp [D,deriv,eval] at *;grind
 | mul a b ha hb=>dsimp [D,deriv,eval] at *;rw [count_add];grind
theorem mixed (p:Poly K) (x y:K):
 D true x y (deriv false p)=D false x y (deriv true p):=by
 induction p with
 | c|x|y=>rfl
 | add a b ha hb=>dsimp [D,deriv,eval] at *;grind
 | mul a b ha hb=>dsimp [D,deriv,eval] at *;grind

def scale (r:K) (p:Poly K):Poly K:=.mul (.c r) p
def lin (a b:K):Poly K:=.add (scale a .x) (scale b .y)
def sub (g:M K):Poly K→Poly K
 | .c r=>.c r | .x=>lin g.a g.c | .y=>lin g.b g.d
 | .add a b=>.add (sub g a) (sub g b) | .mul a b=>.mul (sub g a) (sub g b)
def xg (g:M K) (x y:K):K:=g.a*x+g.c*y
def yg (g:M K) (x y:K):K:=g.b*x+g.d*y
theorem pull (g:M K) (p:Poly K) (x y:K):eval x y (sub g p)=eval (xg g x y) (yg g x y) p:=by
 induction p with
 | c|x|y=>rfl
 | add a b ha hb=>dsimp [sub,eval];rw [ha,hb]
 | mul a b ha hb=>dsimp [sub,eval];rw [ha,hb]
theorem chain (g:M K) (p:Poly K) (x y:K):
 D false x y (sub g p)=g.a*D false (xg g x y) (yg g x y) p+g.b*D true (xg g x y) (yg g x y) p ∧
 D true x y (sub g p)=g.c*D false (xg g x y) (yg g x y) p+g.d*D true (xg g x y) (yg g x y) p:=by
 induction p with
 | c|x|y=>constructor <;> dsimp [D,deriv,eval,sub,lin,scale] <;> grind
 | add a b ha hb=>constructor <;> dsimp [D,deriv,sub,eval] at * <;> grind
 | mul a b ha hb=>
   have u:=pull g a x y;have v:=pull g b x y
   constructor <;> dsimp [D,deriv,sub,eval] at * <;> grind

theorem rep_mul (g h:M K) (p:Poly K) (x y:K):
 eval x y (sub g (sub h p))=eval x y (sub (g.prod h) p):=by
 simp only [pull];congr 1 <;> dsimp [xg,yg,M.prod] <;> grind
#print axioms euler
#print axioms chain
end LQG.Kinematics.Matter.Binary
