import Std
namespace LQG.Canonical.MasterTorusGraviton
open Lean.Grind Std
inductive Ax | x | y | z deriving DecidableEq
variable {R : Type} [Field R]
def S (f : Ax → R) : R := f .x+f .y+f .z
def G (u : R) : Ax → Ax → Ax → R
 | .x,.x,.x => u | .x,.y,.y => -u | .x,.z,.z => -u
 | .y,.x,.y => u | .y,.y,.x => u | .z,.x,.z => u | .z,.z,.x => u | _,_,_ => 0
def dG (v : R) : Ax → Ax → Ax → Ax → R
 | .x,k,i,j => G v k i j | _,_,_,_ => 0
def ric (u v : R) (i j : Ax) : R := S fun k => dG v k k i j-dG v j k i k + S fun l => G u k k l*G u l i j-G u k j l*G u l i k
theorem scalar (u v : R) : (S fun i => ric u v i i)= -4*v-2*u^2 := by
 dsimp [S,ric,dG,G]; grind
theorem conformalScalar (a b c u v : R) (hu : a*u=2*b) (hv : a^2*v=2*a*c-2*b^2) : a^2*(S fun i => ric u v i i)= -8*a*c := by
 rw [scalar]; have hh := congrArg (fun t : R => t^2) hu; grind
def P (a b : R) : Ax → Ax → R
 | .y,.y => a | .z,.z => -a | .y,.z => b | .z,.y => b | _,_ => 0
def K (t a b : R) (i j : Ax) : R := (if i=j then t else 0)+P a b i j
theorem spatial (a b u : R) (i : Ax) : (S fun j => S fun l => G u i j l*P a b l j+G u j j l*P a b i l)=0 := by
 cases i <;> dsimp [S,G,P] <;> grind
theorem kinetic (t a b : R) : (S fun i => S fun j => (K t a b i j)^2)-(S fun i => K t a b i i)^2 = 2*(a^2+b^2)-6*t^2 := by
 simp [S,K,P]; grind
#print axioms conformalScalar
#print axioms spatial
#print axioms kinetic
end LQG.Canonical.MasterTorusGraviton
