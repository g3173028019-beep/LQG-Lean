import Init.Grind
/-! Two coupled closed interior faces on a genuine 8-simplex star union,
and six-source inversion of their full symmetric real Gaussian response. -/
namespace LQG.Continuum.ReggeEPRLDoubleClosedHinge
def simplices : List (List Nat) :=
 [[0,2,3,4,6],[0,1,3,4,6],[1,3,4,6,7],[2,3,4,6,8],
  [2,3,4,5,8],[3,4,6,8,9],[3,4,6,7,9],[3,4,5,8,9]]
def chooseK : Nat → List Nat → List (List Nat)
 | 0,_ => [[]]
 | _+1,[] => []
 | n+1,x::xs => (chooseK n xs).map (fun y=>x::y) ++ chooseK (n+1) xs
def sub (a b : List Nat) : Bool := a.all (fun x=>b.contains x)
def allFaces (card : Nat) := (simplices.flatMap (chooseK card)).eraseDups
def multiplicity (a : List Nat) := (simplices.filter (sub a)).length
def bd := (allFaces 4).filter (fun a=>multiplicity a==1)
def innerTet := (allFaces 4).filter (fun a=>multiplicity a==2)
def innerFaces := (allFaces 3).filter (fun a=> !(bd.any (sub a)))
def f : List Nat := [3,4,6]
def g : List Nat := [3,4,8]
theorem actual_internal_complex :
 bd.length=22 ∧ innerTet.length=9 ∧ innerFaces.length=2 ∧
 innerFaces.contains f=true ∧ innerFaces.contains g=true ∧
 multiplicity f=6 ∧ multiplicity g=4 := by decide +kernel
theorem every_simplex_has_a_private_probe :
 (simplices.all (fun s=>(chooseK 3 s).any (fun t=>multiplicity t==1)))=true := by decide +kernel

def cost (a b d x y : Rat) := a*x^2+2*b*x*y+d*y^2
def logI (u a b d x y p q : Rat) := u-cost a b d (x+p) (y+q)
theorem six_sources (u a b d x y t : Rat) :
 let f:=logI u a b d x y
 (f t 0+f (-t) 0-2*f 0 0= -2*a*t^2) ∧
 (f 0 t+f 0 (-t)-2*f 0 0= -2*d*t^2) ∧
 (f t t-f t 0-f 0 t+f 0 0= -2*b*t^2) ∧
 (f t 0-f (-t) 0= -4*t*(a*x+b*y)) ∧
 (f 0 t-f 0 (-t)= -4*t*(b*x+d*y)) := by
 dsimp [logI,cost]; repeat' constructor <;> grind
theorem recover_both (a b d x y : Rat) :
 d*(a*x+b*y)-b*(b*x+d*y)=(a*d-b^2)*x ∧
 a*(b*x+d*y)-b*(a*x+b*y)=(a*d-b^2)*y := by constructor <;> grind
theorem full_power : (44*8+5*9)+2-2*(10*8+4*9+2*2)=159 := by decide +kernel
#print axioms actual_internal_complex
#print axioms every_simplex_has_a_private_probe
#print axioms six_sources
end LQG.Continuum.ReggeEPRLDoubleClosedHinge
