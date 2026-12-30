import Std
namespace LQG.SpinFoam.SymmetricTetraTransport
structure M where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq
def mul (x y : M) : M := ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
 x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def sub (x y : M) : M := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def p : M := ⟨-1,1,0,1⟩
def q : M := ⟨1,0,1,-1⟩
def ident : M := ⟨1,0,0,1⟩
def k := sub (mul p q) (mul q p)
theorem standardRelations : mul p p=ident ∧ mul q q=ident ∧
 mul (mul (mul p q) (mul p q)) (mul p q)=ident ∧
 mul k k=⟨-3,0,0,-3⟩ := by decide
def tr (x : M) := x.a+x.d
def pr := mul (mul p q) p
def a := sub ident p
def b := sub ident q
def c := sub ident pr
theorem threeLocalSinglets :
 tr (mul (mul a b) c) = -1 ∧ tr (mul (mul a a) a) = 8 := by decide
theorem onlyScalars (x : M) (h : mul x p=mul p x) (g : mul x q=mul q x) :
 x.b=0 ∧ x.c=0 ∧ x.a=x.d := by
 have h1:=congrArg M.a h
 have h2:=congrArg M.b h
 have g1:=congrArg M.a g
 simp [mul,p,q] at h1 h2 g1
 omega
def invDim (n m : Nat) : Nat :=
 (List.range (n+1)).countP (fun k=>decide (2*k≤n+m ∧ n≤2*k+m ∧ m≤2*k+n ∧ m%2=n%2))
def cycleWt (n s : Nat) : Int :=
 if s≤3*n && s%3=0 && (s/3)%2=n%2 then 1 else 0
def cycleTrace (n m : Nat) := cycleWt n m - cycleWt n (m+2)
/-- Three times the standard multiplicity, n=2j,m=2s. -/
def multStd (n m : Nat) : Int := (invDim n m : Int) - cycleTrace n m
def test (n : Nat) : Bool := decide (multStd n n = Int.ofNat (3*((n+2)/3)))
set_option maxRecDepth 4000 in
theorem equalTable : (List.range 45).all test=true := by decide +kernel
theorem highestExamples :
 (List.range 30).all (fun n=>decide (multStd (n+1) (3*(n+1)-2)=3))=true := by decide +kernel
#print axioms onlyScalars
end LQG.SpinFoam.SymmetricTetraTransport
