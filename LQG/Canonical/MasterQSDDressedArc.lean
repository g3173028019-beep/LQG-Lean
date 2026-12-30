import Std
namespace LQG.Canonical.MasterQSDDressedArc
structure U where
 a : Int
 b : Int
 c : Int
 d : Int
 deriving DecidableEq
def sc (n : Int) (x : U) : U := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def sub (x y : U) : U := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def r3 (x : U) : U := ⟨0,-18*x.a-18*x.b-36*x.c,18*x.a+36*x.b+18*x.c,-9*x.b+9*x.c⟩
def r4 (x : U) : U := ⟨-x.b+x.c,2*x.a-10*x.c+18*x.d,-2*x.a+10*x.b-18*x.d,-9*x.b+9*x.c⟩
def rc (x : U) : U := ⟨-4*x.a-4*x.c-16*x.d,-8*x.a-8*x.c+24*x.d,-8*x.a-8*x.c-32*x.d,24*x.a+24*x.c+12*x.d⟩
def p1 (x : U) : U := ⟨3*x.a,-2*x.a-2*x.c-2*x.d,3*x.c,3*x.d⟩
def p2 (x : U) : U := ⟨x.a+x.c,3*x.b,2*x.a+2*x.c,3*x.d⟩
def B (r : U → U) (x : U) := sc (-1) (r (r x))
def init : U := ⟨1,0,0,0⟩
def sing2 (x : U) := 2*x.a+x.b+x.c+x.d
def w3 := sub (B r3 init) (sc 162 init)
def w4 := sub (B r4 init) (sc 2 init)
def pp (x : U) := p2 (p1 x)
def pm (x : U) := sub (sc 3 (p1 x)) (p2 (p1 x))
theorem auxiliary : B r3 (B r3 init)=sc 972 (B r3 init) ∧ B r4 (B r4 init)=sc 428 (B r4 init) ∧ sing2 (B r3 init)=324 ∧ sing2 (B r4 init)=4 := by decide +kernel
theorem channels : pp w3=sc (-9) (pp w4) ∧ pm w3=sc (-27) (pm w4) ∧ pp w4=⟨-54,-108,-108,324⟩ ∧ pm w4=⟨72,0,-72,0⟩ := by decide +kernel
theorem bands : B rc (pp w4)=sc 1008 (pp w4) ∧ B rc (pm w4)=sc 0 (pm w4) := by decide +kernel
#print axioms auxiliary
#print axioms channels
#print axioms bands
end LQG.Canonical.MasterQSDDressedArc
