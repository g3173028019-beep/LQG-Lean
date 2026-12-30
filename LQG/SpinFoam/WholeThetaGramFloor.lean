import Lean

/- Finite signed-closure implication and scaling arithmetic for the
   analytical positive whole-theta operator comparison. -/
namespace LQG.SpinFoam.WholeThetaGramFloor

def signed (b : Bool) (x : Int) : Int := if b then x else -x

def four (a b c d : Bool) (w x y z : Int) : Int :=
  signed a w + signed b x + signed c y + signed d z

theorem closureDeficitBound (a b c d : Bool)
    (j1 j2 j3 j4 t1 t2 t3 t4 : Int)
    (h1 : 0<=t1) (h2 : 0<=t2) (h3 : 0<=t3) (h4 : 0<=t4)
    (h : four a b c d (j1-t1) (j2-t2) (j3-t3) (j4-t4)=0) :
    -(t1+t2+t3+t4)<=four a b c d j1 j2 j3 j4 ∧
    four a b c d j1 j2 j3 j4<=t1+t2+t3+t4 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [four,signed] at * <;> omega

theorem scales :
    1+2*2=5 ∧ 2+2+2*3=10 ∧ 3+4+2*3=13 ∧
    16*5+8*10-2*16=2*64 := by decide

#print axioms closureDeficitBound
end LQG.SpinFoam.WholeThetaGramFloor
