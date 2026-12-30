import Std
namespace LQG.SpinFoam.FiveOneSharpCover
abbrev Pair := Nat × Nat
def maps (s b : Nat) (p : Pair) : Pair := ((s*p.1+b)%5,(s*p.2+b)%5)
def orbit (xs : List Pair) : List Pair :=
  ([1,2,3,4] : List Nat).flatMap (fun a => ([0,1,2,3,4] : List Nat).flatMap (fun b => xs.map (maps a b)))
def hits (xs : List Pair) (i j : Fin 5) : Nat :=
  (orbit xs).countP (fun p => ((p.1==i.val)&&(p.2==j.val))||((p.2==i.val)&&(p.1==j.val)))
def spokes : List Pair := [(0,1),(0,2),(0,3),(0,4)]
def gaps : List Pair := [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def saved : List Pair := [(1,2),(3,4)]
def localPairs : List Pair := [(1,2),(3,4), (3,4),(0,2), (0,1),(3,4), (1,2),(0,4), (0,1),(2,3)]
set_option maxRecDepth 10000 in
theorem exponents : ∀ i j : Fin 5, i≠j → hits spokes i j=8 ∧ hits gaps i j=12 ∧
    hits saved i j=4 ∧ hits localPairs i j=20 := by decide +kernel
theorem arithmetic : (12*4-4*2-20*2 : Int)=0 ∧
    (8*4-5*20-3*20 : Int)= -128 := by decide +kernel
#print axioms exponents
end LQG.SpinFoam.FiveOneSharpCover
