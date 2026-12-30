import LQG.Geometry.PhysicalPauliPermutations
namespace LQG.Geometry.CroftonWeaveSupport
open Lean.Grind Std LQG.Geometry.PhysicalPauliPermutations
variable {R:Type} [CommRing R]
def sing (s:Bool→R):State R:=fun p=>if p.1=p.2.1 then 0 else if p.1 then -s p.2.2 else s p.2.2
theorem inserted (i:R)(hi:i*i= -1)(s:Bool→R)(p:B3):triple8 i (triple8 i (sing s)) p=12*sing s p:=by
 rw [triple_squared i hi];rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> simp [sing,cyc,ant] <;> grind
def occupied : List Nat→Nat | []=>0 | x::xs=> (if x∈xs then 0 else 1)+occupied xs
theorem capacity (xs:List Nat):occupied xs≤xs.length:=by
 induction xs with
 | nil=>decide
 | cons x xs ih=>simp only [occupied,List.length_cons];split <;> omega
def rays (x y z:Int):Nat:=(x+y+z).natAbs+(x+y-z).natAbs+(x-y+z).natAbs+(x-y-z).natAbs
theorem optimal_endpoints : rays 1 0 0=4 ∧ rays 1 1 1=6:=by decide +kernel
section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
def magnitude (x:R):R:=if 0≤x then x else -x
theorem scalar_piece (x y t:R)(hx:0≤x)(hy:x≤y)(ht:0≤t):0≤t+magnitude (x+y-t)-magnitude (x-t)-magnitude (y-t):=by
 unfold magnitude;split <;> split <;> split <;> grind
end
#print axioms inserted
#print axioms scalar_piece
end LQG.Geometry.CroftonWeaveSupport
