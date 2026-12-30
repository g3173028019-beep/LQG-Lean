import Std

/- Finite link capacity and shell absorption for the unrestricted
three-slab amplitude. No claim that a Lorentz integral is a stock numeral. -/
namespace LQG.SpinFoam.TwoVertexAbsoluteCover
def edges : List (Nat × Nat) := [(1,3),(1,5),(1,7),(1,9),(1,11),(1,13),(2,3),(2,6),(2,7),(2,10),(2,11),(2,14),(3,7),(3,11),(4,5),(4,6),(4,7),(4,12),(4,13),(4,14),(5,7),(5,13),(6,7),(6,14),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(9,11),(9,13),(10,11),(10,14),(12,13),(12,14)]
def verts : List Nat := (List.range 14).map (·+1)
def inc (p : Nat × Nat) (v : Nat) : Bool := (p.1 == v) || (p.2 == v)
def val (v : Nat) : Nat := (edges.filter (fun p => inc p v)).length
def hi (v : Nat) : Bool := val v == 6
def other (p : Nat × Nat) (v : Nat) : Nat := if p.1 == v then p.2 else p.1
def twiceHighLoad (v : Nat) : Nat :=
  (((edges.filter (fun p => inc p v)).map
    (fun p => if hi (other p v) then 1 else 2)).foldl (·+·) 0)
theorem counts : edges.length = 36 ∧ verts.length = 14 ∧ (verts.filter hi).length = 8 := by decide
theorem degrees : verts.all (fun v => (val v == 4) || (val v == 6)) = true := by decide
theorem covers : edges.all (fun p => hi p.1 || hi p.2) = true := by decide
theorem load :
    (verts.filter hi).all (fun v => twiceHighLoad v == 9) = true := by decide

/- F,A,B,D are six times the positive face, two exterior-longitudinal and
   central-longitudinal shell surpluses; T counts all growing tag exponents.
   C absorbs the bounded data and fixed dyadic rounding. -/
theorem shellAbsorbs (F A B D T C size : Int)
    (hf : 2*T ≤ F) (ha : T ≤ A+C) (hb : T ≤ B+C)
    (hd : 8*T ≤ 3*D) (hs : size ≤ F+A+B+D) :
    size ≤ 10*(F+A+B+D-6*T)+18*C := by omega
end LQG.SpinFoam.TwoVertexAbsoluteCover
