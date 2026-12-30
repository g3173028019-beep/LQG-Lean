import Lean
namespace LQG.SpinFoam.HopfPrismFlux
open Lean.Grind
def words : List (List Bool) :=
 [[false,false,true,true],[false,true,false,true],[false,true,true,false],
  [true,false,false,true],[true,false,true,false],[true,true,false,false]]
abbrev Pt := Nat × Nat
def top (w : List Bool) : List Pt :=
 w.scanl (fun s b => if b then (s.1,s.2+1) else (s.1+1,s.2)) (0,0)
def choose {α : Type} : Nat → List α → List (List α)
 | 0, _ => [[]]
 | _+1, [] => []
 | k+1, x::t => (choose k t).map (fun s => x::s) ++ choose (k+1) t
def span (s : List Nat) : Bool := ([0,1,2] : List Nat).all (fun x => s.contains x)
def active (s : List Pt) := span (s.map Prod.fst) || span (s.map Prod.snd)
def inside (s : List Pt) := span (s.map Prod.fst) && span (s.map Prod.snd)
def allTris := (words.flatMap fun w => choose 3 (top w)).eraseDups
def allTets := (words.flatMap fun w => choose 4 (top w)).eraseDups
def coreTets := allTets.filter inside
def valence (s : List Pt) := ((choose 3 s).filter active).length
theorem trueInternalFace : allTris.filter inside = [[(0,0),(1,1),(2,2)]] := by decide
theorem trueTetraValences : coreTets.length=6 ∧
 (coreTets.map valence).count 4=2 ∧ (coreTets.map valence).count 3=4 := by decide
theorem hopfBoundary :
 (allTris.filter (fun t => span (t.map Prod.fst) && !(span (t.map Prod.snd)))).length=9 ∧
 (allTris.filter (fun t => span (t.map Prod.snd) && !(span (t.map Prod.fst)))).length=9 := by decide

def eps (m n : Bool) : Int :=
 if m==n then 0 else if m then -1 else 1
abbrev QBits := Bool × Bool × Bool × Bool
def bits : List QBits :=
 ([false,true] : List Bool).flatMap fun a => ([false,true] : List Bool).flatMap fun b =>
 ([false,true] : List Bool).flatMap fun c => ([false,true] : List Bool).map fun d => (a,b,c,d)
def cup (k : Nat) : QBits → Int
 | (a,b,c,d) => match k with
    | 0 => eps a b*eps c d
    | 1 => eps a d*eps b c
    | _ => eps a c*eps b d
def cupDot (m n : Nat) : Int := (bits.map fun x => cup m x*cup n x).sum
theorem orderedPairings :
 [cupDot 0 0,cupDot 1 1,cupDot 2 2,cupDot 0 1,cupDot 0 2,cupDot 1 2]=[4,4,4,-2,2,2] := by decide
theorem plucker : bits.all (fun t => cup 2 t == cup 0 t+cup 1 t)=true := by decide

variable {K : Type} [CommRing K]
/-- The determinant of the actual two-shape transfer in the crossing-cup basis.
Here a,b are complete disk-side scalar factors and x,y the two triplet shape components. -/
theorem shapeGram (a b z x y : K) :
 (a^2*z^2+3*b^2*x^2)*(3*b^2*y^2)-(3*b^2*x*y)^2
 =3*a^2*b^2*z^2*y^2 := by grind only
theorem singletContribution (p m : K) :
 2^9*p^2*(m*p)^2 = (4:K)*2^7*p^4*m^2 := by grind only

#print axioms trueInternalFace
#print axioms trueTetraValences
#print axioms shapeGram
end LQG.SpinFoam.HopfPrismFlux
