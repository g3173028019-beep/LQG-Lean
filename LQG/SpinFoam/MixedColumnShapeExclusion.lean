import Lean

/- Real column incidence and finite algebra for the main mixed-rapidity
   obstruction. Noncompact stationary bounds are deliberately not axioms. -/
namespace LQG.SpinFoam.MixedColumnShapeExclusion
open Lean.Grind

abbrev Edge := Nat × Nat
abbrev Flag := Nat × Nat × Nat
def vertices := (List.range 14).map (·+1)
def incident (x y : Nat) := decide (x<y) && ((x &&& y)==x)
def ge := vertices.flatMap fun x => (vertices.filter (incident x)).map fun y => (x,y)
def flags : List Flag := ge.flatMap fun e =>
    (vertices.filter (incident e.2)).map fun z => (e.1,e.2,z)
def revEdge (e : Edge) : Edge := (15-e.2,15-e.1)
def double (es : List Edge) := es ++ es.map revEdge
def weak : List Edge := double [(1,5),(1,9),(1,13),(2,3),(2,6),(2,10),(2,11),
                                 (3,11),(4,5),(4,6),(4,7),(6,7)]
def middle : List Edge := double [(1,9),(2,3),(2,6),(2,10),(3,11),(4,5),(6,7)]
def strong : List Edge := double [(2,6),(2,10),(3,11),(4,5)]
def hit (es : List Edge) (f : Flag) : Bool :=
    es.contains (f.1,f.2.1) || es.contains (f.1,f.2.2) || es.contains (f.2.1,f.2.2)

theorem actualFlags :
    flags.length=24 ∧
    (flags.filter (hit weak)).length=22 ∧
    (flags.filter (fun t => !(hit weak t)))=[(1,3,7),(8,12,14)] ∧
    (flags.filter (hit middle)).length=20 ∧ (flags.filter (hit strong)).length=14 := by
  decide

/-- An explicitly used partial dual: the omitted vertex need not be forced
    artificially into a perfect matching. Weights below are doubled. -/
def partialEdges : List (Edge × Nat) :=
  [((1,5),2),((2,3),2),((4,12),2),((6,7),2),((8,10),1),((8,14),1),((9,13),2),((10,14),1)]
def partLoad (n : Nat) := ((partialEdges.filter fun e => e.1.1==n || e.1.2==n).map Prod.snd).sum
theorem partialChecked : vertices.all (fun n => decide (partLoad n ≤ 2))=true ∧
  partLoad 11=0 ∧ partialEdges.all (fun q => ge.contains q.1)=true := by decide

/-- Fractional matching reassembly from a permutation and reversed images,
    stated in a form independent of any floating linear-program solver. -/
theorem permBound (x y c s u v : Nat) (ha : x≤u+v) (hb : y≤s+c) :
    x+y≤u+s+v+c := by omega

variable {K : Type} [CommRing K]
/-- Hyperbolic cosine-law half-angle numerator, treating the listed
    coshes/sinhes as inputs. -/
theorem halfAngleNumerator (ca sa cb sb ang cc : K)
    (h : cc=ca*cb-sa*sb*ang) :
    cc-(ca*cb-sa*sb)=sa*sb*(1-ang) := by grind only

theorem reciprocalWedgeSymmetry (u v c d t : K)
    (h : u*d=v*c) : u*d*t=v*c*t := by simp [h]

#print axioms actualFlags
#print axioms partialChecked
end LQG.SpinFoam.MixedColumnShapeExclusion
