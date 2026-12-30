import Lean
namespace LQG.SpinFoam.StaircaseSurfaceChannel

/-- False: step in the base triangle. True: step along the filling triangle. -/
def shuffles : List (List Bool) :=
  [[false,false,true,true],[false,true,false,true],[false,true,true,false],
   [true,false,false,true],[true,false,true,false],[true,true,false,false]]

def rows (w : List Bool) : List Nat :=
  w.scanl (fun n b => if b then n+1 else n) 0

def choose {α : Type} : Nat → List α → List (List α)
 | 0, _ => [[]]
 | _+1, [] => []
 | k+1, x::xs => (choose k xs).map (fun s => x::s) ++ choose (k+1) xs

def surjects (s : List Nat) : Bool := ([0,1,2] : List Nat).all (fun x => s.contains x)

def activeTriangles (simplex : List Nat) := (choose 3 simplex).filter surjects

theorem cellCycles :
 (shuffles.map fun w => (activeTriangles (rows w)).length) = [3,4,4,3,4,3] := by decide

theorem tetrahedraAreBivalent :
 (shuffles.flatMap fun w => choose 4 (rows w)).all (fun t =>
   let n := (activeTriangles t).length
   n==0 || n==2) = true := by decide

abbrev Sect := Nat × Nat × Nat
def sections : List Sect :=
 (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
   ((List.range 3).filter fun c => decide (a≤b ∧ b≤c)).map fun c => (a,b,c)
def support (s : Sect) := ([s.1,s.2.1,s.2.2] : List Nat).eraseDups.length
def adj (s t : Sect) :=
  ((if s.1==t.1 then 0 else 1) + (if s.2.1==t.2.1 then 0 else 1) +
   (if s.2.2==t.2.2 then 0 else 1) : Nat) == 1
def grow (vs : List Sect) :=
 sections.filter fun s => vs.contains s || vs.any (fun t => adj s t)

theorem sectionSupport :
 ([1,2,3] : List Nat).map (fun z => (sections.map support).count z) = [3,6,1] := by decide
theorem localConnected :
 (grow (grow (grow [(0,0,0)]))).length = sections.length := by decide
theorem boundaryPrism :
 ([[false,true,true],[true,false,true],[true,true,false]] : List (List Bool)).map
   (fun w => (activeTriangles (rows w)).length) = [2,2,2] := by decide

/-- Restoring one square-root dimension per boundary cup leaves the Euler power. -/
theorem surfaceCount (f e v l chi F : Int)
 (h : 2*e=3*f+l) (hc : v-e+f=chi) (hf : F=v+2*e+f-3*l) :
 2*F+3*l=2*chi+9*f := by omega

#print axioms cellCycles
#print axioms tetrahedraAreBivalent
#print axioms localConnected
#print axioms surfaceCount
end LQG.SpinFoam.StaircaseSurfaceChannel
