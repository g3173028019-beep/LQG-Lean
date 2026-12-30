import Std.Tactic

/-! Literal frozen cubic stencil paths underlying local
vacuum-energy trace asymptotics. -/
namespace LQG.Kinematics.KS.LocalMatterCounterterm
open Lean.Grind
abbrev P := Int × Int × Int

def add (a b : P) : P := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def step (i : Fin 7) : P :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (1,0,0)
  | 2 => (-1,0,0)
  | 3 => (0,1,0)
  | 4 => (0,-1,0)
  | 5 => (0,0,1)
  | _ => (0,0,-1)
def dirs : List (Fin 7) := [0,1,2,3,4,5,6]
def closed2 : List (Fin 7 × Fin 7) :=
  dirs.flatMap (fun i=> dirs.filterMap (fun j=>
    if add (step i) (step j)=(0,0,0) then some (i,j) else none))
def closed3 : List (Fin 7 × Fin 7 × Fin 7) :=
  dirs.flatMap (fun i=>dirs.flatMap (fun j=>dirs.filterMap (fun k=>
    if add (add (step i) (step j)) (step k)=(0,0,0)
    then some (i,j,k) else none)))

/-- Exact local return paths of the physical seven-point stencil. -/
theorem returning_two :
    closed2=[(0,0),(1,2),(2,1),(3,4),(4,3),(5,6),(6,5)] := by
  decide +kernel

theorem returning_three :
    closed3.length=19 ∧
    (closed3.all (fun x=>(x.1==0 || x.2.1==0 || x.2.2==0)))=true := by
  decide +kernel

variable {R : Type} [CommRing R]
def weight (d a b c : R) (i : Fin 7) : R :=
  match i.val with
  | 0 => d
  | 1 => -a
  | 2 => -a
  | 3 => -b
  | 4 => -b
  | _ => -c

theorem second_symbol (d a b c : R) :
    closed2.foldl (fun z ij=> z+weight d a b c ij.1*weight d a b c ij.2) 0 =
      d^2+2*(a^2+b^2+c^2) := by
  rw [returning_two]
  simp only [List.foldl,weight]
  grind only

end LQG.Kinematics.KS.LocalMatterCounterterm
