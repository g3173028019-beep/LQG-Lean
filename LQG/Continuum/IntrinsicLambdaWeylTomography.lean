import Std
import LQG.Continuum.IntrinsicLambdaColoredBall

/-! Signed electric and magnetic Einstein curvature from ten original boundary
self-stresses on five oriented, properly colored sixteen-cell balls. This is
an exact integer inverse on the actual bivectors, not just a numerical rank. -/
namespace LQG.Continuum.IntrinsicLambdaWeylTomography

open LQG.Continuum.IntrinsicLambdaColoredBall

structure T where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def basis : Nat → V
  | 0 => ⟨0,64,0,0⟩
  | 1 => ⟨0,0,64,0⟩
  | 2 => ⟨0,0,0,64⟩
  | _ => ⟨1,8,16,32⟩

/-- The last entry is 25 times a proper SO(3) rotation; its common
denominator is dealt with before interpreting the measured stresses. -/
def rotate (k : Nat) (v : V) : V :=
  match k with
  | 0 => v
  | 1 => ⟨v.t,v.x,-v.y,-v.z⟩
  | 2 => ⟨v.t,-v.x,v.y,-v.z⟩
  | 3 => ⟨v.t,-v.x,-v.y,v.z⟩
  | _ => ⟨25*v.t,5*(3*v.x-4*v.y),3*(4*v.x+3*v.y)-20*v.z,
             4*(4*v.x+3*v.y)+15*v.z⟩

def ebiv (v w : V) : T := ⟨v.t*w.x-w.t*v.x,v.t*w.y-w.t*v.y,v.t*w.z-w.t*v.z⟩
def bbiv (v w : V) : T := ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩

def stf (a b : T) : List Int :=
  [a.x*b.x-a.z*b.z,a.y*b.y-a.z*b.z,a.x*b.y+a.y*b.x,
   a.x*b.z+a.z*b.x,a.y*b.z+a.z*b.y]

def sectionRow (k i j : Nat) : List Int :=
  let v := rotate k (basis i)
  let w := rotate k (basis j)
  let e := ebiv v w
  let b := bbiv v w
  (List.zipWith (fun x y => x-y) (stf e e) (stf b b)) ++ ((stf e b).map (2*·))

def addRows (x y : List Int) : List Int := List.zipWith (·+·) x y
def subRows (x y : List Int) : List Int := List.zipWith (·-·) x y
def physical (r : Nat) : List Int :=
  let k := r/2
  let a := addRows (sectionRow k 0 1) (sectionRow k 2 3)
  let b := if r%2=0 then addRows (sectionRow k 0 2) (sectionRow k 1 3)
           else addRows (sectionRow k 0 3) (sectionRow k 1 2)
  subRows a b

def primitive : List (List Int) := [
  [4799,8062,256,-512,0,0,0,64,32,-32],
  [7678,4799,256,0,-1024,0,0,-64,64,-16],
  [4799,8062,-256,512,0,0,0,-64,-32,-32],
  [7678,4799,-256,0,-1024,0,0,64,-64,-16],
  [4799,8062,-256,-512,0,0,0,-64,32,32],
  [7678,4799,-256,0,1024,0,0,64,64,16],
  [4799,8062,256,512,0,0,0,64,-32,32],
  [7678,4799,256,0,1024,0,0,-64,-64,16],
  [1912031,-821138,-1047960,-1717280,3729616,-33408,-9216,-29120,7840,17312],
  [1048894,-815137,599960,1653280,4166184,19008,-19584,-18880,28160,-25712]
]

def primFactor (r : Nat) : Int := if r<8 then 4096 else 2560000

theorem actual_boundary_stress_rows :
  (List.range 10).all (fun r => physical r == (primitive[r]!).map ((primFactor r) * ·)) = true := by
  decide +kernel

def leftInverse : List (List Int) := [
  [-4799,8062,-4799,8062,-4799,8062,-4799,8062,0,0],
  [7678,-4799,7678,-4799,7678,-4799,7678,-4799,0,0],
  [1,1,-1,-1,-1,-1,1,1,0,0],
  [-2,1,2,-1,-2,1,2,-1,0,0],
  [1,-2,1,-2,-1,2,-1,2,0,0],
  [10152055290975,-35754293586300,-13725561489525,20198545996200,41859960042225,11246869055700,-44185750957275,12162896787200,-22554753536,10614001664],
  [14029894165950,-39294111517725,44626127356200,-67270531308975,-49385915336550,73375355975025,-29166579036800,56332964509275,-21891378432,-38475756032],
  [1,-1,-1,1,-1,1,1,-1,0,0],
  [0,1,0,-1,0,1,0,-1,0,0],
  [-1,0,-1,0,1,0,1,0,0,0]
]

def denominator : List Int := [155478540,155478540,2048,4096,8192,955260149760000,955260149760000,512,256,128]

def rowDot (v w : List Int) : Int := (List.zipWith (·*·) v w).sum
def col (j : Nat) : List Int := primitive.map (fun row => row[j]!)

set_option maxHeartbeats 2000000 in
theorem exact_signed_reconstruction :
  (List.range 10).all (fun i =>
    (List.range 10).all (fun j =>
      rowDot (leftInverse[i]!) (col j) == (if i=j then denominator[i]! else 0))) = true ∧
  denominator.all (fun d => decide (d>0)) = true := by
  decide +kernel

def nullWave (direction : Int) : List Int := [1,-1,0,0,0, 0,0,direction,0,0]
def observe (W : List Int) := primitive.map (fun row => rowDot row W)

theorem opposite_magnetic_polarity_is_resolved :
  rowDot (leftInverse[7]!) (observe (nullWave 1)) = 512 ∧
  rowDot (leftInverse[7]!) (observe (nullWave (-1))) = -512 := by decide +kernel

theorem through_nariai :
  rowDot (primitive[0]!) [-2,1,0,0,0,0,0,0,0,0] = -1536 ∧
  rowDot (primitive[1]!) [-2,1,0,0,0,0,0,0,0,0] = -10557 := by decide +kernel

#print axioms actual_boundary_stress_rows
#print axioms exact_signed_reconstruction
#print axioms opposite_magnetic_polarity_is_resolved
end LQG.Continuum.IntrinsicLambdaWeylTomography
