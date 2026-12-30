import LQG.Continuum.ReggeConformalStarJacobian
/-! Exact intrinsic face-normal jump tensor on the 12 Freudenthal faces
per periodic cell for arbitrary quadratic data. Chord-inversion calibrates
the first connection correction analytically in the accompanying note. -/
namespace LQG.Continuum.ReggeNativeLapseHessian
open ReggeConformalStar

abbrev V := Nat → Int
def unit (k : Nat) : V := fun a => if a=k then 1 else 0
def place (p : List Nat) (o : V) (k : Nat) : V :=
 fun a => o a + (if (p.take k).contains a then 1 else 0)

/-- Twice the test quadratic; m runs over symmetric xx,yy,zz,xy,xz,yz. -/
def q2 (v : V) (m : Nat) : Int :=
 match m with
 | 0 => v 0*v 0 | 1 => v 1*v 1 | 2 => v 2*v 2
 | 3 => 2*v 0*v 1 | 4 => 2*v 0*v 2 | _ => 2*v 1*v 2

/-- Exact coordinate derivative of the PL interpolant inside a chain:
the coordinate edge in direction a advances by one unit. -/
def grad2 (p : List Nat) (o : V) (m a : Nat) : Int :=
 (([0,1,2].map fun k =>
  if p[k]?=some a then q2 (place p o (k+1)) m - q2 (place p o k) m else 0).sum)

def component (v : V) (i : Nat) : Int :=
 match i with
 | 0 => v 0*v 0 | 1 => v 1*v 1 | 2 => v 2*v 2
 | 3 => v 0*v 1 | 4 => v 0*v 2 | _ => v 1*v 2

/-- External bottom triangle with translated neighbor or internal triangle
with adjacent chain entries swapped. Assign internal triangles to the
lexicographically smaller incident chain, each exterior face to the upper cube. -/
def order (p : List Nat) (k : Nat) : List Nat :=
 let a:=p[0]?.getD 0; let b:=p[1]?.getD 0; let c:=p[2]?.getD 0
 match k with | 0 => [c,a,b] | 1 => [b,a,c] | _ => [a,c,b]

def keep (p : List Nat) (k : Nat) : Bool :=
 let a:=p[0]?.getD 0; let b:=p[1]?.getD 0; let c:=p[2]?.getD 0
 match k with | 0 => true | 1 => decide (a<b) | _ => decide (b<c)

def normalInt (p : List Nat) (k : Nat) : V :=
 let a:=p[0]?.getD 0; let b:=p[1]?.getD 0; let c:=p[2]?.getD 0
 match k with
 | 0 => fun j => -unit c j
 | 1 => fun j => unit b j-unit a j
 | _ => fun j => unit c j-unit b j

def face8 (p : List Nat) (k field mode : Nat) : Int :=
 if !(keep p k) then 0 else
 let n:=normalInt p k
 let o : V := if k=0 then n else fun _ => 0
 let z:=order p k
 let jump:=([0,1,2].map fun a => n a *
   (grad2 z o mode a-grad2 p (fun _ => 0) mode a)).sum
 -- The area is |n|/2, the derivative is half grad2·n/|n|,
 -- and its normal projector is n⊗n/|n|².
 (if k=0 then 2 else 1) * jump * component n field

def sumFace8 (field mode : Nat) : Int :=
 (perms.map (fun p => ([0,1,2].map (fun k => face8 p k field mode)).sum)).sum

theorem distinct_cell_faces :
 (perms.map fun p => ([0,1,2].filter (keep p)).length).sum=12 := by decide +kernel
set_option maxRecDepth 8192 in
theorem true_face_hessian : ∀ field mode : Fin 6,
 sumFace8 field.val mode.val=(if field=mode then 8 else 0) := by decide +kernel

#print axioms distinct_cell_faces
#print axioms true_face_hessian
end LQG.Continuum.ReggeNativeLapseHessian
