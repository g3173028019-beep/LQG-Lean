import LQG.Continuum.ReggeConformalStarJacobian
/-! Exact orientation-resolved coefficients of the actual interior hinge stars.
The scalar dihedral entries come from the geometric Gram variation, not from
a postulated finite-difference curvature. The smooth convergence estimates
are in notes/continuum-regge-raw-conformal-hinges.md. -/
namespace LQG.Continuum.ReggeRawConformalHinge
open ReggeConformalStar

/-- Twice the unit-edge length times the interior dihedral derivative for
one marked conformal vertex, tabulated on the genuine orthoscheme. -/
def angle2 (i j m : Nat) : Int :=
 let row : List Int :=
   match i,j with
   | 0,1 => [0,-1,1,0]
   | 0,2 => [-1,2,-1,0]
   | 1,2 => [1,-1,-1,1]
   | 1,3 => [0,-1,2,-1]
   | 2,3 => [0,1,-1,0]
   | _,_ => [0,0,0,0]
 row[m]?.getD 0

theorem true_angle_table : ∀ m : Fin 4,
 edges.all (fun e => decide (2*edgeAngle e m.val=(angle2 e.i e.j m.val : Rat)))=true := by
 decide +kernel

/-- Coordinate of vertex k of the chain ordered by permutation p. -/
def coord (p : List Nat) (k axis : Nat) : Int :=
 if (p.take k).contains axis then 1 else 0

def side (p : List Nat) (e : E) (axis : Nat) : Int :=
 coord p e.j axis-coord p e.i axis

/-- Encode the seven actual positive edge directions by their nonzero
binary coordinate mask. -/
def mask (p : List Nat) (e : E) : Int :=
 side p e 0+2*side p e 1+4*side p e 2

/-- 8 times the quadratic sample at vertex k about the actual edge
midpoint. Modes 0..5 mean the symmetric xx,yy,zz,xy,xz,yz components. -/
def quad8 (p : List Nat) (e : E) (k mode : Nat) : Int :=
 let u := fun a => 2*coord p k a-coord p e.i a-coord p e.j a
 let x:=u 0; let y:=u 1; let z:=u 2
 match mode with
 | 0 => x*x | 1 => y*y | 2 => z*z
 | 3 => 2*x*y | 4 => 2*x*z | _ => 2*y*z

/-- Direct finite star: edge position fixes the translating cube, p its
chain order, k its marked vertex. The minus sign is 2π minus angle sum. -/
def star16 (r mode : Nat) : Int :=
 -((perms.map fun p => (edges.map fun e =>
   if mask p e = (r : Int) then
    ([0,1,2,3].map fun k => angle2 e.i e.j k * quad8 p e k mode).sum
   else 0).sum).sum)

def coeff (r mode : Nat) : Int :=
 let row : List Int :=
   match r with
   | 1 => [0,-1,-1,-1,-1,0]
   | 2 => [-1,0,-1,-1,0,-1]
   | 4 => [-1,-1,0,0,-1,-1]
   | 3 => [0,0,0,2,0,0]
   | 5 => [0,0,0,0,2,0]
   | 6 => [0,0,0,0,0,2]
   | _ => [0,0,0,0,0,0]
 row[mode]?.getD 0

set_option maxRecDepth 8192 in
theorem actual_seven_hinges : ∀ r : Fin 7, ∀ m : Fin 6,
 star16 (r.val+1) m.val=16*coeff (r.val+1) m.val := by
 decide +kernel

/-- Direction projector integral multiplied by 6: this clears all three
possible Euclidean squared edge lengths. Component order: xx,yy,zz,xy,xz,yz. -/
def projector6 (r field : Nat) : Int :=
 let row : List Int :=
   match r with
   | 1 => [6,0,0,0,0,0] | 2 => [0,6,0,0,0,0] | 4 => [0,0,6,0,0,0]
   | 3 => [3,3,0,3,0,0] | 5 => [3,0,3,0,3,0] | 6 => [0,3,3,0,0,3]
   | 7 => [2,2,2,2,2,2] | _ => []
 row[field]?.getD 0

/-- P minus the Euclidean trace of P times the identity. -/
def traceReversed (i j : Nat) : Int :=
 (if i=j then 1 else 0) - (if i<3 && j<3 then 1 else 0)

theorem full_tensor_assembly : ∀ i j : Fin 6,
 (([1,2,3,4,5,6,7].map fun r => projector6 r i.val * coeff r j.val).sum)
 =6*traceReversed i.val j.val := by decide +kernel

#print axioms true_angle_table
#print axioms actual_seven_hinges
#print axioms full_tensor_assembly
end LQG.Continuum.ReggeRawConformalHinge
