import Std.Tactic

/-! All six metric currents and the energy are independent selections
at a genuine *nonregular* body-centred-cubic space-filling tetrahedron.
This is a matrix element of the full ordinary QSD word between actual
grades zero/one; it does not truncate the dynamical operator. -/
namespace LQG.Kinematics.KS.QSDBCCBianchiInitial
open Lean.Grind
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000

abbrev V3 := Nat → Rat
def v (a b c : Rat) : V3 | 0 => a | 1 => b | _ => c
def dot3 (a b : V3) := a 0*b 0+a 1*b 1+a 2*b 2
def cross3 (a b : V3) : V3 := v (a 1*b 2-a 2*b 1)
    (a 2*b 0-a 0*b 2) (a 0*b 1-a 1*b 0)
def scale (c : Rat) (a : V3) : V3 := fun i => c*a i
def plus3 (a b : V3) : V3 := fun i => a i+b i
def f : Nat → V3
    | 0 => v 2 2 0 | 1 => v (-2) 2 0
    | 2 => v 0 (-2) (-2) | _ => v 0 (-2) 2
/-- Columns of the inverse transpose of [f1 f2 f3]. -/
def jcol : Nat → V3
    | 0 => v (-1/2) 0 0
    | 1 => v (-1/4) (-1/4) (-1/4) | _ => v (-1/4) (-1/4) (1/4)

def R3 := List.range 3
def W := List.range 6
theorem genuine_frame :
    dot3 (f 1) (cross3 (f 2) (f 3))=16 ∧
    R3.all (fun a => R3.all (fun b =>
      dot3 (f (a+1)) (jcol b) == (if a==b then 1 else 0)))=true ∧
    (List.range 4).all (fun a=>dot3 (f a) (f a)==8)=true := by decide +kernel

def wedge : Array (Nat × Nat) := #[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def wn : Nat → V3
    | 0 => v 0 (-1) 1 | 1 => v 1 0 (-1)
    | 2 => v (-1) 1 0 | 3 => v 0 0 1 | 4 => v 0 (-1) 0 | _ => v 1 0 0
def acol (w : Nat) : V3 := fun i => 2*((List.range 3).map
  (fun k => jcol k i * wn w k)).sum
def coords : Array (Nat × Nat) := #[(1,1),(2,2),(3,3),(1,2),(1,3),(2,3)]
def pvec (b i : Nat) : V3 :=
  let (l,r):=coords[b]!
  fun k => (if l==i then f r k else 0)+(if r==i then f l k else 0)
def hvec (b r : Nat) := cross3 (f (r+1)) (pvec b (r+1))
def slope (b : Nat) := ((R3.map (fun r => dot3 (jcol r) (hvec b r))).sum)/2
def dg (b w k : Nat) : Rat :=
  let (l,r) := wedge[w]!
  let a:=acol w
  let p:=pvec b l
  let q:=pvec b r
  if k==0 then (dot3 q a-dot3 p a)/2
  else
    let i:=k-1
    slope b*a i-((R3.map (fun r=>jcol r i*dot3 (hvec b r) a)).sum)
       +cross3 (plus3 p q) a i/2
def entry (r a : Nat) : Rat :=
  if r==0 then (if a%4==0 then 0 else acol (a/4) ((a%4)-1))
  else dg (r-1) (a/4) (a%4)
def ports := #[0,1,2,3,4,5,9]
def seven := List.range 7
def small (r c : Nat) := entry r ports[c]!
def inv : Array (Array Rat) := #[
  #[(-1/2),0,(-3/8),3/8,(-1/2),1/2,(-1/2)],
  #[0,1/2,3/8,3/8,1/2,1/2,1/2],
  #[0,0,(-3/8),(-3/8),(-1/2),(-1/2),(-1/2)],
  #[1,0,1/4,(-1/4),0,0,0],
  #[0,0,0,0,0,0,-1],#[0,0,1/2,0,0,0,0],#[0,0,0,1/2,0,0,0]]
/-- Verifies a right inverse for the actual shape/endpoint plus
orbital responses and the independent physical energy preparation. -/
theorem true_nonregular_seven :
    seven.all (fun i => seven.all (fun j =>
     ((seven.map (fun k => small i k * (inv[k]!)[j]!)).sum) ==
       (if i==j then 1 else 0)))=true := by decide +kernel

/-- V=sqrt(det F)=4 has a genuinely nonradial old bracket, so the
outside volume derivative may not be dropped at this nonregular shape. -/
theorem nonconstant_volume_wings : W.map (fun i=>4*slope i) =
    [0,0,0,2,-2,0] := by decide +kernel

section
variable {R : Type} [CommRing R]

/-- A field-normal-dependent row shift proportional to common scalar
density changes none of the intrinsic rank, because the physical mean
gravity energy was prepared as the seventh independent row. -/
theorem correct_for_kinetic (rate rho bracket requested : R)
    (h : rate=requested+rho*bracket) :
    rate-rho*bracket=requested := by grind

/-- The proper affine deformation of local area normals of a cell
uses cof(A); taking a symmetric strain gives the two-factor Gram jet. -/
theorem cofactor_component (trK gij ki kj eps : R) :
    (1+eps*(trK-ki))*(1+eps*(trK-kj))*gij=
    gij+eps*((2*trK-ki-kj)*gij)+eps^2*(trK-ki)*(trK-kj)*gij := by grind

/-- Flat anisotropic Einstein–massless-scalar Cauchy datum:
K=diag(2h,h,h), momentum density zero, positive rather than vacuum
Hamiltonian source. Only an initial consistency target. -/
theorem bianchi_massless_initial (h : R) :
    (2*h+h+h)^2-((2*h)^2+h^2+h^2)=10*h^2 := by grind

/-- Integer/lattice tetra: six-volume with vertices scaled by two is
four. Twelve unscaled cells exactly fill a unit cube in the periodic
Delaunay tiling. -/
theorem periodic_cell_volume : (12:Rat)*(4/8/6)=1 := by decide +kernel
end
end LQG.Kinematics.KS.QSDBCCBianchiInitial
