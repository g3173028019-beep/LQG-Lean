import LQG.Kinematics.KSQSDBCCWilsonCurrent

/-! The complete connection-only first jet is attainable, up to vertex
gauge, precisely when a single integrated flux pairing is consistent
with the separately measured scalar energy. This file checks the local
rank, Euler row, face quadrature and Einstein energy coefficient. -/
namespace LQG.Kinematics.KS.QSDBCCFullWilsonJet
open Lean.Grind
open LQG.Kinematics.KS.QSDBCCBianchiInitial
open LQG.Kinematics.KS.QSDBCCWilsonCurrent
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
def all15 := List.range 15
def piv : Array Nat := #[0,1,2,3,4,5,6,7,9,10,11,13,14,15,17]

/-- Six absolute magnetic-Gram first jets plus nine differences between
true old holonomy end generators; no energy row was needed here. -/
def resp (r a : Nat) : Rat := if r<6 then entry (r+1) a
  else deriv ((r-6)/3) ((r-6)%3) a
def inv15 : Array (Array Rat) := #[
  #[(-1),(-1/4),(-1/4),(-3/2),(-1/2),(-3/2),(-1),(-3),4,(-8),0,(-1),10,2,1],
  #[(-1),0,0,(-1),(-1),(-1),0,0,6,(-6),0,0,6,0,0],
  #[2,1/2,1/2,2,2,2,(-4),0,(-10),12,0,0,(-8),0,4],
  #[0,(-1/2),1/2,0,0,0,0,6,0,0,0,0,(-4),(-4),0],
  #[(-2),(-1/2),(-1/2),(-2),(-2),(-3),0,0,8,(-16),0,0,16,0,0],
  #[(-3/2),(-1/2),(-1/2),(-2),(-2),(-2),2,0,8,(-9),3,0,7,(-1),(-4)],
  #[2,1/2,1/2,2,2,2,(-2),0,(-8),10,0,(-2),(-10),0,2],
  #[0,(-1/2),1/2,0,0,0,2,4,0,(-2),2,0,(-2),(-2),0],
  #[(-3/2),(-1/2),(-1/2),(-2),(-2),(-2),2,0,8,(-9),1,(-2),7,(-3),(-2)],
  #[2,1/2,1/2,2,2,2,(-2),0,(-8),12,0,0,(-8),0,0],
  #[0,(-1/2),1/2,0,0,0,2,4,0,0,0,0,(-4),0,0],
  #[(-1/2),(-1/2),(-1/2),(-1),(-1),(-1),2,(-2),4,(-3),3,0,1,(-1),(-4)],
  #[0,0,0,0,0,0,4,0,0,(-2),0,2,(-2),0,(-2)],
  #[0,0,0,0,0,0,0,0,0,(-2),(-2),0,2,2,0],
  #[(-1/2),(-1/2),(-1/2),(-1),(-1),(-1),2,2,4,(-3),1,(-2),1,(-3),(-2)]]
def tbl : Array (Array Rat) := (all15.map (fun r =>
   (all15.map (fun c => resp r piv[c]!)).toArray)).toArray
theorem all_fifteen :
    all15.all (fun r => all15.all (fun k =>
      ((all15.map (fun c => (tbl[r]!)[c]!*(inv15[c]!)[k]!)).sum) ==
      (if r==k then 1 else 0)))=true := by decide +kernel

/-- In the real 24 one-emission channels the apparently sixteenth
row (value of H) is twice the radial contraction of the derivative.
The full ordinary two-emission row has the same degree by Euler. -/
theorem homeuler_one :
    (List.range 24).all (fun a =>
      (2*(R3.map (fun c => (R3.map (fun i =>
          f (c+1) i * deriv c i a)).sum)).sum)==entry 0 a)=true :=
  by decide +kernel

def bc : Nat → V3
  | 0 => v (2/3) (1/3) 0 | 1 => v (1/3) (1/3) 0
  | 2 => v (1/2) (1/6) (-1/6) | _ => v (1/2) (1/6) (1/6)
def center := v (1/2) (1/8) 0
/-- Real BCC face fluxes are eight times the oriented triangle areas.
The face-centroid formula is independent of the choice of dual centre;
after summing tetrahedra each common face supplies one dual edge. -/
theorem genuine_dual_quadrature :
    R3.all (fun a => R3.all (fun b =>
      (((List.range 4).map (fun i => f i a*(bc i b-center b))).sum) ==
         (if a==b then (2/3:Rat) else 0)))=true := by decide +kernel

section
variable {A : Type} [CommRing A]
/-- Pair the scalar-coupled Hamiltonian derivative with all original
oriented fluxes. Once Hgrav=-Ematter the half versus three-halves
homogeneities have a fixed sum, in any consistent choice of units. -/
theorem integrated_proper_row (grav matter paired : A)
    (g : grav+matter=0) (p : 2*paired=grav-3*matter) :
    2*paired= -(4*matter) := by grind

/-- After aligning the same total scalar energy (not AL and geometric
densities numerically), Einstein Bianchi I gives exactly the integrated
row, including the canonical AB-bracket factor kappa*gamma. -/
theorem einstein_projected_trace (x y z gamma : A) :
    gamma*((x^2-(x+y+z)*x)+(y^2-(x+y+z)*y)+(z^2-(x+y+z)*z))=
    -gamma*((x+y+z)^2-(x^2+y^2+z^2)) := by grind

/-- An edge redistribution leaves its connection jet untouched, and
deposits equal and opposite radial moments at its two endpoints. -/
theorem edge_redistribution (x y l r t : A) :
    ((x+t)-(y+t), (l+t)+(r-t))=(x-y,l+r) := by
  apply Prod.ext
  · change (x+t)-(y+t)=x-y
    grind
  · change (l+t)+(r-t)=l+r
    grind

/-- Local common rotations cancel out of radial sums by Gauss. The
global link variation they induce is precisely a vertex gauge tangent. -/
theorem local_gauge_pairing (p q r u : A) :
    p*u+q*u+r*u+(-(p+q+r))*u=0 := by grind
end
end LQG.Kinematics.KS.QSDBCCFullWilsonJet

