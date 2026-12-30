import Std.Tactic

/-! A metric-adapted but fixed dual BCC graph makes actual
Ashtekar--Barbero link transport compatible with BOTH endpoint fluxes
for signed anisotropic Bianchi I. Three measured rotation vectors
recover the entire test matrix, not only a Wilson trace. -/
namespace LQG.Kinematics.KS.QSDBCCMeasuredConnection
open Lean.Grind

structure P where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, BEq, Repr, Inhabited
def sub (a b : P) : P := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def w (a : P) : P := ⟨(3/2)*a.x,a.y,a.z⟩
def dot3 (a b : P) : Rat := a.x*b.x+a.y*b.y+a.z*b.z
def sq (c a : P) := dot3 (sub c a) (w (sub c a))
def ctr : P := ⟨1/2,1/8,0⟩
def four : Array P := #[⟨0,0,0⟩,⟨1,0,0⟩,⟨1/2,1/2,1/2⟩,⟨1/2,1/2,-1/2⟩]
def nb : Array P := #[⟨1,1,0⟩,⟨0,1,0⟩,⟨1/2,-1/2,-1/2⟩,⟨1/2,-1/2,1/2⟩]
def child : Array P := #[⟨3/4,1/2,0⟩,⟨1/4,1/2,0⟩,⟨1/2,0,-1/8⟩,⟨1/2,0,1/8⟩]
def axes : Array P := #[⟨1,1,0⟩,⟨-1,1,0⟩,⟨0,-1,-1⟩,⟨0,-1,1⟩]
def scale (r : Rat) (p : P) : P := ⟨r*p.x,r*p.y,r*p.z⟩
def R := List.range 4

/-- Both tetrahedra of each actual incident face have the stated
positive-metric circumcentres. The label of the omitted vertex is
the same as that of the opposite exterior neighbour. -/
theorem real_centres :
    R.all (fun j => sq ctr four[j]! == sq ctr four[0]!)=true ∧
    R.all (fun i => R.all (fun j => i==j ||
      sq child[i]! four[j]! == sq child[i]! nb[i]!))=true := by decide +kernel

theorem transported_axial_flux :
    R.all (fun i => w (sub child[i]! ctr) ==
        scale (if i<2 then 3/8 else 1/8) axes[i]!)=true := by decide +kernel

/-- Squared true rotations in long-edge units sqrt(8)*ell give the
two inequivalent angles 3 gamma h/2 and gamma h/2. -/
theorem true_angle_ratio :
    R.map (fun i => let a:=w (sub child[i]! ctr); 8*dot3 a a) =
        [9/4,9/4,1/4,1/4] := by decide +kernel

def mat : Array (Array Rat) :=
  #[#[1/4,-1/4,0],#[3/8,3/8,-1/8],#[0,0,-1/8]]
def inv : Array (Array Rat) :=
  #[#[2,4/3,-4/3],#[-2,4/3,-4/3],#[0,0,-8]]
theorem three_axes_independent :
    (List.range 3).all (fun i => (List.range 3).all (fun j =>
      (((List.range 3).map (fun k => (mat[i]!)[k]!*(inv[k]!)[j]!)).sum) ==
         (if i==j then 1 else 0)))=true := by decide +kernel

def branch (i : Nat) : Rat := if i==0 then 3/2 else 1
theorem centres_strictly_inside :
    (List.range 3).all (fun i => (List.range 3).all (fun j =>
      (List.range 3).all (fun k => i==j || i==k || j==k ||
      (let t:Rat:=(branch j+branch k-branch i)/(4*branch j)
       0<t && t<1/2))))=true := by decide +kernel

section
variable {A : Type} [CommRing A]
/-- Scalar quaternion part of two perpendicular equal SU(2) steps
and their inverses. For the true diamond Wilson a=gamma h/2. -/
theorem diamond_commutator (c s : A) (h : c^2+s^2=1) :
    c^4+2*c^2*s^2-s^4=1-2*s^4 := by grind
theorem adjoint_ambiguity (u : A) :
    4*(-u)^2-1=4*u^2-1 := by grind
theorem signed_bianchi_density (h : A) :
    (3*h+2*h+2*h)^2-((3*h)^2+(2*h)^2+(2*h)^2)=32*h^2 := by grind
end
end LQG.Kinematics.KS.QSDBCCMeasuredConnection
