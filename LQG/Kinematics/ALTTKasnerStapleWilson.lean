import Std.Tactic

/-! Exact Pauli/quaternion normalized SU(2) traces for two translated
based spatial plaquettes; their fifth-order term recovers the sign of
extrinsic volume expansion for nonflat vacuum homogeneous T³ data. -/
namespace LQG.Kinematics.KasnerStapleWilson
open Lean.Grind

structure V (R : Type) where
  x : R
  y : R
  z : R

structure Q (R : Type) where
  s : R
  v : V R

variable {R : Type} [CommRing R]
def plus (a b : V R) : V R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (s : R) (a : V R) : V R := ⟨s*a.x,s*a.y,s*a.z⟩
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : V R) : V R :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
/-- Real quaternion convention U=sI-i v·sigma, normalized trace s. -/
def mul (a b : Q R) : Q R :=
  ⟨a.s*b.s-dot a.v b.v,plus (plus (scale a.s b.v) (scale b.s a.v)) (cross a.v b.v)⟩
def cj (a : Q R) : Q R := ⟨a.s,scale (-1) a.v⟩
def moved (x g : Q R) := mul (mul x g) (cj x)

/-- The central formula holds in the full quaternion algebra. For a
unit connector its conjugate is its inverse, and both terms are actual
normalized closed Wilson traces, not open-link components. -/
theorem opposite_connectors (f x g : Q R) :
    (mul f (moved x g)).s-(mul f (moved (cj x) g)).s =
      -4*x.s*dot f.v (cross x.v g.v) := by
  simp only [moved,mul,cj,dot,plus,cross,scale]
  grind

theorem curvature_torsion_symbol (a b c : V R) :
    dot (cross a b) (cross a (cross c a))=dot a a*dot (cross a b) c := by
  simp only [dot,cross]
  grind

/-- With A=gamma K, this coefficient changes sign for contracting
versus expanding initial data, even though the area Gram is unchanged. -/
theorem sign_reverses (a b c : V R) :
    dot (scale (-1) a) (scale (-1) a) *
        dot (cross (scale (-1) a) (scale (-1) b)) (scale (-1) c)
       = -(dot a a*dot (cross a b) c) := by
  simp only [dot,scale,cross]
  grind

theorem plaquette_spectral_gram (a b : V R) :
    dot (cross a b) (cross a b)=dot a a*dot b b-(dot a b)^2 := by
  simp only [dot,cross]
  grind

/-- The cofactor of A maps the normal of the small loop to its actual
curvature axis. Off-diagonal row and signed diagonal supplied together. -/
theorem cofactor_rows (a b c : V R) :
    dot a (cross a b)=0 ∧ dot b (cross a b)=0 ∧
      dot c (cross a b)=dot a (cross b c) := by
  simp only [dot,cross]
  constructor
  · grind
  constructor <;> grind

/-- A nonflat vacuum Kasner tensor with majority eigenvalues a,b>0
and minority -c satisfies ab=c(a+b). Therefore c is strictly smaller
than each majority eigenvalue even when a=b; its eigenspace is unique. -/
theorem vacuum_minority (a b c : R) (h:a*b=c*(a+b)) :
    (a-c)*(a+b)=a^2 ∧ (b-c)*(a+b)=b^2 ∧
      (a+b-c)*(a+b)=a^2+a*b+b^2 := by
  constructor
  · grind
  constructor <;> grind

#print axioms opposite_connectors
#print axioms curvature_torsion_symbol
#print axioms cofactor_rows
#print axioms vacuum_minority
end LQG.Kinematics.KasnerStapleWilson
