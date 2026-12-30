import LQG.Kinematics.GraphHolonomy
import Mathlib.Tactic.Group
/-! Elementary cube in Han 2612.40411v1 §IV, before any near-center
approximation. Twelve independent noncommuting links, with the parallel
transports made explicit. Cyclically exchanging adjacent directions of the
six monotone corner paths gives the six outward plaquettes. -/
noncomputable section
namespace LQG.Continuum.Cube
variable {G:Type*} [Group G]

/-- Suffixes are the values of the two transverse coordinates in order
(x-links: y,z; y-links: x,z; z-links: x,y). -/
structure Links (G:Type*) where
  x00:G
  x01:G
  x10:G
  x11:G
  y00:G
  y01:G
  y10:G
  y11:G
  z00:G
  z01:G
  z10:G
  z11:G

def square (a b c d:G):G := (a*b)*(c*d)⁻¹
def paths (u:Links G) : Fin 6→G := ![
  u.x00*u.y10*u.z11, u.x00*u.z10*u.y11, u.z00*u.x01*u.y11,
  u.z00*u.y01*u.x11, u.y00*u.z01*u.x11, u.y00*u.x10*u.z11]
def rawFace (u:Links G) : Fin 6→G := ![
  square u.y10 u.z11 u.z10 u.y11, square u.x00 u.z10 u.z00 u.x01,
  square u.x01 u.y11 u.y01 u.x11, square u.z00 u.y01 u.y00 u.z01,
  square u.z01 u.x11 u.x10 u.z11, square u.y00 u.x10 u.x00 u.y10]
def transporter (u:Links G) : Fin 6→G := ![u.x00,1,u.z00,1,u.y00,1]
def face (u:Links G) (i:Fin 6) := transporter u i * rawFace u i * (transporter u i)⁻¹
def ordered (f:Fin 6→G) := f 0*f 1*f 2*f 3*f 4*f 5

/-- Each sheet factor is the associated independent square, not a face
defined tautologically as the difference of neighboring paths. -/
theorem path_boundary (u:Links G) (i:Fin 6) :
    face u i=paths u i*(paths u (i+1))⁻¹ := by
  fin_cases i <;> norm_num [face,rawFace,transporter,paths,square,Fin.reduceFinMk] <;> group

theorem cube_bianchi (u:Links G) : ordered (face u)=1 := by
  simp [ordered,face,rawFace,transporter,square,Fin.reduceFinMk] <;> group

#print axioms path_boundary
#print axioms cube_bianchi
end LQG.Continuum.Cube
