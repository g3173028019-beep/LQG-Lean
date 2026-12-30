import LQG.Geometry.RegularShapeCovariance
/-! Exact projected Pauli covariance of nearly vanishing 1,3 cut of flat square. -/
namespace LQG.Geometry.FlatCutCovariance
open Lean.Grind LQG.Geometry.HaarTangentGeometry LQG.Geometry.RegularShapeCovariance
variable {R:Type} [CommRing R]
def sq : Four (V R):=⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨-1,0,0⟩,⟨0,-1,0⟩⟩
def cut (u:V R):Four (V R):=⟨u,zero,u,zero⟩
theorem frame (u:V R):b4 sq (uniform u)=⟨2*u.x,2*u.y,4*u.z⟩:=by
 cases u;simp only [sq,b4,sum4,uniform,perp,minus,plus,times,dot,V.mk.injEq];grind
def schur16 (u v:V R):R:=let l:=b4 sq (cut u); let r:=b4 sq (cut v);4*tr4 sq (cut u) (cut v)-2*l.x*r.x-2*l.y*r.y-l.z*r.z
theorem measured (u v:V R):schur16 u v=4*u.z*v.z ∧ im4 sq (cut u) (cut v)=0:=by
 cases u;cases v;simp only [schur16,sq,cut,tr4,b4,im4,sum4,perp,transverse,zero,minus,plus,times,dot,skew,cross];grind
#print axioms frame
#print axioms measured
end LQG.Geometry.FlatCutCovariance
