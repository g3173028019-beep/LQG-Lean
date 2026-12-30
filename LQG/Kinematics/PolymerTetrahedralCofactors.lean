import LQG.Kinematics.PolymerGraphBondCharges
/-! Actual tetrahedral P1 scalar shape functions and flux/volume coefficients.
The polynomial cofactor identities let us quantize the two-face metric
without prescribing unrelated weights on arbitrary graph links. -/
namespace LQG.Kinematics.Polymer.Tetra
open Lean.Grind
variable {R:Type} [CommRing R]
structure V (R:Type) where
 x:R
 y:R
 z:R
def add (a b:V R):V R:=⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def scale (r:R)(a:V R):V R:=⟨r*a.x,r*a.y,r*a.z⟩
def dot (a b:V R):R:=a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b:V R):V R:=⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def det (a b c:V R):R:=dot a (cross b c)
def f0 (a b c:V R):V R:=scale (-1) (add (cross b c) (add (cross c a) (cross a b)))
def reconstruct (a b c:V R)(p q r t:R):V R:=
 add (scale p (f0 a b c)) (add (scale q (cross b c)) (add (scale r (cross c a)) (scale t (cross a b))))
theorem V.ext {a b:V R}(hx:a.x=b.x)(hy:a.y=b.y)(hz:a.z=b.z):a=b:=by cases a;cases b;congr
/-- Twice the inward face normals F_i are the three cofactors and their
negative sum. For any affine nodal samples, Σ 2F_i φ_i=det·∇φ. -/
theorem affine_exact (a b c g:V R)(p:R):
 reconstruct a b c p (p+dot g a) (p+dot g b) (p+dot g c)=scale (det a b c) g:=by
 apply V.ext <;> dsimp [reconstruct,f0,det,cross,dot,scale,add] <;> grind
theorem energy_exact (a b c g:V R)(p:R):
 let t:=reconstruct a b c p (p+dot g a) (p+dot g b) (p+dot g c)
 dot t t=det a b c*det a b c*dot g g:=by
 dsimp only;rw [affine_exact];dsimp only [dot,scale];grind
/-- With D=6V and real faces F_i=cofactor_i/2 this says
|F₁·(F₂×F₃)|=(9/2)V². No regular-tetrahedron assumption. -/
theorem volume_from_faces (a b c:V R):
 det (cross b c) (cross c a) (cross a b)=det a b c*det a b c:=by
 dsimp [det,dot,cross];grind
/-- For a phase u_i, the discrete Bohr gradient uses its real and
imaginary parts. Adding a common complex constant changes neither. -/
theorem constant_shift (a b c:V R)(p q r t k:R):
 reconstruct a b c (p+k) (q+k) (r+k) (t+k)=reconstruct a b c p q r t:=by
 apply V.ext <;> dsimp [reconstruct,f0,add,scale] <;> grind
#print axioms affine_exact
#print axioms energy_exact
#print axioms volume_from_faces
end LQG.Kinematics.Polymer.Tetra
