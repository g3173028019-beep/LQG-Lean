import LQG.Kinematics.PolymerTetrahedralScalarCell
import LQG.Kinematics.MatterEndpointHaar
/-! Genuine SU(2) AL gluing at the common dual link of two tetrahedra.
The outgoing/outgoing convention uses hε. Unlike a naive magnetic
index identification this integration retains both separate node indices. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter
variable {C:Type} [CommRing C]
abbrev Port (C:Type):=Bool→Bool→C
def link (s:Scalars C)(a:Port C)(g:U s):C:=
 sumb fun i=>sumb fun j=>a i j*entry (line s g) i j
def mix4 (s:Scalars C)(h:U s→C)(g:U s):C:=
 h g+h (phaseFrame s*g)+h (flipFrame s*g)+h ((phaseFrame s*flipFrame s)*g)
theorem mix_sum (s:Scalars C)(h:Bool→U s→C)(g:U s):
 mix4 s (fun g=>sumb fun a=>h a g) g=sumb (fun a=>mix4 s (h a) g):=by dsimp [mix4,sumb];grind
theorem mix_scale (s:Scalars C)(k:C)(h:U s→C)(g:U s):
 mix4 s (fun g=>k*h g) g=k*mix4 s h g:=by dsimp [mix4];grind
theorem moment (s:Scalars C)(i j k l:Bool)(g:U s):
 mix4 s (rawEntry s i j k l) g=2*δ i k*δ j l:=four_point s _ _ _ _ _
theorem point_rows (s:Scalars C)(i j k l:Bool)(g:U s):
 rawEntry s i j k l g=entry (line s g) i j*s.bar (entry (line s g) k l):=by
 cases i <;> cases k <;> rfl
theorem form (s:Scalars C)(a b:Port C)(g:U s):
 s.bar (link s a g)*link s b g=sumb (fun i=>sumb (fun j=>sumb (fun k=>sumb (fun l=>
   (s.bar (a i j)*b k l)*rawEntry s k l i j g)))):=by
 dsimp [link,sumb];simp only [point_rows,s.add,s.mul];grind
theorem poly_link (s:Scalars C)(a:Port C):BoundedPolynomial s (link s a):=by
 have u (i j:Bool):BoundedPolynomial s (fun g=>a i j*entry (line s g) i j):=
   (BoundedPolynomial.constant (a i j)).mul (line_poly s i j)
 exact ((u false false).add (u false true)).add ((u true false).add (u true true))
/-- Twice the true shared-link Haar Gram is the tensor product magnetic
Gram. Thus arbitrary entangled intertwiners are genuine states after
gluing (with √2 normalized fundamental edge); no finite group is used. -/
theorem glued (s:Scalars C)(H:LinkHaar s)(a b:Port C):
 4*H.integral (fun g=>s.bar (link s a g)*link s b g)=
 2*sumb (fun i=>sumb (fun j=>s.bar (a i j)*b i j)):=by
 apply quadrature s H ((poly_link s a).bar.mul (poly_link s b));intro g
 change mix4 s (fun k=>s.bar (link s a k)*link s b k) g=_
 simp only [form,mix_sum,mix_scale,moment]
 dsimp [sumb,δ];grind
#print axioms form
#print axioms glued
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
