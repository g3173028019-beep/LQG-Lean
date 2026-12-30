import LQG.Kinematics.AnalyticMeshManifoldNamedHaar
/-! Genuine local triangular probes shrinking to a spatial point. Their
three sides close, have regular affine velocity, and distinct triangles
at arbitrary positive scales have disjoint geometric supports. Within a
triangle different sides have only endpoint contact. -/
namespace LQG.Kinematics.AnalyticMesh.ShrinkingLoops
open Lean.Grind Polymer.Tetra
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
inductive Side | first | diagonal | last deriving DecidableEq, Repr
def next:Side→Side | .first=>.diagonal | .diagonal=>.last | .last=>.first
def corner (r:R):Side→V R | .first=>⟨r,0,0⟩ | .diagonal=>⟨r,r,0⟩ | .last=>⟨r,0,r⟩
def point (r:R):Side→R→V R | .first,t=>⟨r,r*t,0⟩ | .diagonal,t=>⟨r,r*(1-t),r*t⟩ | .last,t=>⟨r,0,r*(1-t)⟩
def step (r:R):Side→V R | .first=>⟨0,r,0⟩ | .diagonal=>⟨0,-r,r⟩ | .last=>⟨0,0,-r⟩
theorem starts (r:R)(a:Side):point r a 0=corner r a:=by cases a <;> simp [point,corner] <;> grind
theorem closes (r:R)(a:Side):point r a 1=corner r (next a):=by cases a <;> simp [point,corner,next] <;> grind
theorem affine_form (r t:R)(a:Side):point r a t=Polymer.Tetra.add (corner r a) (Polymer.Tetra.scale t (step r a)):=by
 cases a <;> apply V.ext <;> dsimp [point,corner,step,Polymer.Tetra.add,Polymer.Tetra.scale] <;> grind
theorem plane (r t:R)(a:Side):(point r a t).x=r:=by cases a <;> rfl
theorem spatial_bound {r t:R}(rr:0<r)(inside:segment t)(a:Side):
 (point r a t).x=r ∧ 0≤(point r a t).y ∧ (point r a t).y≤r ∧ 0≤(point r a t).z ∧ (point r a t).z≤r:=by
 obtain ⟨l,h⟩:=inside
 have lo:0≤r*t:=OrderedRing.mul_nonneg (show 0≤r by grind) l
 have high:r*t≤r:=by have q:=OrderedRing.mul_nonneg (show 0≤r by grind) (show 0≤1-t by grind);grind
 cases a <;> dsimp [point] <;> grind
theorem embedding_side {r:R}(nr:0<r)(a:Side):embedding (point r a):=by
 intro t u _ _ eq
 have inv:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have y:=congrArg V.y eq;have z:=congrArg V.z eq
 cases a <;> dsimp [point] at y z <;> grind
theorem regular_side {r:R}(nr:0<r)(a:Side):regular (step r a):=by
 cases a <;> dsimp [regular,step] <;> grind
theorem distinct_radii {r s:R}(diff:r≠s)(a b:Side)(x y:R):point r a x≠point s b y:=by
 intro eq;exact diff ((plane r x a).symm.trans ((congrArg V.x eq).trans (plane s y b)))
theorem only_ends {r:R}(nr:0<r){a b:Side}(diff:a≠b)(t u:R)(eq:point r a t=point r b u):
 (t=0∨t=1) ∧ (u=0∨u=1):=by
 have inv:r*r⁻¹=1:=Field.mul_inv_cancel (by grind)
 have y:=congrArg V.y eq;have z:=congrArg V.z eq
 cases a <;> cases b <;> dsimp [point] at y z <;> grind
theorem word_separation {K:Type}(scale:K→R)(pos:∀k,0<scale k)(inj:Function.Injective scale){a b:K×Side}(ne:a≠b)(u v:R):
 point (scale a.1) a.2 u=point (scale b.1) b.2 v→u=0∨u=1:=by
 intro eq
 have radii:scale a.1=scale b.1:=(plane _ _ _).symm.trans ((congrArg V.x eq).trans (plane _ _ _))
 have k:=inj radii
 obtain ⟨i,s⟩:=a;obtain ⟨j,t⟩:=b;dsimp at k eq;subst j
 exact (only_ends (pos i) (fun h=>ne (Prod.ext rfl h)) u v eq).1
#print axioms word_separation
end LQG.Kinematics.AnalyticMesh.ShrinkingLoops
