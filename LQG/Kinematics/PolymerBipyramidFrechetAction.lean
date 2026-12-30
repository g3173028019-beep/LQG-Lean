import LQG.Kinematics.PolymerBipyramidAnyProperJet
/-! Use the ordinary full three-dimensional Fréchet condition (sup-norm
epsilon/rho in coordinates), not postulated edge derivative data. Only
differentiability *at A*, plus proper orientation there, is needed. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
open Lean.Grind Tetra
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def matrix (i j k:V R)(v:V R):V R:=add (scale v.x i) (add (scale v.y j) (scale v.z k))
def direction (p:Site):V R:=minusV (vertex p) (vertex .a)
def remainder (F:V R→V R)(L:V R→V R)(u:V R):V R:=
 minusV (minusV (F (add (vertex .a) u)) (F (vertex .a))) (L u)
/-- This is the sup-norm Fréchet derivative: for each error fraction e,
every cube of radius r<ρ has a remainder in the cube of radius e*r.
Taking r=‖u‖∞ gives the usual pointwise remainder bound and conversely. -/
def frechet (F L:V R→V R):Prop:=
 ∀e:R,0<e→∃ρ:R,0<ρ ∧ ∀r:R,0<r→r<ρ→∀u:V R,cube r u→cube (e*r) (remainder F L u)
theorem scaled_box (k:R)(pos:0≤k){r x:R}(h:box r x):box (k*r) (k*x):=by
 have a:=OrderedRing.mul_nonneg pos (show 0≤r+x by unfold box at h;grind)
 have b:=OrderedRing.mul_nonneg pos (show 0≤r-x by unfold box at h;grind)
 unfold box;grind
theorem scaled_cube (k:R)(pos:0≤k){r:R}{x:V R}(h:cube r x):cube (k*r) (scale k x):=
 ⟨scaled_box k pos h.x,scaled_box k pos h.y,scaled_box k pos h.z⟩
theorem inputs (p:Site)(hp:p∈[Site.b,.c,.north]):cube (2:R) (direction p):=by
 cases p <;> first | contradiction | (constructor <;> dsimp [box,direction,vertex,minusV,add,scale] <;> grind)
theorem actual_derivative (F:V R→V R)(i j k:V R)(df:frechet F (matrix i j k)):
 first_order F (matrix i j k (direction .b)) (matrix i j k (direction .c)) (matrix i j k (direction .north)):=by
 classical
 intro e epos
 let δ:=e*(2:R)⁻¹
 have dpos:0<δ:=OrderedRing.mul_pos epos (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have de:2*δ=e:=by have iv:=Field.mul_inv_cancel (show (2:R)≠0 by grind);dsimp [δ];grind
 obtain ⟨ρ,rpos,limit⟩:=df δ dpos
 let b:=if ρ≤1 then ρ else 1
 have hb:0<b ∧ b≤1 ∧ b≤ρ:=by dsimp [b];split <;> grind
 let t:=b*(4:R)⁻¹
 have tpos:0<t:=OrderedRing.mul_pos hb.1 (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have tb:4*t=b:=by have iv:=Field.mul_inv_cancel (show (4:R)≠0 by grind);dsimp [t];grind
 have ti:=Field.mul_inv_cancel (show t≠0 by grind)
 let residual (p:Site):=scale (t⁻¹) (remainder F (matrix i j k) (scale t (direction p)))
 have bound (p:Site)(hp:p∈[Site.b,.c,.north]):cube e (residual p):=by
   have u:=scaled_cube t (show 0≤t by grind) (inputs p hp)
   have q:=limit (t*2) (by grind) (by grind) _ u
   have h:=scaled_cube (t⁻¹) (show 0≤t⁻¹ by have nn:=Field.IsOrdered.inv_pos_iff.mpr tpos;grind) q
   have er:t⁻¹*(δ*(t*2))=e:=by calc _=(t*t⁻¹)*(2*δ):=by grind
                                    _=e:=by rw [ti,de];grind
   rw [er] at h;exact h
 have identity (p:Site):step F p t=scale t (add (matrix i j k (direction p)) (residual p)):=by
   apply V.ext <;> dsimp [residual,remainder,step,ray,direction,minusV,scale,add,matrix] <;> grind
 exact ⟨t,tpos,by grind,residual .b,residual .c,residual .north,
   bound .b (by decide),bound .c (by decide),bound .north (by decide),identity _,identity _,identity _⟩
theorem sourceDet (i j k:V R):
 det (matrix i j k (direction .b)) (matrix i j k (direction .c)) (matrix i j k (direction .north))=
 3*det i j k:=by dsimp [det,dot,cross,matrix,direction,vertex,minusV,scale,add];grind
/-- Every actual proper differentiable map carrying the triangulated
scaffold to itself induces one of the six already realized actions. -/
theorem frechet_stabilizer (F:V R→V R)(f:Site→Site)(distinct:(permList f).Nodup)(hole:absent (f .north) (f .south)=true)
 (arcs:inside F f)(i j k:V R)(jac:0<det i j k)(df:frechet F (matrix i j k)):
 ∃r b,f=image (r,b,false):=by
 apply entire F f distinct hole arcs _ _ _ _ (actual_derivative F i j k df)
 rw [sourceDet];grind
#print axioms actual_derivative
#print axioms frechet_stabilizer
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Stabilizer.Jet
