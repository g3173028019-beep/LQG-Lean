import LQG.Kinematics.KSCartanJacobianDensity
import LQG.Kinematics.KSActualMaurerCartanJet
/-! Verify the recovered oriented coframe under a real spatial
Jacobian and an internal SU(2) lift. This is needed for a phase to
be a function of the given triad, rather than of an auxiliary frame. -/
namespace LQG.Kinematics.KS.Cartan.Chart
open Lean.Grind
open LQG.Kinematics.PetalOrientation (V Q)
variable {R:Type}[CommRing R]
def densityPush (J E:Frame R):Frame R:=transformed (biv J) E
theorem one_row (J F:Frame R)(a:Axis):transformed J F a=directional F (J a):=by
 apply V.ext <;> dsimp [transformed,one,linear,pack,get,directional,V.dot,V.plus,V.scale] <;> grind
theorem cof_transform (J F:Frame R)(a:Axis):biv (transformed J F) a=densityPush J (biv F) a:=by
 dsimp only [biv,densityPush];rw [one_row,one_row,one_row]
 cases a <;> apply V.ext <;> dsimp [biv,next,directional,V.dot,V.cross,V.scale,V.plus] <;> grind
theorem det_transform (J F:Frame R):jac (transformed J F)=jac J*jac F:=by
 dsimp only [jac];rw [one_row,one_row,one_row]
 dsimp [directional,V.plus,V.scale,V.vol,V.dot,V.cross];grind
theorem det_cof (J:Frame R):jac (biv J)=jac J*jac J:=by dsimp [jac,biv,next,V.vol,V.cross,V.dot];grind
theorem det_density (J E:Frame R):jac (densityPush J E)=(jac J*jac J)*jac E:=by
 rw [densityPush,det_transform,det_cof]
theorem dir_arg (D:Frame R)(v:V R)(l:R):directional D (V.scale l v)=V.scale l (directional D v):=by
 apply V.ext <;> dsimp [directional,V.scale,V.plus] <;> grind
theorem dir_val (D:Frame R)(v:V R)(l:R):directional (fun a=>V.scale l (D a)) v=V.scale l (directional D v):=by
 apply V.ext <;> dsimp [directional,V.scale,V.plus] <;> grind
theorem scale_twice (v:V R)(x y:R):V.scale x (V.scale y v)=V.scale (x*y) v:=by
 apply V.ext <;> dsimp [V.scale] <;> grind
theorem coframe_push (J E:Frame R)(l L:R)(scale:L*jac J=l)(a:Axis):
 coframe (densityPush J E) L a=transformed J (coframe E l) a:=by
 dsimp only [coframe,densityPush];rw [cof_transform,show densityPush (biv J) (biv E) a=
 directional (biv E) (biv (biv J) a) from one_row _ _ _,double_cof,one_row]
 rw [dir_arg,scale_twice,scale]
 exact (dir_val (biv E) (J a) l).symm
theorem act_scale (g:Q R)(l:R)(v:V R):g.act (V.scale l v)=V.scale l (g.act v):=by
 apply V.ext <;> dsimp [Q.act,Q.prod,Q.bar,V.plus,V.dot,V.scale,V.cross,V.neg] <;> grind
theorem coframe_rotation (g:Q R)(u:g.norm=1)(E:Frame R)(l:R)(a:Axis):
 coframe (fun b=>g.act (E b)) l a=g.act (coframe E l a):=by
 rw [coframe,rotated g u,←act_scale];rfl
/-- Physical local cocycle identity, for a combined transformation.
First pull the coframe back spatially, including Hessian terms;
then transform with a (generally spatially varying) SU(2) rotation. -/
theorem combined (J:Frame R)(h:Jet R)(symm:∀a b,h a b=h b a)(E:Frame R)(j:Jet R)
 (l s:R)(r:l*l*jac E=s)(sgn:s*s=1)(g:Q R)(u:g.norm=1)(dg:Axis→Q R)(tan:∀a,orthog g (dg a)=0):
 let e:=coframe E l
 let f:=transformed J e
 let k:=transformedJet J h e j
 s*(form (fun b=>g.act (f b)) (fun a b=>derivRot g (dg a) (f b) (k a b))-jac J*form e j)=
 2*pair3 (densityPush J E) (fun a=>omega g (dg a)):=by
 dsimp only
 rw [←chart_density J h symm (coframe E l) j,honest_cocycle g u dg tan]
 have recovery:biv (coframe E l)=fun a=>V.scale s (E a):=funext (reconstructed E l s r)
 dsimp only [pair3];simp only [cof_transform,recovery,densityPush,one_row,dir_val,V.dot_scale];grind
#print axioms coframe_push
#print axioms combined
end LQG.Kinematics.KS.Cartan.Chart
