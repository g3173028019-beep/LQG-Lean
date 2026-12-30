import LQG.Geometry.GroupedMagneticOrientation
/-! Magnetic Ward identity with the two quantum same-leg contact terms.
Neither repeated triple vanishes by itself (classical shortcuts fail). -/
namespace LQG.Geometry.OrientedFluxContractions
open Lean.Grind
open LQG.Geometry.NamedMagneticPauli
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.OrientedShapeCommutator
variable {A R:Type} [DecidableEq A] [CommRing R]
def Apart (u v:List A):Prop:=∀a,a∈u→a∉v
theorem apart_rev (u v:List A) (ok:Apart u v):Apart v u:=fun a h h'=>ok a h' h
theorem sw1 (i:R) (ii:i*i= -1) (u v w:List A) (ok:v.Nodup) (dis:Apart u v) (f:Wf A R) (s:Config A):
 triple8 i u v w f s= -triple8 i v u w f s:=by
 have S p q r:three i u v w p q r f=three i v u w q p r f:=separate i ii u v ok dis p q _
 simp only [triple8,S];grind
theorem sw2 (i:R) (ii:i*i= -1) (u v w:List A) (ok:w.Nodup) (dis:Apart v w) (f:Wf A R) (s:Config A):
 triple8 i u v w f s= -triple8 i u w v f s:=by
 have S p q r:three i u v w p q r f=three i u w v p r q f:=by unfold three;rw [separate i ii v w ok dis]
 simp only [triple8,S];grind
theorem same12 (i:R) (ii:i*i= -1) (u v:List A) (ok:u.Nodup) (f:Wf A R) (s:Config A):
 triple8 i u u v f s=2*i*dot4 i u v f s:=by
 let z:=fun (a b:Axis)=>congrFun (self i ii u ok a b (flux i v .z f)) s
 let x:=fun (a b:Axis)=>congrFun (self i ii u ok a b (flux i v .x f)) s
 let y:=fun (a b:Axis)=>congrFun (self i ii u ok a b (flux i v .y f)) s
 have t:=z .x .y;have v1:=x .y .z;have v2:=y .z .x
 simp only [axisCross] at t v1 v2
 simp only [triple8,three,dot4,piece];grind
theorem same23 (i:R) (ii:i*i= -1) (u v:List A) (ok:v.Nodup) (f:Wf A R) (s:Config A):
 triple8 i u v v f s=2*i*dot4 i u v f s:=by
 have H (a b k:Axis):=congrArg (fun g:Wf A R=>flux i u k g s) (self i ii v ok a b f)
 have X:=H .y .z .x;have Y:=H .z .x .y;have Z:=H .x .y .z
 simp only [axisCross,flux_sub,flux_scale] at X Y Z
 simp only [triple8,three,dot4,piece];grind

theorem contacts (i:R) (ii:i*i= -1) (u v:List A) (su:u.Nodup) (sv:v.Nodup) (apart:Apart u v) (f:Wf A R) (s:Config A):
 triple8 i u v u f s+triple8 i u v v f s=0:=by
 rw [sw2 i ii u v u su (apart_rev u v apart),same12 _ ii _ _ su,same23 _ ii _ _ sv];grind
theorem ground (i:R) (u v w:List A) (f:Wf A R) (gauss:∀k,flux i w k f=fun _=>0) (s:Config A):
 triple8 i u v w f s=0:=by simp only [triple8,three,gauss,flux_zero];grind
#print axioms contacts
#print axioms ground
end LQG.Geometry.OrientedFluxContractions
