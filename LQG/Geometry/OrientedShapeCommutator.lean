import LQG.Geometry.CollectiveFluxBrackets
/-! Arbitrary disjoint constituent bundles (heterogeneous total spins).
The oriented triple grasp is the actual commutator of the two
overlapping scalar face products. Its kernel contains every joint sharp
state of those two face products, independently of all spectator data. -/
namespace LQG.Geometry.OrientedShapeCommutator
open Lean.Grind
open LQG.Geometry.FluxCommutatorKernel LQG.Geometry.CollectiveFluxBrackets
open LQG.Geometry.NamedMagneticPauli LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.LabeledPauliEdges
variable {A R:Type} [DecidableEq A] [CommRing R]

def axisCross (i:R) (B:List A) : Axis→Axis→Wf A R→Wf A R
  | .x,.y,f=>flux i B .z f | .y,.z,f=>flux i B .x f | .z,.x,f=>flux i B .y f
  | .y,.x,f=>fun s=> -(flux i B .z f s) | .z,.y,f=>fun s=> -(flux i B .x f s)
  | .x,.z,f=>fun s=> -(flux i B .y f s) | _,_,_=>fun _=>0
def piece (i:R) (u v:List A) (k:Axis) (f:Wf A R) := flux i u k (flux i v k f)
def dot4 (i:R) (u v:List A) (f:Wf A R) : Wf A R := fun s=>
  piece i u v .x f s+piece i u v .y f s+piece i u v .z f s
def three (i:R) (u v w:List A) (p q r:Axis) (f:Wf A R) := flux i u p (flux i v q (flux i w r f))
def triple8 (i:R) (u v w:List A) (f:Wf A R) : Wf A R := fun s=>
  three i u v w .x .y .z f s+three i u v w .y .z .x f s+three i u v w .z .x .y f s-
  three i u v w .x .z .y f s-three i u v w .z .y .x f s-three i u v w .y .x .z f s

theorem contained (i:R) (U V:List A) (hn:∀a,a∈U→a∈V) (k l:Axis) (f:Wf A R) (s:Config A) :
    meet i V U k l f s=axisCross i U k l f s := by
  induction U with
  | nil=>cases k <;> cases l <;> simp [meet,axisCross,flux] <;> grind
  | cons p U ih=>
    have e:=ih (fun a h=>hn a (.tail _ h))
    simp only [meet,ite_eq_left (hn p (.head _)),e]
    cases k <;> cases l <;> simp [cross,axisCross,flux] <;> grind

theorem flux_zero (i:R) (U:List A) (k:Axis) :
    flux i U k (fun _=>0)=fun _=>0 := by
  let O:Wf A R:=fun _=>0
  have e:(fun s=>0*O s)=(fun _=>0):=by funext s;grind
  have h:=flux_scale i U k 0 O;rw [e] at h;funext s;rw [h];grind

theorem flux_neg (i:R) (U:List A) (k:Axis) (f:Wf A R) :
    flux i U k (fun s=> -(f s))=fun s=> -(flux i U k f s) := by
  have e:(fun s=>(-1)*f s)=fun s=> -(f s):=by funext s;grind
  have h:=flux_scale i U k (-1) f;rw [e] at h;funext s;rw [h];grind

theorem self (i:R) (hi:i*i= -1) (V:List A) (hv:V.Nodup) (k l:Axis) (f:Wf A R) :
    (fun s=>flux i V k (flux i V l f) s-flux i V l (flux i V k f) s)=
      fun s=>2*i*axisCross i V k l f s := by
  funext s;rw [overlap_bracket i hi V V hv,contained i V V (fun _ h=>h)]

theorem middle (i:R) (hi:i*i= -1) (U V W:List A) (hv:V.Nodup) (hw:W.Nodup)
    (huv:∀p,p∈U→p∉V) (huw:∀p,p∈U→p∉W) (hvw:∀p,p∈V→p∉W)
    (k l:Axis) (f:Wf A R) (s:Config A) :
    piece i U V k (piece i V W l f) s-piece i V W l (piece i U V k f) s=
      2*i*flux i U k (axisCross i V k l (flux i W l f)) s := by
  have rev:flux i V l (flux i W l (flux i U k (flux i V k f)))=
    flux i U k (flux i V l (flux i V k (flux i W l f))) := by
    rw [←separate i hi U W hw huw k l,←separate i hi U V hv huv k l,
      ←separate i hi V W hw hvw k l]
  simp only [piece,rev]
  have h:=congrArg (fun x=>flux i U k x s) (self i hi V hv k l (flux i W l f))
  simpa only [flux_sub,flux_scale] using h

theorem piece_add (i:R) (U V:List A) (k:Axis) (f h:Wf A R) :
    piece i U V k (fun s=>f s+h s)=fun s=>piece i U V k f s+piece i U V k h s := by
  simp only [piece,flux_add]

theorem piece_dot (i:R) (U V X Y:List A) (k:Axis) (f:Wf A R) (s:Config A) :
    piece i U V k (dot4 i X Y f) s=piece i U V k (piece i X Y .x f) s+
    piece i U V k (piece i X Y .y f) s+piece i U V k (piece i X Y .z f) s := by
  let A:=piece i X Y .x f;let B:=piece i X Y .y f;let C:=piece i X Y .z f
  have e1:=congrFun (piece_add i U V k (fun u=>A u+B u) C) s
  have e2:=congrFun (piece_add i U V k A B) s
  change piece i U V k (dot4 i X Y f) s=piece i U V k (fun u=>A u+B u) s+piece i U V k C s at e1
  change piece i U V k (fun u=>A u+B u) s=piece i U V k A s+piece i U V k B s at e2
  rw [e2] at e1;exact e1

theorem shape_bracket (i:R) (hi:i*i= -1) (U V W:List A) (hv:V.Nodup) (hw:W.Nodup)
    (huv:∀p,p∈U→p∉V) (huw:∀p,p∈U→p∉W) (hvw:∀p,p∈V→p∉W)
    (f:Wf A R) (s:Config A) :
    dot4 i U V (dot4 i V W f) s-dot4 i V W (dot4 i U V f) s=
      -(2*i)*triple8 i U V W f s := by
  have M:=fun (k l:Axis)=>middle i hi U V W hv hw huv huw hvw k l f s
  have xx:=M .x .x;have xy:=M .x .y;have xz:=M .x .z
  have yx:=M .y .x;have yy:=M .y .y;have yz:=M .y .z
  have zx:=M .z .x;have zy:=M .z .y;have zz:=M .z .z
  simp only [axisCross,flux_zero,flux_neg] at xx xy xz yx yy yz zx zy zz
  change (piece i U V .x (dot4 i V W f) s+piece i U V .y (dot4 i V W f) s+piece i U V .z (dot4 i V W f) s)-
    (piece i V W .x (dot4 i U V f) s+piece i V W .y (dot4 i U V f) s+piece i V W .z (dot4 i U V f) s)=_
  simp only [piece_dot,triple8,three];grind

theorem dot_scale (i:R) (U V:List A) (c:R) (f:Wf A R) :
    dot4 i U V (fun s=>c*f s)=fun s=>c*dot4 i U V f s := by
  funext s;simp only [dot4,piece,flux_scale];grind

/-- A common eigenwave of the two overlapping face products is killed
by the oriented triple grasp, even when the state is entangled with the
rest of the graph. Over characteristic zero (hi2) sign and factors cancel. -/
theorem sharp_implies_zero (i inv2:R) (hi:i*i= -1) (hi2:(2:R)*inv2=1)
    (U V W:List A) (hv:V.Nodup) (hw:W.Nodup)
    (huv:∀p,p∈U→p∉V) (huw:∀p,p∈U→p∉W) (hvw:∀p,p∈V→p∉W)
    (f:Wf A R) (x y:R) (hx:dot4 i U V f=fun s=>x*f s) (hy:dot4 i V W f=fun s=>y*f s) :
    triple8 i U V W f=fun _=>0 := by
  funext s;have h:=shape_bracket i hi U V W hv hw huv huw hvw f s
  rw [hx,hy,dot_scale,dot_scale,hx,hy] at h
  have e:=congrArg (fun z=>inv2*i*z) h;grind

#print axioms shape_bracket
#print axioms sharp_implies_zero
end LQG.Geometry.OrientedShapeCommutator
