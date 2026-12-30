import LQG.Geometry.FluxTensorRotations
/-! Tensor-rank precession including its spin-Casimir ordering
correction. This controls Born moments of evolved geometric observables
even for a cut with classically exactly cancelling flux. -/
namespace LQG.Geometry.FluxTensorExchange
open Std Lean.Grind LQG.Geometry.CutCasimirTransport LQG.Geometry.MagneticCutTransitions
open LQG.Geometry.FluxTensorRotations
open LQG.Geometry.LabeledPauliEdges (Wf Config)
open LQG.Geometry.PhysicalPauliPermutations (Axis)
variable {A S R:Type} [CommRing R]

def step (a:Axis) (j:Trio S R) (e:Ax) (F:Ax→Wave S R):Wave S R:=
 rotate a e (fun v=>j a (F v))
def rot2 (a:Axis) (e:Ax) (F:Ax→Wave S R):Wave S R:=rotate a e (fun v=>rotate a v F)

theorem each (i h:R) (ii:i*i= -1) (hh:2*h=1) (a:Axis) (j:Trio S R) (jl:lin (j a))
 (T:Ax→Single S R) (e:Ax) (f:Wave S R)
 (C:∀u g,j a (T u g)=sub (T u (j a g)) (sm i (rotate a u (fun v=>T v g)))):
 sm (i*h) (sub (sq j a (T e f)) (T e (sq j a f)))=
 add (step a j e (fun u=>T u f)) (sm (i*h) (rot2 a e (fun u=>T u f))) := by
 let F:=fun u=>T u f
 let F':=fun u=>T u (j a f)
 have swap (u:Ax):F' u=mix 1 i (j a (F u)) (rotate a u F):=by
   have v:=C u f
   funext s;have z:=congrFun v s;simp only [F',F,mix,sub,sm] at *;grind
 have rr:=rotate_mix a e (1:R) i (fun u=>j a (F u)) (fun u=>rotate a u F)
 have eq:rotate a e F'=mix 1 i (step a j e F) (rot2 a e F):=by
   rw [funext swap];exact rr
 have left:=congrArg (j a) (C e f)
 rw [map_sub _ jl,map_sm _ jl,natural _ jl] at left
 have right:=C e (j a f)
 funext s;have x:=congrFun left s;have y:=congrFun right s;have z:=congrFun eq s
 simp only [F,F',sq,step,sub,sm,add,mix] at *;grind

variable [DecidableEq A]
/-- Exact Heisenberg generator for every flux-product moment (all
tensor powers and all repeated legs); the correction is the genuine
Cartesian tensor rotation Casimir rather than the vector constant. -/
theorem magnetic (i h:R) (ii:i*i= -1) (hh:2*h=1) (cut:List A) (nd:cut.Nodup)
 (L:List (List A)) (inc:∀u∈L,∀v∈u,v∈cut) (e:Ax) (f:Wf A R):
 let T:=word i h L
 let j:=J i h cut
 let F:=fun u=>T u f
 sm (i*h) (sub (cas j (T e f)) (T e (cas j f)))=
 add (triple (step .x j e F) (step .y j e F) (step .z j e F))
 (sm (i*h) (triple (rot2 .x e F) (rot2 .y e F) (rot2 .z e F))) := by
 let T:=word i h L
 let j:=J i h cut
 have z (a:Axis):=each i h ii hh a j (Jlin i h cut a) T e f (covariant i h ii hh cut nd L inc a)
 funext s
 have x:=congrFun (z .x) s;have y:=congrFun (z .y) s;have k:=congrFun (z .z) s
 simp only [cas,triple,map_add _ (wordlin i h L e),sm,sub,add] at *
 grind
#print axioms each
#print axioms magnetic
end LQG.Geometry.FluxTensorExchange
