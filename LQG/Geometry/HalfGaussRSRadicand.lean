import LQG.Geometry.HalfGaussPairTrace
import LQG.Geometry.CyclicTangentVolume
/-! On every homogeneous spin-half Gauss vertex, the unweighted sum
of the true squared magnetic volume grasps is scalar. This identifies
the positive RS radicand through the local absolute-value polynomial. -/
namespace LQG.Geometry.HalfGaussRSRadicand
open Lean.Grind Std
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.OrientedShapeCommutator
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.OrderedCircuitEnergy LQG.Geometry.TriplePairCounting
open LQG.Geometry.HalfGaussPairTrace (D)
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast
def square8 (i:R) (f:Wf A R) (s:Config A) (a b c:A):=triple8 i [a] [b] [c] (triple8 i [a] [b] [c] f) s
theorem measured (i:R) (ii:i*i= -1) (l:List A) (nd:l.Nodup) (f:Wf A R)
 (g:∀k,flux i l k f=fun _=>0) (s:Config A):
 triples l (square8 i f s)=(l.length:R)*((l.length:R)^2-4)*f s:=by
 let d:=D i f s
 let v:=f s
 let z:=fun a b c=>d a b+d a c+d b c
 have A:=LQG.Geometry.CyclicTangentVolume.triples_order l (r:=fun a b=>a≠b) nd (square8 i f s)
    (fun a b c=>6*v+(-2)*z a b c)
    (fun a _ b _ c _ ab bc ac=>by
       have h:=LQG.Geometry.MagneticHalfLocalVolume.square i ii ab ac bc f s
       simp only [square8,d,z,D,v];grind)
 have B:=triple_sum l (fun _ _ _=>6*v) (fun a b c=>(-2)*z a b c)
 rw [triple_scale l (-2) z] at B
 have C:=triplePairs l d
 have E:=LQG.Geometry.HalfGaussPairTrace.pair i ii l f g s
 have F:=triple_scale l 6 (fun _ _ _=>v)
 have H:=tripleCount l v
 change triples l z=((l.length:R)-2)*pairs l d at C
 change 2*pairs l d= -3*(l.length:R)*v at E
 change triples l (square8 i f s)=(l.length:R)*((l.length:R)^2-4)*v
 grind
#print axioms measured
end LQG.Geometry.HalfGaussRSRadicand
