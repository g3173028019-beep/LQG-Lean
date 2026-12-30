import LQG.Geometry.HalfTripleAbsolute
import LQG.Geometry.OrientedShapeCommutator
/-! Transport local cube and square identities to arbitrary *named*
slots. All other magnetic labels can be entangled: they are fixed only
when evaluating a component, never collapsed to a product state. -/
namespace LQG.Geometry.MagneticHalfLocalVolume
open Lean.Grind LQG.Geometry.LabeledPauliEdges LQG.Geometry.NamedMagneticPauli
open LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.OrientedShapeCommutator
open LQG.Geometry.PhysicalPauliPermutations (Axis B3 State act1 act2 act3 pair4)
open LQG.Geometry.HalfTripleAbsolute (pair13 pair23)
variable {A R:Type} [DecidableEq A] [CommRing R]
theorem singleton (i:R) (a:A) (k:Axis) (f:Wf A R):flux i [a] k f=one i a k f:=by
 funext s;simp only [flux];grind
theorem chart12 (i:R) {a b c:A} (ab:a≠b) (f:Wf A R) (s:Config A) (p:B3):
 dot4 i [a] [b] f (chart s a b c p)=pair4 i (fun w=>f (chart s a b c w)) p:=by
 simp only [dot4,piece,singleton,pair4,act_first i s,act_second i ab s]
theorem chart13 (i:R) {a b c:A} (ac:a≠c) (bc:b≠c) (f:Wf A R) (s:Config A) (p:B3):
 dot4 i [a] [c] f (chart s a b c p)=pair13 i (fun w=>f (chart s a b c w)) p:=by
 simp only [dot4,piece,singleton,pair13,act_first i s,act_third i ac bc s]
theorem chart23 (i:R) {a b c:A} (ab:a≠b) (ac:a≠c) (bc:b≠c) (f:Wf A R) (s:Config A) (p:B3):
 dot4 i [b] [c] f (chart s a b c p)=pair23 i (fun w=>f (chart s a b c w)) p:=by
 simp only [dot4,piece,singleton,pair23,act_second i ab s,act_third i ac bc s]
theorem chart123 (i:R) {a b c:A} (ab:a≠b) (ac:a≠c) (bc:b≠c) (f:Wf A R) (s:Config A) (p:B3):
 triple8 i [a] [b] [c] f (chart s a b c p)=LQG.Geometry.PhysicalPauliPermutations.triple8 i (fun w=>f (chart s a b c w)) p:=by
 simp only [triple8,three,singleton,LQG.Geometry.PhysicalPauliPermutations.triple8,LQG.Geometry.PhysicalPauliPermutations.abc,
   act_first i s,act_second i ab s,act_third i ac bc s]
theorem square (i:R) (ii:i*i= -1) {a b c:A} (ab:a≠b) (ac:a≠c) (bc:b≠c) (f:Wf A R) (s:Config A):
 triple8 i [a] [b] [c] (triple8 i [a] [b] [c] f) s=
  6*f s-2*(dot4 i [a] [b] f s+dot4 i [a] [c] f s+dot4 i [b] [c] f s):=by
 let p:B3:=(s a,s b,s c)
 have e:=chart_at s a b c
 conv => lhs; rw [←e]
 rw [chart123 i ab ac bc];simp only [chart123 i ab ac bc]
 rw [LQG.Geometry.HalfTripleAbsolute.square i ii,←chart12 i ab,←chart13 i ac bc,←chart23 i ab ac bc,chart_at]
theorem cube (i:R) (ii:i*i= -1) {a b c:A} (ab:a≠b) (ac:a≠c) (bc:b≠c) (f:Wf A R) (s:Config A):
 triple8 i [a] [b] [c] (triple8 i [a] [b] [c] (triple8 i [a] [b] [c] f)) s=12*triple8 i [a] [b] [c] f s:=by
 have aux (p:B3):
     triple8 i [a] [b] [c] (triple8 i [a] [b] [c] (triple8 i [a] [b] [c] f)) (chart s a b c p)=
       12*triple8 i [a] [b] [c] f (chart s a b c p):=by
   simp only [chart123 i ab ac bc,LQG.Geometry.HalfTripleAbsolute.cube i ii]
 simpa only [chart_at] using aux (s a,s b,s c)
#print axioms square
#print axioms cube
end LQG.Geometry.MagneticHalfLocalVolume
