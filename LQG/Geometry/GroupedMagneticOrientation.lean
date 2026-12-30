import LQG.Geometry.CollectiveHaarGrasps
/-! Three independent physical magnetic edge bundles, each resolved
into two actual microscopic edge representations. The eight edge triples
are exactly one collective orientation, with all operator order retained. -/
namespace LQG.Geometry.GroupedMagneticOrientation
open Lean.Grind
open LQG.Geometry.NamedMagneticPauli
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectiveFluxBrackets
open LQG.Geometry.OrientedShapeCommutator
variable {A R:Type} [DecidableEq A] [CommRing R]
theorem flux_join (i:R) (a b:List A) (k:Axis) (f:Wf A R):
 flux i (a++b) k f=fun s=>flux i a k f s+flux i b k f s:=by
 induction a with
 | nil=>funext s;simp only [List.nil_append,flux];grind
 | cons p t ih=>funext s;simp only [List.cons_append,flux,ih];grind

theorem left (i:R) (a b x y:List A) (f:Wf A R):
 triple8 i (a++b) x y f=fun s=>triple8 i a x y f s+triple8 i b x y f s:=by
 funext s;simp only [triple8,three,flux_join];grind
theorem middle (i:R) (x a b y:List A) (f:Wf A R):
 triple8 i x (a++b) y f=fun s=>triple8 i x a y f s+triple8 i x b y f s:=by
 funext s;simp only [triple8,three,flux_join,flux_add];grind
theorem right (i:R) (x y a b:List A) (f:Wf A R):
 triple8 i x y (a++b) f=fun s=>triple8 i x y a f s+triple8 i x y b f s:=by
 funext s;simp only [triple8,three,flux_join,flux_add];grind
def sum3 (T:List A→List A→List A→R) (x y z:Bool→List A):R:=
 T (x false) (y false) (z false)+T (x false) (y false) (z true)+
 T (x false) (y true) (z false)+T (x false) (y true) (z true)+
 T (x true) (y false) (z false)+T (x true) (y false) (z true)+
 T (x true) (y true) (z false)+T (x true) (y true) (z true)
theorem collect (i:R) (x y z:Bool→List A) (f:Wf A R) (s:Config A):
 sum3 (fun a b c=>triple8 i a b c f s) x y z=
 triple8 i (x false++x true) (y false++y true) (z false++z true) f s:=by
 rw [left];simp only [middle,right,sum3];grind
#print axioms collect
end LQG.Geometry.GroupedMagneticOrientation
