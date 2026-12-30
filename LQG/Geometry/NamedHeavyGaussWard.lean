import LQG.Geometry.MixedVolumePairDifference
import LQG.Geometry.OrientedTripleIncidence
import LQG.Geometry.NamedMagneticPauli
/-! Gauss projection on n named microscopic half legs plus the two
Schwinger occupations of a distinguished arbitrary-spin leg. Contract
the true magnetic generators before making any trace assumption. -/
namespace LQG.Geometry.NamedHeavyGaussWard
open Lean.Grind Std LQG.Geometry.MixedLegMagneticCasimir LQG.Geometry.LabeledPauliEdges
open LQG.Geometry.PhysicalPauliPermutations (Axis pauli)
open LQG.Geometry.NamedMagneticPauli (one put)
open LQG.Geometry.OrientedTripleIncidence
open LQG.Geometry.MixedTripleMagneticCube (sc xs ys zs)
variable {A R:Type} [DecidableEq A] [CommRing R]
abbrev State (A R:Type):=Nat→Nat→Config A→R
def bo (i:R):Axis→Wave R→Wave R | .x=>X | .y=>Y i | .z=>Z
def h (i:R) (k:Axis) (f:State A R):State A R:=fun p q s=>bo i k (fun n m=>f n m s) p q
def little (i:R) (a:A) (k:Axis) (f:State A R):State A R:=fun p q s=>one i a k (f p q) s
def cas (f:State A R):State A R:=fun p q s=>C (fun n m=>f n m s) p q
def su (l:List A) (v:A→State A R):State A R:=fun p q s=>S l (fun a=>v a p q s)
def pair (i:R) (a:A) (f:State A R):State A R:=fun p q s=>
 h i .x (little i a .x f) p q s+h i .y (little i a .y f) p q s+h i .z (little i a .z f) p q s
def Gauss (i:R) (l:List A) (f:State A R):Prop:=∀k,su l (fun a=>little i a k f)=fun n m s=> -h i k f n m s
theorem bo_lin (i:R) (k:Axis) (v w:R) (f g:Wave R):bo i k (comb v w f g)=comb v w (bo i k f) (bo i k g):=by
 funext p q;cases k <;> simp only [bo,X,Y,Z,eLin,fLin,comb] <;> grind
theorem bo_sc (i r:R) (k:Axis) (f:Wave R):bo i k (sc r f)=sc r (bo i k f):=by
 cases k; exact xs _ _;exact ys _ _ _;exact zs _ _
theorem sumop (i:R) (k:Axis) (l:List A) (v:A→State A R):
 h i k (su l v)=su l (fun a=>h i k (v a)):=by
 funext p q s
 induction l with
 | nil=>cases k <;> simp only [h,su,bo,S,X,Y,Z,E,F] <;> first | grind | (split <;> grind) | (split <;> split <;> grind)
 | cons a l ih=>
   let f:=fun n m=>v a n m s
   let g:=fun n m=>su l v n m s
   have e:(fun n m=>su (a::l) v n m s)=comb 1 1 f g:=by funext n m;simp only [su,S,comb,f,g];grind
   change bo i k (fun n m=>su (a::l) v n m s) p q=h i k (v a) p q s+su l (fun a=>h i k (v a)) p q s
   rw [e,bo_lin];change 1*h i k (v a) p q s+1*h i k (su l v) p q s=_;rw [ih];grind
theorem negative (i:R) (k:Axis) (f:State A R):
 h i k (fun n m s=> -f n m s)=fun n m s=> -h i k f n m s:=by
 funext p q s;let g:=fun n m=>f n m s
 have e:(fun n m=> -f n m s)=sc (-1) g:=by funext n m;simp only [sc,g];grind
 change bo i k (fun n m=> -f n m s) p q= -bo i k g p q
 rw [e,bo_sc];simp only [sc];grind
theorem sum_pair (i:R) (ii:i*i= -1) (l:List A) (f:State A R) (g:Gauss i l f):
 su l (fun a=>pair i a f)=fun p q s=> -cas f p q s:=by
 funext p q s
 have eq (k:Axis):su l (fun a=>h i k (little i a k f)) p q s= -h i k (h i k f) p q s:=by
   rw [←sumop,g k,negative]
 change S l (fun a=>h i .x (little i a .x f) p q s+h i .y (little i a .y f) p q s+h i .z (little i a .z f) p q s)=_
 rw [plus,plus];change su l (fun a=>h i .x (little i a .x f)) p q s+
  su l (fun a=>h i .y (little i a .y f)) p q s+su l (fun a=>h i .z (little i a .z f)) p q s=_
 rw [eq,eq,eq];have H:=car i ii (fun n m=>f n m s) p q;simp only [h,bo,cas] at *;grind
#print axioms sum_pair
end LQG.Geometry.NamedHeavyGaussWard
