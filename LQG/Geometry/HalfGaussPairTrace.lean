import LQG.Geometry.MagneticHalfLocalVolume
import LQG.Geometry.TriplePairCounting
/-! The Casimir sum rule in the full magnetic basis, before a state
or a trace is taken. D here uses 4 times the physical pair product. -/
namespace LQG.Geometry.HalfGaussPairTrace
open Lean.Grind Std
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.NamedMagneticPauli
open LQG.Geometry.PhysicalPauliPermutations (Axis)
open LQG.Geometry.CollectiveFluxBrackets LQG.Geometry.FluxCommutatorKernel LQG.Geometry.OrientedShapeCommutator
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.TriplePairCounting
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast
def D (i:R) (f:Wf A R) (s:Config A) (x y:A):=dot4 i [x] [y] f s
theorem involution (i:R) (ii:i*i= -1) (a:A) (k:Axis) (f:Wf A R) (s:Config A):
 one i a k (one i a k f) s=f s:=by
 have E:∀b,put s a b a=b:=by intro b;simp [put]
 have B:put s a (s a)=s:=by funext j;unfold put;split <;> grind
 cases k <;> cases eq:s a <;> simp only [explicit_one,E,put_same,eq,phase,next,Bool.not_false,Bool.not_true] <;> grind
theorem diag (i:R) (ii:i*i= -1) (f:Wf A R) (s:Config A) (x:A):D i f s x x=3*f s:=by
 simp only [D,dot4,piece,LQG.Geometry.MagneticHalfLocalVolume.singleton,involution i ii];grind
theorem sym (i:R) (f:Wf A R) (s:Config A) (x y:A):D i f s x y=D i f s y x:=by
 by_cases h:x=y
 · subst y;rfl
 · simp only [D,dot4,piece,LQG.Geometry.MagneticHalfLocalVolume.singleton,disjoint_slots i h]
theorem row (i:R) (l:List A) (a:A) (f:Wf A R) (s:Config A):
 S l (D i f s a)=dot4 i [a] l f s:=by
 induction l with
 | nil=>simp only [S,dot4,piece,flux,explicit_one];grind
 | cons b l ih=>
   simp only [S,D] at ih ⊢
   rw [ih]
   simp only [dot4,piece,LQG.Geometry.MagneticHalfLocalVolume.singleton];simp only [flux,one_add];grind
theorem pair (i:R) (ii:i*i= -1) (l:List A) (f:Wf A R)
 (g:∀k,flux i l k f=fun _=>0) (s:Config A):
 2*pairs l (D i f s)= -3*(l.length:R)*f s:=by
 have h:=symmetricRows l (D i f s) (sym i f s)
 have d:=same l (fun a=>D i f s a a) (fun _=>3*f s) (fun a _=>diag i ii f s a)
 have z:=zeros l (fun a=>S l (D i f s a)) (fun a _=>by
   rw [row];simp only [dot4,piece,g,flux_zero];grind)
 rw [z,d,constant] at h;grind
#print axioms pair
end LQG.Geometry.HalfGaussPairTrace
