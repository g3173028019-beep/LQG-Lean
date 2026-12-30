import LQG.Geometry.NamedMixedSquare
import LQG.Geometry.HalfGaussRSRadicand
/-! The physical two types of grasp squares on n halves and one
unbounded mobile Schwinger spin, resolved before the positive root.
All other entangled magnetic configurations remain unrestricted. -/
namespace LQG.Geometry.MixedGaussVolumeRegister
open Lean.Grind Std LQG.Geometry.NamedHeavyGaussWard LQG.Geometry.NamedHeavyPairAction LQG.Geometry.MixedGaussRowSquare
open LQG.Geometry.OrientedTripleIncidence LQG.Geometry.OrderedCircuitEnergy LQG.Geometry.TriplePairCounting
open LQG.Geometry.HalfGaussPairTrace (D)
open LQG.Geometry.HalfGaussRSRadicand (square8)
open LQG.Geometry.LabeledPauliEdges (Config)
open LQG.Geometry.NamedMagneticPauli (one)
open LQG.Geometry.PhysicalPauliPermutations (Axis pauli)
open LQG.Geometry.CollectiveFluxBrackets (flux)
open LQG.Geometry.OrientedShapeCommutator (dot4 piece)
open LQG.Geometry.MixedLegMagneticCasimir (C)
open LQG.Geometry.NamedMixedSquare (Q)
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast
theorem mixed (i:R) (ii:i*i= -1) (l:List A) (nd:l.Nodup) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat):
 pairs l (fun a b=>Q i a b (Q i a b f) p q s)=factor p q*((l.length:R)*((l.length:R)+2)-factor p q)*f p q s:=by
 rw [←physical i ii l f g s p q];apply LQG.Geometry.CyclicTangentVolume.pairs_order l (r:=fun a b=>a≠b) nd
 intro a _ b _ ab;exact LQG.Geometry.NamedMixedSquare.twice i ii f s ab p q
theorem totalHalf (i:R) (l:List A) (f:State A R) (k:Axis) (p q:Nat):
 flux i l k (f p q)=fun s=>su l (fun a=>little i a k f) p q s:=by
 funext s;induction l with
 | nil=>rfl
 | cons a l ih=>change one i a k (f p q) s+flux i l k (f p q) s=one i a k (f p q) s+su l (fun b=>little i b k f) p q s;rw [ih]
theorem pairedClosure (i:R) (l:List A) (f:State A R) (g:Gauss i l f) (k:Axis) (a:A) (s:Config A) (p q:Nat):
 piece i [a] l k (f p q) s= -h i k (little i a k f) p q s:=by
 unfold piece;rw [LQG.Geometry.MagneticHalfLocalVolume.singleton,totalHalf,g k]
 have e:=read_arm i a s (s a) k f p q
 rw [own] at e;rw [e]
 simp only [one,form,h]
 let z:=bo i k (pack f s a (LQG.Geometry.FluxCommutatorKernel.next k (s a))) p q
 let v:=LQG.Geometry.FluxCommutatorKernel.phase i k (s a)
 change v*(-z)= -(v*z);grind
theorem halfPair (i:R) (ii:i*i= -1) (l:List A) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat):
 2*pairs l (D i (f p q) s)=(factor p q-3*(l.length:R))*f p q s:=by
 let d:=D i (f p q) s
 have rows (a:A):S l (d a)= -pair i a f p q s:=by
   rw [show S l (d a)=dot4 i [a] l (f p q) s from LQG.Geometry.HalfGaussPairTrace.row i l a (f p q) s]
   simp only [dot4,pairedClosure i l f g,pair];grind
 have H:=symmetricRows l d (LQG.Geometry.HalfGaussPairTrace.sym i _ s)
 have E:=same l _ _ (fun a _=>rows a)
 rw [neg] at E;change S l (fun a=>S l (d a))= -su l (fun a=>pair i a f) p q s at E
 rw [sum_pair i ii l f g] at E
 have z:=same l (fun a=>d a a) (fun _=>3*f p q s) (fun x _=>LQG.Geometry.HalfGaussPairTrace.diag i ii (f p q) s x)
 rw [constant] at z;rw [E,z] at H;simp only [cas,C] at H;change 2*pairs l d=_;unfold factor;grind
theorem halves (i:R) (ii:i*i= -1) (l:List A) (nd:l.Nodup) (f:State A R) (g:Gauss i l f) (s:Config A) (p q:Nat):
 triples l (square8 i (f p q) s)=((l.length:R)-2)*((l.length:R)*((l.length:R)+2)-factor p q)*f p q s:=by
 let d:=D i (f p q) s;let v:=f p q s;let z:=fun a b c=>d a b+d a c+d b c
 have A:=LQG.Geometry.CyclicTangentVolume.triples_order l (r:=fun a b=>a≠b) nd (square8 i (f p q) s)
   (fun a b c=>6*v+(-2)*z a b c) (fun a _ b _ c _ ab bc ac=>by
      have e:=LQG.Geometry.MagneticHalfLocalVolume.square i ii ab ac bc (f p q) s
      simp only [square8,d,z,v,D];grind)
 have B:=triple_sum l (fun _ _ _=>6*v) (fun a b c=>(-2)*z a b c)
 rw [triple_scale l (-2) z] at B
 have Dd:=triplePairs l d;change triples l z=((l.length:R)-2)*pairs l d at Dd
 have E:=halfPair i ii l f g s p q
 change 2*pairs l d=(factor p q-3*(l.length:R))*v at E
 have F:=triple_scale l 6 (fun _ _ _=>v);have H:=tripleCount l v
 change triples l (square8 i (f p q) s)=((l.length:R)-2)*((l.length:R)*((l.length:R)+2)-factor p q)*v
 grind
#print axioms mixed
#print axioms halves
end LQG.Geometry.MixedGaussVolumeRegister
