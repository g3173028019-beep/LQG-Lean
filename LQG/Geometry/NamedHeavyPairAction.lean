import LQG.Geometry.NamedHeavyGaussWard
import LQG.Geometry.FluxCommutatorKernel
/-! Intertwine the arbitrary spectator magnetic placement of the half
leg with the explicit two-component Schwinger pair dot. -/
namespace LQG.Geometry.NamedHeavyPairAction
open Lean.Grind Std LQG.Geometry.NamedHeavyGaussWard LQG.Geometry.MixedLegMagneticCasimir
open LQG.Geometry.LabeledPauliEdges (Config)
open LQG.Geometry.NamedMagneticPauli (one put)
open LQG.Geometry.PhysicalPauliPermutations (Axis pauli)
open LQG.Geometry.FluxCommutatorKernel (phase next put_same)
open LQG.Geometry.HalfHeavyPairOperator (T)
open LQG.Geometry.MixedTripleMagneticCube (sc)
variable {A R:Type} [DecidableEq A] [CommRing R]
theorem own (s:Config A) (a:A):put s a (s a)=s:=by funext j;unfold put;split <;> grind
theorem form (i:R) (k:Axis) (f:Bool→R) (b:Bool):pauli i k f b=phase i k b*f (next k b):=by
 cases k <;> cases b <;> simp only [pauli,phase,next,Bool.not_true,Bool.not_false];all_goals grind
def pack (f:State A R) (s:Config A) (a:A) (b:Bool):Wave R:=fun n m=>f n m (put s a b)
theorem move (i:R) (k k':Axis) (f:Nat→Nat→Bool→R) (b:Bool) (p q:Nat):
 bo i k (fun n m=>pauli i k' (f n m) b) p q=pauli i k' (fun u=>bo i k (fun n m=>f n m u) p q) b:=by
 let g:=fun n m=>f n m (next k' b)
 have E:(fun n m=>pauli i k' (f n m) b)=sc (phase i k' b) g:=by funext n m;exact form _ _ _ _
 rw [E,bo_sc,form];rfl
theorem read_arm (i:R) (a:A) (s:Config A) (b:Bool) (k:Axis) (f:State A R) (p q:Nat):
 h i k (little i a k f) p q (put s a b)=pauli i k (fun u=>bo i k (pack f s a u) p q) b:=by
 have e:∀n m,little i a k f n m (put s a b)=pauli i k (fun u=>f n m (put s a u)) b:=by
   intro n m;simp only [little,one,put_same];simp [put]
 change bo i k _ p q=_;simp only [e];exact move i k k (fun n m u=>f n m (put s a u)) b p q
theorem at_slot (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) (a:A):
 pack (pair i a f) s a=T (pack f s a):=by
 funext b p q;change h i .x (little i a .x f) p q (put s a b)+h i .y (little i a .y f) p q (put s a b)+
   h i .z (little i a .z f) p q (put s a b)=_
 simp only [read_arm];exact LQG.Geometry.HalfHeavyPairOperator.from_pauli i ii _ _ _ _
theorem at_s (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) (a:A) (p q:Nat):
 pair i a f p q s=T (pack f s a) (s a) p q:=by
 have e:=congrFun (congrFun (congrFun (at_slot i ii f s a) (s a)) p) q;simpa only [pack,own] using e
theorem square (i:R) (ii:i*i= -1) (f:State A R) (s:Config A) (a:A) (p q:Nat):
 pair i a (pair i a f) p q s+2*pair i a f p q s=cas f p q s:=by
 rw [at_s i ii (pair i a f),at_slot,at_s i ii f,LQG.Geometry.HalfHeavyPairOperator.mag_square]
 simp only [pack,C,cas,own];assumption
theorem tlin (r t:R) (f g:Bool→Wave R):
 T (fun b=>comb r t (f b) (g b))=fun b=>comb r t (T f b) (T g b):=by
 funext b p q;cases b <;> simp only [T,eLin,fLin,Z,comb];all_goals grind
theorem tcas (f:Bool→Wave R):T (fun b=>C (f b))=fun b=>C (T f b):=by
 funext b p q;cases b <;> simp only [T,zC,fC,eC,C];all_goals grind
#print axioms square
end LQG.Geometry.NamedHeavyPairAction
