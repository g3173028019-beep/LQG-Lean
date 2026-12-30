import LQG.Kinematics.PolymerNeighborEntanglementWitness
/-! A finite unitary realization of each flux coefficient used by an
ancilla/charge detector. These are actual Pauli-leg permutations on the
Gauss states (unitary for their *measured* magnetic inner product). -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
open Lean.Grind Matter
variable {C:Type} [CommRing C]
def transChannels (u v:C):Edge→C×C
 | .ab | .cd=>(-u+-v,v)
 | .ac | .bd=>(u,-u+-v)
 | .ad | .bc=>(v,u)
theorem local_perm (e:Edge)(u v:C):perm e (ket u v)=ket (transChannels u v e).1 (transChannels u v e).2:=by
 funext a b c d;cases e <;> cases a <;> cases b <;> cases c <;> cases d <;>
 dsimp [perm,ket,A,B,epsB,transChannels] <;> grind
def exchL (e:Edge)(q:Q C):Q C:=
 ⟨(transChannels q.aa q.ba e).1,(transChannels q.ab q.bb e).1,
 (transChannels q.aa q.ba e).2,(transChannels q.ab q.bb e).2⟩
def exch (side:Bool)(e:Edge)(q:Q C):Q C:=
 if side then transQ (exchL e (transQ q)) else exchL e q
def mixAct (side:Bool)(e:Edge)(q:Q C):Q C:=if side then rAct e q else lAct e q
theorem mag_left (e:Edge)(q:Q C)(i j k l a b c d:Bool):
 perm e (fun x y z w=>pairKet q x y z w a b c d) i j k l=pairKet (exch false e q) i j k l a b c d:=by
 change perm e (ket _ _) i j k l=_;rw [local_perm];cases e <;> dsimp [exch,exchL,transChannels,pairKet,ket] <;> grind
theorem mag_right (e:Edge)(q:Q C)(i j k l a b c d:Bool):
 perm e (pairKet q i j k l) a b c d=pairKet (exch true e q) i j k l a b c d:=by
 have p:pairKet q i j k l=fun x y z w=>pairKet (transQ q) x y z w i j k l:=by
   funext x y z w;exact transpose_pair q i j k l x y z w
 rw [p,mag_left,transpose_pair (exch false e (transQ q))];rfl
theorem involution (b:Bool)(e:Edge)(q:Q C):exch b e (exch b e q)=q:=by
 cases b <;> cases e <;> apply Q.ext <;> dsimp [exch,exchL,transChannels,transQ] <;> grind
theorem leg_unitary (s:Scalars C)(side:Bool)(e:Edge)(q r:Q C):
 pairInner s (exch side e q) (exch side e r)=pairInner s q r:=by
 cases side <;> cases e <;> dsimp [exch,exchL,transChannels,transQ,pairInner,inner1] <;> (try simp only [s.add,s.neg]) <;> grind
theorem triplet (b:Bool)(e:Edge)(q:Q C):
 plusQ (exch b e q) (plusQ (exch b e q) (timesQ (-1) q))=mixAct b e q:=by
 cases b <;> cases e <;> apply Q.ext <;> dsimp [exch,exchL,timesQ,plusQ,transQ,transChannels,mixAct,lAct,rAct,channels] <;> grind
#print axioms mag_left
#print axioms mag_right
#print axioms leg_unitary
#print axioms triplet
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor
