import LQG.Kinematics.PolymerTetrahedralScalarCell
import LQG.Kinematics.PolymerTetrahedralGraspVolume
/-! Derive the measured cell from the positive square of the actual
nodal operators Σ_i σ_i^a U_i, with the true opposite flux/shift
order in the adjoint. No independently assigned pair matrix. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
open Lean.Grind Matter Matter.Detours.Rig Window.Weyl
variable {K C X:Type} [CommRing K] [CommRing C] [DecidableEq X]
def leg (s:Scalars C)(i:Vertex)(k:Axis)(f:Ket C)(a b c d:Bool):C:=
 match i with
 | .a=>pauli s k (fun z=>f z b c d) a | .b=>pauli s k (fun z=>f a z c d) b
 | .c=>pauli s k (fun z=>f a b z d) c | .d=>pauli s k (fun z=>f a b c z) d
def contracted (s:Scalars C)(i j:Vertex)(f:Ket C)(a b c d:Bool):C:=
 leg s i .x (leg s j .x f) a b c d + leg s i .y (leg s j .y f) a b c d +
 leg s i .z (leg s j .z f) a b c d
def times (z:C)(f:Ket C)(a b c d:Bool):C:=z*f a b c d
theorem diagCasimir (s:Scalars C)(v:Vertex)(f:Ket C):contracted s v v f=times 3 f:=by
 funext a b c d;cases v with
 | a=>exact single_square s (fun x=>f x b c d) a
 | b=>exact single_square s (fun x=>f a x c d) b
 | c=>exact single_square s (fun x=>f a b x d) c
 | d=>exact single_square s (fun x=>f a b c x) d
theorem offCasimir (s:Scalars C)(i:Dir)(f:Ket C):contracted s (src i) (dst i) f=mixed i.1 f:=by
 funext a b c d;obtain ⟨e,t⟩:=i;have ii:=s.isq
 cases e <;> cases t <;> cases a <;> cases b <;> cases c <;> cases d <;>
 dsimp [src,dst,ends,contracted,leg,pauli,sx,sy,sz,signB,mixed,perm] <;> grind
variable (p:Vertex→X)(inj:∀i j,p i=p j→i=j)(m:Motion X→Prop)
def rawShift (t:K)(o:Basis (marks p) m K)(i j:Vertex):Basis (marks p) m K:=
 localU (marks p) m (p i) (member p i) (-t) (localU (marks p) m (p j) (member p j) t o)
theorem emptyShift (t:K)(o:Basis (marks p) m K)(v:Vertex):rawShift p m t o v v=o:=by
 unfold rawShift;rw [local_comp,show -t+t=0 from by grind,local_zero]
theorem physicalShift (t:K)(o:Basis (marks p) m K)(k:Dir):
 rawShift p m t o (src k) (dst k)=sample p inj m t o (some k):=by
 unfold rawShift;rw [local_comm];rfl
theorem scalars (s:Scalars C)(q r:C)(f g:Ket C):
 magInner s (times q f) (times r g)=s.bar q*r*magInner s f g:=by
 dsimp [magInner,sumb,times];simp only [s.mul];grind
theorem bar12 (s:Scalars C):s.bar (12:C)=12:=by
 have h:(12:C)=(1+1+1+1)+(1+1+1+1)+(1+1+1+1):=by grind
 rw [h];simp only [s.add,s.one]
/-- The actual initial charge ket sees only the central coefficient,
although the state leaving that ket contains twelve other graph labels. -/
theorem central_overlap [DecidableEq (Basis (marks p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (marks p) m K)(g d f:Ket C):
 amplitude (metric s) [(o,g)] (packetCell p inj m t o d f)=magInner s g d:=by
 classical
 unfold amplitude packetCell;dsimp only [fold];rw [mapped]
 have id (j:Option Dir):o=sample p inj m t o j ↔ (none:Option Dir)=j:=
   tag_exact p inj m t nz sg o none j
 rw [congr_fold labels _ (fun j=>if (none:Option Dir)=j then magInner s g (atIndex d f j) else 0)
  (by intro j _;simp only [id,metric])]
 rw [one_site labels labels_exact none _];simp [labels,atIndex];grind
theorem squared_norm [DecidableEq (Basis (marks p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (marks p) m K)(f:Ket C)(hg:Gauss f):
 let q:=packetCell p inj m t o (times 12 f) f
 amplitude (metric s) q q=204*magInner s f f:=by
 change amplitude _ _ _=_;rw [response p inj m s t nz sg o _ f hg,scalars,bar12];grind
#print axioms diagCasimir
#print axioms offCasimir
#print axioms physicalShift
#print axioms central_overlap
#print axioms squared_norm
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
