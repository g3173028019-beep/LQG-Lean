import LQG.Kinematics.AnalyticMeshSpinCentralizers
/-! Determine the little group directly from measured Wilson numbers.
Traces of single and double physical loops already discriminate the
central, U(1) and irreducible strata. Orientation-sensitive triple data
is needed for orbit reconstruction, not for this discrimination. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
universe u v
variable {R:Type u} [Lean.Grind.CommRing R] [Euclidean R] {I:Type v}
def axialDiscriminant (x:R):R:=4-x*x
def pairDiscriminant (x y z:R):R:=4-x*x-y*y-z*z+x*y*z
theorem axial_measured (p:Spin R):axialDiscriminant p.val.tr=4*p.val.v.dot p.val.v:=by
 have h:=p.property;dsimp [axialDiscriminant,Q.norm,Q.tr] at *;grind
theorem pair_measured (p q:Spin R):
 pairDiscriminant p.val.tr q.val.tr (p.val.prod q.val).tr=4*(p.val.v.cross q.val.v).dot (p.val.v.cross q.val.v):=by
 rw [Q.pair,V.cross_gram,V.dot_comm q.val.v p.val.v]
 have h:=p.property;have k:=q.property;dsimp [pairDiscriminant,Q.norm,Q.tr] at *;grind
private theorem cancel4 (d:∀a b:R,2*a=2*b→a=b){a:R}(h:4*a=0):a=0:=by
 apply d;apply d;grind
theorem central_read (d:∀a b:R,2*a=2*b→a=b)(p:Spin R):
 axialDiscriminant p.val.tr=0 ↔ p.val.v=V.zero:=by
 rw [axial_measured];constructor
 · intro h;exact V.norm_null _ (cancel4 d h)
 · intro h;rw [h,V.dot_zero];grind
theorem pair_read (d:∀a b:R,2*a=2*b→a=b)(p q:Spin R):
 pairDiscriminant p.val.tr q.val.tr (p.val.prod q.val).tr=0 ↔ p*q=q*p:=by
 rw [pair_measured,commutes d];constructor
 · intro h;exact V.norm_null _ (cancel4 d h)
 · intro h;rw [h,V.dot_zero];grind
inductive Stratum (R:Type u) where | all | circle (axis:V R) | center
def model (s:Stratum R)(g:Spin R):Prop:=match s with
 | .all=>True
 | .circle n=>side n g
 | .center=>g.val.v=V.zero
attribute [local instance] Classical.propDecidable
/-- The branch decision uses trace discriminants only. Its axis is
taken from an actual noncentral loop on the abelian branch, avoiding an
arbitrary eigenbasis for a singular field configuration. -/
theorem read_strata (d:∀a b:R,2*a=2*b→a=b)(B:I→Spin R):
 ( (∀i,axialDiscriminant (B i).val.tr=0) ∧ ∀g:Spin R,holds B g ) ∨
 ( (∃i,axialDiscriminant (B i).val.tr≠0) ∧
   (∀i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr=0) ∧
   ∃a:V R,unitAxis a ∧ (∀i,side a (B i)) ∧ (∀g:Spin R,holds B g ↔ side a g)) ∨
 ( (∃i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr≠0) ∧
   ∀g:Spin R,holds B g ↔ g.val.v=V.zero):=by
 by_cases cz:∀i,axialDiscriminant (B i).val.tr=0
 · exact .inl ⟨cz,center_bank d B (fun i=>(central_read d _).1 (cz i))⟩
 · by_cases ab:∀i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr=0
   · have ex:∃i,axialDiscriminant (B i).val.tr≠0:=Classical.byContradiction (fun h=>cz (fun i=>Classical.byContradiction (fun bad=>h ⟨i,bad⟩)))
     obtain ⟨i,non⟩:=ex
     exact .inr (.inl ⟨⟨i,non⟩,ab,axis_bank d B (fun i j=>(pair_read d _ _).1 (ab i j)) i (fun z=>non ((central_read d _).2 z))⟩)
   · have ex:∃i j,pairDiscriminant (B i).val.tr (B j).val.tr ((B i).val.prod (B j).val).tr≠0:=
       Classical.byContradiction (fun h=>ab (fun i j=>Classical.byContradiction (fun bad=>h ⟨i,j,bad⟩)))
     obtain ⟨i,j,nc⟩:=ex
     exact .inr (.inr ⟨⟨i,j,nc⟩,irreducible_bank d B i j (fun z=>nc ((pair_read d _ _).2 z))⟩)
#print axioms pair_read
#print axioms read_strata
end LQG.Kinematics.PetalOrientation.Spin.Central
