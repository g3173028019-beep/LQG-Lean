import LQG.Kinematics.ClosedTraceWilsonFibers
/-! The residual projection always exists for the actual ambient
stabilizer of a closed Wilson trace, not only for a chosen finite
symmetry list. It is natural between physically translated fibers. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
open PL Set Filter MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
abbrev Little (m:Shape):=MulAction.stabilizer G m
def stationary (m:Shape):Submodule ℂ V where
  carrier:={x|x∈fiber m ∧ ∀A:Little m,U A.val x=x}
  zero_mem':=⟨(fiber m).zero_mem,fun _=>map_zero _⟩
  add_mem' {x y} p q:=⟨(fiber m).add_mem p.1 q.1,fun A=>by rw [map_add,p.2,q.2]⟩
  smul_mem' c x p:=⟨(fiber m).smul_mem c p.1,fun A=>by rw [map_smul,p.2]⟩
theorem stationary_closed (m:Shape):IsClosed (stationary m:Set V):=by
  have eq:(stationary m:Set V)=(fiber m:Set V) ∩ ⋂A:Little m,{x:V|U A.val x=x}:=by ext x;simp only [mem_inter_iff,mem_iInter,mem_setOf_eq];rfl
  rw [eq];exact (Submodule.isClosed_topologicalClosure _).inter (isClosed_iInter (fun A=>isClosed_eq (U A.val).continuous continuous_id))
local instance : CompleteSpace V:=SpinChart.fixed_closed.completeSpace_coe
instance (m:Shape):CompleteSpace (stationary m):=(stationary_closed m).completeSpace_coe
def project (m:Shape):V→L[ℂ]stationary m:=(stationary m).orthogonalProjectionOnto
theorem ignores_stabilizer (m:Shape) (F:Little m) (x:V):project m (U F.val x)=project m x:=by
  apply ext_inner_left ℂ;intro w
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simpa only [(w.property.2 F)] using (U F.val).inner_map_map w.val x
theorem representative_free {n m:Shape} (F K:G) (f:F•n=m) (k:K•n=m) (u:V):project m (U F u)=project m (U K u):=by
  let A:Little m:=⟨F*K⁻¹,by change (F*K⁻¹)•m=m;rw [mul_smul,←k,inv_smul_smul,k];exact f⟩
  have e:U A.val (U K u)=U F u:=by rw [U_mul];change U ((F*K⁻¹)*K) u=U F u;rw [inv_mul_cancel_right]
  rw [←e,ignores_stabilizer]
theorem moving_stationary (F:G) (m:Shape) (u:stationary m):U F u.val∈stationary (F•m):=by
  refine ⟨moves F u.property.1,?_⟩;intro A
  let B:Little m:=⟨F⁻¹*A.val*F,by change (F⁻¹*A.val*F)•m=m;rw [mul_smul,mul_smul,show A.val•(F•m)=F•m from A.property,inv_smul_smul]⟩
  have e:U A.val (U F u.val)=U F (U B.val u.val):=by rw [U_mul,U_mul];apply congrArg (fun x:G=>U x u.val);change A.val*F=F*(F⁻¹*A.val*F);group
  rw [e,u.property.2 B]
theorem projection_moves (F:G) (m:Shape) (u:V):(project (F•m) (U F u)).val=U F (project m u).val:=by
  let w:stationary (F•m):=⟨_,moving_stationary F m (project m u)⟩
  have eq:project (F•m) (U F u)=w:=by
    apply ext_inner_left ℂ;intro q
    let z:stationary m:=⟨U F⁻¹ q.val,by have hz:=moving_stationary F⁻¹ (F•m) q;rwa [inv_smul_smul] at hz⟩
    have back:U F z.val=q.val:=by change U F (U F⁻¹ q.val)=q.val;rw [U_mul,mul_inv_cancel,U_one]
    have pairing (x:V):inner ℂ q.val (U F x)=inner ℂ z.val x:=by rw [←back];exact (U F).inner_map_map _ _
    rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ q.val (U F u)=inner ℂ q.val (U F (project m u).val)
    rw [pairing,pairing];exact ((stationary m).inner_orthogonalProjectionOnto_eq_of_mem_left z u).symm
  exact congrArg Subtype.val eq
#print axioms ignores_stabilizer
#print axioms representative_free
#print axioms projection_moves
end LQG.Kinematics.Graph.Curved.Atlas.Cut.TraceSpace
