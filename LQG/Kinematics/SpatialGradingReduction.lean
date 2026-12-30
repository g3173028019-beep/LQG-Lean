import LQG.Kinematics.MovingCutSpinNetworkFibers
import LQG.Kinematics.WilsonMovingCutRigging
/-! General stabilizer normalization for the actual moving-cut group acting
on a closed support grading in the Gauss Hilbert space. The little-group
projection is made only once at each orbit representative and transported
back. There is no amenability or finiteness hypothesis. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Graded
open PL Set Filter MeasureTheory TraceSpace
open scoped InnerProductSpace DirectSum
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
structure System where
  space:Shape→Submodule ℂ V
  closed:∀s,IsClosed (space s:Set V)
  ortho:∀{s t:Shape},s≠t→∀{x y:V},x∈space s→y∈space t→inner ℂ x y=0
  moves:∀(F:G) {s:Shape} {x:V},x∈space s→TraceSpace.U F x∈space (F•s)
def networks:System:=⟨Network.fibre,fun _=>Submodule.isClosed_topologicalClosure _,Network.perpendicular,Network.covariant⟩
namespace System
variable (D:System)
def invariant (o:Orbit):Submodule ℂ V where
  carrier:={x|x∈D.space (rep o) ∧ ∀A:Little (rep o),TraceSpace.U A.val x=x}
  zero_mem':=⟨(D.space _).zero_mem,fun _=>map_zero _⟩
  add_mem' {x y} p q:=⟨(D.space _).add_mem p.1 q.1,fun A=>by rw [map_add,p.2,q.2]⟩
  smul_mem' c x p:=⟨(D.space _).smul_mem _ p.1,fun A=>by rw [map_smul,p.2]⟩
theorem closed_fixed (o:Orbit):IsClosed (D.invariant o:Set V):=by
  have eq:(D.invariant o:Set V)=(D.space (rep o):Set V)∩⋂A:Little (rep o),{x:V|TraceSpace.U A.val x=x}:=by ext;simp only [mem_inter_iff,mem_iInter,mem_setOf_eq];rfl
  rw [eq];exact (D.closed _).inter (isClosed_iInter (fun A=>isClosed_eq (TraceSpace.U A.val).continuous continuous_id))
local instance : CompleteSpace V:=SpinChart.fixed_closed.completeSpace_coe
instance (o:Orbit):CompleteSpace (D.invariant o):=(D.closed_fixed o).completeSpace_coe
def projector (o:Orbit):V→L[ℂ] D.invariant o:=(D.invariant o).orthogonalProjectionOnto
theorem ignores (o:Orbit) (F:Little (rep o)) (x:V):D.projector o (TraceSpace.U F.val x)=D.projector o x:=by
  apply ext_inner_left ℂ;intro w
  rw [projector,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simpa only [w.property.2 F] using (TraceSpace.U F.val).inner_map_map w.val x
theorem independent {s:Shape} (o:Orbit) (F K:G) (f:F•s=rep o) (k:K•s=rep o) (x:V):D.projector o (TraceSpace.U F x)=D.projector o (TraceSpace.U K x):=by
  let a:Little (rep o):=⟨F*K⁻¹,by change (F*K⁻¹)•rep o=rep o;rw [mul_smul,←k,inv_smul_smul,k];exact f⟩
  have e:TraceSpace.U a.val (TraceSpace.U K x)=TraceSpace.U F x:=by rw [TraceSpace.U_mul];change TraceSpace.U ((F*K⁻¹)*K) x=TraceSpace.U F x;rw [inv_mul_cancel_right]
  rw [←e,D.ignores]
abbrev Reduced:=lp (fun o:Orbit=>D.invariant o) 2
def emit (s:Shape):V→ₗ[ℂ] D.Reduced:=(lp.singleContinuousLinearMap ℂ (fun o:Orbit=>D.invariant o) 2 (cls s)).toLinearMap.comp
  ((D.projector (cls s)).toLinearMap.comp (TraceSpace.U (send s)).toLinearMap)
theorem at_orbit (s:Shape) (x:V) (o:Orbit) (F:G) (e:F•s=rep o):(D.emit s x) o=D.projector o (TraceSpace.U F x):=by
  have t:cls s=o:=((match_iff _ _).mpr ⟨F,e⟩).symm.trans (cls_rep o)
  subst o;change lp.single (E:=fun t:Orbit=>D.invariant t) 2 (cls s) _ (cls s)=_
  rw [lp.single_apply_self];exact D.independent _ _ _ (sends s) e x
theorem elsewhere (s:Shape) (x:V) {o:Orbit} (e:o≠cls s):(D.emit s x) o=0:=lp.single_apply_ne _ _ _ e
theorem equivariant (F:G) (s:Shape) (x:V):D.emit (F•s) (TraceSpace.U F x)=D.emit s x:=by
  have eq:cls (F•s)=cls s:=(match_iff _ _).mpr ⟨F,rfl⟩
  apply lp.ext;funext o;by_cases e:o=cls s
  · subst o
    have a:(send s*F⁻¹)•(F•s)=rep (cls s):=by rw [mul_smul,inv_smul_smul,sends]
    rw [D.at_orbit _ _ _ _ a,D.at_orbit _ _ _ _ (sends s),TraceSpace.U_mul,inv_mul_cancel_right]
  · rw [D.elsewhere _ _ (by rwa [eq]),D.elsewhere _ _ e]
def back (s:Shape) (x:V):V:=TraceSpace.U (send s)⁻¹ (D.projector (cls s) (TraceSpace.U (send s) x)).val
theorem back_in (s:Shape) (x:V):D.back s x∈D.space s:=by
  have q:=D.moves (send s)⁻¹ (D.projector (cls s) (TraceSpace.U (send s) x)).property.1
  rwa [←sends s,inv_smul_smul] at q
theorem same_placement (s:Shape) (x y:V):inner ℂ (D.emit s x) (D.emit s y)=inner ℂ (D.back s x) y:=by
  change inner ℂ (lp.single (E:=fun t:Orbit=>D.invariant t) 2 (cls s) (D.projector _ (TraceSpace.U _ x))) (lp.single 2 (cls s) (D.projector _ (TraceSpace.U _ y)))=_
  rw [lp.inner_single_left,lp.single_apply_self]
  calc _=inner ℂ (D.projector (cls s) (TraceSpace.U (send s) x)).val (TraceSpace.U (send s) y):=(D.invariant _).inner_orthogonalProjectionOnto_eq_of_mem_left _ _
       _=_:=by have h:=(TraceSpace.U (send s)⁻¹).inner_map_map (D.projector (cls s) (TraceSpace.U (send s) x)).val (TraceSpace.U (send s) y)
               rw [TraceSpace.U_mul,inv_mul_cancel,TraceSpace.U_one] at h;exact h.symm
theorem matched (F:G) {s t:Shape} (e:F•s=t) (x y:V):inner ℂ (D.emit s x) (D.emit t y)=inner ℂ (TraceSpace.U F (D.back s x)) y:=by
  subst t;have eq:=D.equivariant F s (TraceSpace.U F⁻¹ y);rw [TraceSpace.U_mul,mul_inv_cancel,TraceSpace.U_one] at eq
  rw [eq,D.same_placement];have h:=(TraceSpace.U F).inner_map_map (D.back s x) (TraceSpace.U F⁻¹ y)
  rw [TraceSpace.U_mul,mul_inv_cancel,TraceSpace.U_one] at h;exact h.symm
#print axioms independent
#print axioms equivariant
#print axioms matched
end System
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Graded
