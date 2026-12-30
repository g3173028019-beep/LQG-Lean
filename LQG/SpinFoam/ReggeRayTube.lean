import LQG.SpinFoam.PhysicalHessianPath
import LQG.SpinFoam.TwoChartFrameRotation

/-! Uniform angular localization where the group integral remains: use the
adapted coordinate z=(1,v). Outside any prescribed positive radius t,
z has a representative (u,1), |u|≤1/t (including the missing point at
infinity). At the physical front frame the normalized overlap on this
disk is |u|²/(1+|u|²)<1. A compact tube keeps it strictly below one
for every nearby front frame, independent of the opposite frame. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix Set GroupHessian Laplace MeasureTheory LightlikePort Metric
noncomputable section
def adaptedSouth(P:Frame)(u:ℂ):Spinor:=transport P⁻¹ (u,1)
def frontValue(P:Frame)(ξ:Spinor)(X:Frame)(u:ℂ):ℝ:=projection (transport X (adaptedSouth P u)) ξ
theorem south_ne(P:Frame)(u:ℂ):adaptedSouth P u≠(0,0):=transport_ne_zero _ (fun eq=>one_ne_zero (congrArg Prod.snd eq))
theorem front_cont(P:Frame)(ξ:Spinor):Continuous (fun a:Frame × ℂ=>frontValue P ξ a.1 a.2):=by
  have entry(i j:Fin 2):Continuous (fun a:Frame × ℂ=>a.1.val i j):=((show Continuous (fun x:Frame=>x.val) from continuous_subtypeVal).matrix_elem i j).comp continuous_fst
  have h:Continuous (fun a:Frame × ℂ=>transport a.1 (adaptedSouth P a.2)):=by
    unfold transport adaptedSouth transport;fun_prop (disch:=apply entry)
  have N:Continuous (fun w:Spinor=>normSq (herm w ξ)):=by unfold herm;fun_prop
  have D:Continuous sizeSq:=by unfold sizeSq;fun_prop
  exact (N.comp h).div (D.comp h) (fun q=>(sizeSq_pos (transport_ne_zero _ (south_ne _ _))).ne')
theorem center_front(F:Frame)(ξ:Spinor)(unit:sizeSq ξ=1)(u:ℂ):
    frontValue (F*unitAxes ξ unit) ξ F u=normSq u/(normSq u+1):=by
  simp only [frontValue,projection,adaptedSouth,←transport_mul_frame]
  rw [show (F*unitAxes ξ unit)⁻¹*F=(unitAxes ξ unit)⁻¹ by group]
  rw [inverse_axes_size,source_herm];simp [sizeSq,herm,north]
attribute [local irreducible] frontValue unitAxes
set_option maxHeartbeats 450000 in
theorem front_tube(F:Frame)(ξ:Spinor)(unit:sizeSq ξ=1)(B:ℝ)(bp:0 ≤ B):
    ∃c:ℝ,0<c ∧ c<1 ∧ ∃U:Set Frame,IsOpen U ∧ F∈U ∧ ∀X∈U,∀u∈closedBall (0:ℂ) B,frontValue (F*unitAxes ξ unit) ξ X u ≤ c:=by
  let P:=F*unitAxes ξ unit
  let S:=closedBall (0:ℂ) B
  have compact:IsCompact S:=isCompact_closedBall _ _
  have ne:S.Nonempty:=⟨0,mem_closedBall_self bp⟩
  have co:Continuous (fun u:ℂ=>frontValue P ξ F u):=(front_cont P ξ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,top⟩:=compact.exists_isMaxOn ne co.continuousOn
  let v:=frontValue P ξ F a
  have vl:v<1:=by change frontValue (F*unitAxes ξ unit) ξ F a<1;rw [center_front];apply (div_lt_one (add_pos_of_nonneg_of_pos (normSq_nonneg _) zero_lt_one)).mpr;linarith
  have vp:0 ≤ v:=by exact_mod_cast (show 0 ≤ frontValue P ξ F a by unfold frontValue;apply projection_nonneg) 
  let c:=(1+v)/2
  have oc:IsOpen {x:Frame × ℂ|frontValue P ξ x.1 x.2 < c}:=isOpen_lt (front_cont P ξ) continuous_const
  have sub:({F}:Set Frame) ×ˢ S ⊆ {x:Frame × ℂ|frontValue P ξ x.1 x.2 < c}:=by
    rintro ⟨X,u⟩ ⟨hx,hu⟩;have hXF:X=F:=hx;subst X
    exact (top hu).trans_lt (by change v<c;dsimp only [c];linarith)
  obtain ⟨U,V,uo,_,fu,sv,pr⟩:=generalized_tube_lemma isCompact_singleton compact oc sub
  exact ⟨c,by dsimp [c];linarith,by dsimp [c];linarith,U,uo,fu (mem_singleton _),fun X x u y=>(show frontValue P ξ X u<c from pr (a:=(X,u)) ⟨x,sv y⟩).le⟩
theorem front_gives_kernel(a b ξ η:Spinor)(nz:b≠(0,0))(hη:sizeSq η=1){c:ℝ}(cl:c≤1)(h:projection a ξ≤c)(n:ℕ)(p:ℝ):
    ‖coherentKernel (n+1) p a b ξ η‖ ≤ Real.sqrt c:=by
  have W:wedgeRatio a b ξ η ≤ c:=(mul_le_of_le_one_right (projection_nonneg a ξ) (projection_le_one nz ((sizeSq_antipode _).trans hη))).trans h
  have W0:0 ≤ wedgeRatio a b ξ η:=mul_nonneg (projection_nonneg ..) (projection_nonneg ..)
  rw [←Real.sqrt_sq (norm_nonneg _),←normSq_eq_norm_sq,coherentKernel_normSq]
  apply Real.sqrt_le_sqrt
  rw [pow_succ];exact (mul_le_of_le_one_left W0 (pow_le_one₀ W0 (W.trans cl))).trans W
set_option maxHeartbeats 330000 in
theorem ray_tube_kernel(F:Frame){ξ η:Spinor}(hξ:sizeSq ξ=1)(hη:sizeSq η=1){t:ℝ}(pt:0<t):
    ∃r:ℝ,0<r ∧ r<1 ∧ ∃U:Set Frame,IsOpen U ∧ F∈U ∧ ∀X∈U,∀Y:Frame,∀v:ℂ,t ≤ ‖v‖→∀n:ℕ,∀p:ℝ,
    ‖field (n+1) p X Y ξ η (transport (F*unitAxes ξ hξ)⁻¹ (chart v))‖ ≤ r:=by
  obtain ⟨c,cp,cl,U,uo,fu,H⟩:=front_tube F ξ hξ t⁻¹ (inv_nonneg.mpr pt.le)
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr cp,(Real.sqrt_lt' zero_lt_one).mpr (by simpa using cl),U,uo,fu,?_⟩
  intro X xu Y v large n p
  let P:=F*unitAxes ξ hξ
  let u:=v⁻¹
  have vn:v≠0:=norm_ne_zero_iff.mp (pt.trans_le large).ne'
  have small:u∈closedBall (0:ℂ) t⁻¹:=by rw [mem_closedBall,dist_zero_right,norm_inv];exact inv_anti₀ pt large
  have scalev:chart v=scale v (u,1):=by apply Prod.ext <;>simp [chart,scale,u,vn]
  rw [scalev,transport_scale,field_scale _ _ _ _ _ _ _ vn]
  have XX:=H X xu u small;unfold frontValue at XX
  exact front_gives_kernel (transport X (adaptedSouth P u)) (transport Y (adaptedSouth P u)) ξ η (transport_ne_zero _ (south_ne P u)) hη cl.le XX n p
#print axioms ray_tube_kernel
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
