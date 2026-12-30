import LQG.SpinFoam.GramReggeGeometry
import LQG.SpinFoam.ReggeAngularHaarError
/-! Control of the noncompact exterior for every Gram-regular Lorentzian
boundary, not just the symmetric integral: boundary-dependent
constants are allowed; neither a joint large-spin/shape-uniform limit
nor estimates across the degeneration locus are asserted. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
open Complex Matrix MeasureTheory Finset GroupHessian Set Filter
open scoped Topology
noncomputable section
variable {γ:ℝ}
def loss (S:GramSector γ)(G:Fin 4→Frame):ℝ:=cost (corner S.D) (drawing (first G))
theorem loss_cont(S:GramSector γ):Continuous S.loss:=by
  apply (cont_cost (corner S.D)).comp;apply continuous_pi;intro i
  change Continuous (fun G:Fin 4→Frame=>normalized (first G i.succ))
  simp only [firstFree];exact normalize_cont.comp (continuous_apply i)
theorem mismatch(S:GramSector γ){U:Set (Fin 4→Frame)}(uo:IsOpen U)(su:range S.center⊆U):
    ∃ε:ℝ,0<ε ∧ ∀G∉U,∃e:Face,ε≤columnMis (first G e.1.1) (first G e.1.2) (S.D.front e) (antipode (S.D.back e)):=by
  obtain ⟨d,B,dp,_,far⟩:=physical_gap (all_angles_match S.D S.sat S.stationary.spinor) (compact_axes S.D) S.cover
  let K:=groupbox B ∩ Uᶜ
  have compact:IsCompact K:=(groupbox_compact B).inter_right uo.isClosed_compl
  have inside:∃c:ℝ,0<c ∧ ∀G∈K,c≤S.loss G:=by
    by_cases ne:K.Nonempty
    · obtain ⟨G,hG,best⟩:=compact.exists_isMinOn ne S.loss_cont.continuousOn
      refine ⟨S.loss G,lt_of_le_of_ne (nonneg_cost ..) (fun z=>hG.2 (su (S.only_centers G z.symm))),fun _ h=>best h⟩
    · exact ⟨1,zero_lt_one,fun G h=>False.elim (ne ⟨G,h⟩)⟩
  obtain ⟨c,cp,inside⟩:=inside
  refine ⟨min c d/50,by positivity,?_⟩;intro G out
  have bound:min c d≤S.loss G:=by
    rcases groupbox_or_far B G with box|escape
    · exact (min_le_left ..).trans (inside G ⟨box,out⟩)
    · exact (min_le_right ..).trans (far (first G) escape)
  obtain ⟨e,h⟩:=cost_select _ (first G) (first0 G) (lt_min cp dp) bound
  exact ⟨e,h.le⟩
theorem flat(S:GramSector γ){U:Set (Fin 4→Frame)}(uo:IsOpen U)(su:range S.center⊆U)(p:Face→ℝ)(k:ℕ):
    Tendsto (fun m:ℕ=>(m:ℝ)^k*(∫G in Uᶜ,‖bare4 S.D p m G‖ ∂haar4)) atTop (𝓝 0):=by
  classical
  obtain ⟨ε,ep,select⟩:=S.mismatch uo su
  have single(e:Face):∃C:ℝ,0≤C ∧ ∀X Y:Frame,ε≤columnMis X Y (S.D.front e) (antipode (S.D.back e))→∀m:ℕ,
     ((m+1:ℕ):ℝ)^(k+1)*‖propag (S.D.twoSpin e) (m+1) (p e) X Y (S.D.front e) (S.D.back e)‖ ≤ C*mass2 X Y:=by
    simpa only [Nat.sub_add_cancel (S.pos e)] using face_decay (k+1) (S.D.twoSpin e-1) (p e) (S.D.unitFront e) (S.D.unitBack e) ep
  choose C cp hc using single
  let A:=∑e:Face,C e
  have ap:0≤A:=sum_nonneg (fun e _=>cp e)
  have cl(e:Face):C e≤A:=single_le_sum (fun j _=>cp j) (mem_univ e)
  have point(m:ℕ)(G:Fin 4→Frame)(out:G∈Uᶜ):
       ((m+1:ℕ):ℝ)^(k+1)*‖bare4 S.D p (m+1) G‖≤A*firstEnvelope G:=by
    obtain ⟨e,mis⟩:=select G out
    rw [bare4,norm_prod];apply selected_product _ _ _ A e (fun _=>norm_nonneg _) (fun f=>(mass_pos ..).le) _ _ ap
    · intro f;exact all_envelope _ _ _ _ _ (S.D.unitFront f) (S.D.unitBack f)
    · exact (hc e _ _ mis m).trans (mul_le_mul_of_nonneg_right (cl e) (mass_pos ..).le)
  let V:=∫G,A*firstEnvelope G ∂haar4
  have im:Integrable (fun G=>A*firstEnvelope G) haar4:=(env_haar4 S.D).const_mul A
  have absI(m:ℕ):Integrable (fun G=>‖bare4 S.D p m G‖) haar4:=
     ((env_haar4 S.D).mono' (bare_measurable S.D p m).aestronglyMeasurable (ae_of_all _ (bare_bound S.D p m))).norm
  have H(m:ℕ):((m+1:ℕ):ℝ)^(k+1)*(∫G in Uᶜ,‖bare4 S.D p (m+1) G‖ ∂haar4)≤V:=by
    rw [←integral_const_mul]
    exact (setIntegral_mono_on ((absI _).const_mul _).integrableOn im.integrableOn uo.measurableSet.compl (point m)).trans (setIntegral_le_integral im (ae_of_all _ fun G=>mul_nonneg ap (positive_env G)))
  apply (tendsto_add_atTop_iff_nat 1).1
  have L:Tendsto (fun m:ℕ=>V/((m:ℝ)+1)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul V
  refine squeeze_zero (fun m=>mul_nonneg (by positivity) (integral_nonneg (fun G=>norm_nonneg _))) ?_ L
  intro m;have h:=H m;rw [Nat.cast_add_one,pow_succ] at h
  change ((m+1:ℕ):ℝ)^k*_≤_;rw [Nat.cast_add_one,le_div_iff₀ (by positivity)];simpa only [mul_comm,mul_assoc,mul_left_comm] using h
#print axioms mismatch
#print axioms flat
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
