import LQG.SpinFoam.ReggeJointCoordinate
import LQG.SpinFoam.OffReggeHaarLocalization

/-! The comparison between ten uncut physical CP¹ integrals and the actual
ten localized Haar/CP¹ integrals is super-polynomial *after* performing
the four Haar integrations, for every measurable bounded group cutoff
supported in the selected physical neighborhood. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Set Finset Filter Complex GroupHessian
open scoped Topology ENNReal
noncomputable section
theorem env_haar4(D:VertexDatum):Integrable firstEnvelope haar4:=by
  rw [normalized_four];exact (first_integrable (labelData D)).smul_measure (by change (↑(Measure.haarScalarFactor LightlikePort.haarC LightlikePort.SL2C.haar):ℝ≥0∞)^4≠⊤;rw [←ENNReal.coe_pow];exact ENNReal.coe_ne_top)
theorem positive_env(G:Fin 4→Frame):0 ≤ firstEnvelope G:=prod_nonneg (fun _ _=>(mass_pos ..).le)
theorem bound_cut4(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(F G:Fin 4→Frame){b:Face→ℂ→ℝ}(bd:∀e u,0 ≤ b e u ∧ b e u ≤ 1):
    ‖cut4 D p m F G b‖ ≤ firstEnvelope G:=by
  rw [cut4,norm_prod];apply prod_le_prod₀ (fun _ _=>norm_nonneg _);intro e _
  rw [←all_mass_left (rayAxes D F e)];exact subchart_le (bd e) _ _ _ _ _ (D.unitFront e) (D.unitBack e)
theorem test_integrable{T:Type*}[MeasurableSpace T]{μ:Measure T}{M:T→ℝ}(im:Integrable M μ){W f:T→ℂ}(wm:Measurable W)(fm:Measurable f)(wb:∀G,‖W G‖ ≤ 1)(major:∀G,‖f G‖ ≤ M G):
    Integrable (fun G=>W G*f G) μ:=by
  refine im.mono' (wm.mul fm).aestronglyMeasurable (ae_of_all _ fun G=>?_)
  rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (wb G)).trans (major G)
theorem angular_aft_haar(D:VertexDatum)(pos:∀e,0<D.twoSpin e)(F:Fin 4→Frame){t:ℝ}(tp:0<t):
    ∃U:Set (Fin 4→Frame),IsOpen U ∧ F∈U ∧ ∀W:(Fin 4→Frame)→ℂ,Measurable W→(∀G,‖W G‖≤1)→Function.support W⊆U→
    ∀b:Face→ℂ→ℝ,(∀e,Continuous (b e))→(∀e u,0 ≤ b e u ∧ b e u ≤ 1)→(∀e u,‖u‖<t→b e u=1)→∀k:ℕ,∀p:Face→ℝ,
    Tendsto (fun m:ℕ=>(m:ℂ)^k*((∫G,W G*bare4 D p m G ∂haar4)-(∫G,W G*cut4 D p m F G b ∂haar4))) atTop (𝓝 0):=by
  obtain ⟨r,rp,ro,U,uo,fu,H⟩:=all_faces_window D pos F tp
  refine ⟨U,uo,fu,?_⟩;intro W wm wb ws b bc bd on k p
  let V:=∫G,firstEnvelope G ∂haar4
  have bound(m:ℕ):‖(∫G,W G*bare4 D p m G ∂haar4)-(∫G,W G*cut4 D p m F G b ∂haar4)‖ ≤ Fintype.card Face*r^m*V:=by
    rw [←integral_sub (test_integrable (env_haar4 D) wm (bare_measurable D p m) wb (bare_bound D p m)) (test_integrable (env_haar4 D) wm (CriticalConfiguration.cut_frame_meas _ _ _ _ (fun e=>(bc e).measurable)) wb (fun G=>bound_cut4 D p m F G bd))]
    change _ ≤ _*(∫G,firstEnvelope G ∂haar4)
    rw [←integral_const_mul]
    refine norm_integral_le_of_norm_le ((env_haar4 D).const_mul _) (ae_of_all _ fun G=>?_)
    try dsimp only
    by_cases g:G∈U
    · rw [←mul_sub,norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (wb _)).trans (H G g b bc bd on m p)
    · have z:W G=0:=Function.notMem_support.mp (fun h=>g (ws h))
      simp only [z,zero_mul,sub_self,norm_zero];exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg rp.le _)) (positive_env _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g:=fun m:ℕ=>((m:ℝ)^k*r^m)*(Fintype.card Face*V)) (fun _=>norm_nonneg _) ?_ ?_
  · intro m;rw [norm_mul,norm_pow,norm_natCast]
    exact (mul_le_mul_of_nonneg_left (bound m) (by positivity)).trans_eq (show _=((m:ℝ)^k*r^m)*(Fintype.card Face*V) by ring)
  · simpa using (tendsto_pow_const_mul_const_pow_of_lt_one k rp.le ro).mul_const (Fintype.card Face*V)
#print axioms angular_aft_haar
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
