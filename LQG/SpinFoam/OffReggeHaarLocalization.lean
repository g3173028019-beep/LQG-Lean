import LQG.SpinFoam.IntegrableVertexTail
import LQG.SpinFoam.CompactReggeSeparation

/-! Every fixed open neighborhood of both signed Regge frame orbits captures
the complete joint saddle-order asymptotics of the benchmark Haar integral.
The omitted norm concerns the true ten angular integrals, without angular
cutoffs, with all four group integrals kept. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Matrix Finset KernelIBP Set GroupHessian LightlikePort Benchmark Filter
open scoped Topology BigOperators
noncomputable section
theorem off_regge_rapid(U:Set (Fin 4→Frame))(uo:IsOpen U)(contains:reggeFrames⊆U)(p:Face→ℝ)(k:ℕ):
    ∃C:ℝ,0 ≤ C ∧ ∀m:ℕ,((m+1:ℕ):ℝ)^k*(∫G in Uᶜ,‖bare4 data p (m+1) G‖ ∂gaugeHaar) ≤ C:=by
  classical
  obtain ⟨ε,ep,select⟩:=all_off_regge U uo contains
  have single(e:Face):∃C:ℝ,0 ≤ C ∧ ∀X Y:Frame,ε ≤ columnMis X Y (data.front e) (antipode (data.back e))→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖propag (data.twoSpin e) (m+1) (p e) X Y (data.front e) (data.back e)‖ ≤ C*mass2 X Y:=by
    have h:=face_decay k (data.twoSpin e-1) (p e) (data.unitFront e) (data.unitBack e) ep
    simpa only [Nat.sub_add_cancel (benchmark_positive e)] using h
  choose C cp hc using single
  let total:=∑e:Face,C e
  have tp:0 ≤ total:=sum_nonneg (fun e _=>cp e)
  have cn(e:Face):C e ≤ total:=single_le_sum (fun i _=>cp i) (mem_univ e)
  have dom(m:ℕ)(G:Fin 4→Frame)(out:G∈Uᶜ):
      ((m+1:ℕ):ℝ)^k*‖bare4 data p (m+1) G‖ ≤ total*firstEnvelope G:=by
    obtain ⟨e,mis⟩:=select G out
    have pos(f:Face):0 ≤ mass2 (first G f.1.1) (first G f.1.2):=(mass_pos ..).le
    have h:=hc e (first G e.1.1) (first G e.1.2) mis m
    rw [bare4,norm_prod];apply selected_product _ _ _ total e (fun _=>norm_nonneg _) pos
    · intro i;exact all_envelope _ _ _ _ _ (data.unitFront i) (data.unitBack i)
    · exact h.trans (mul_le_mul_of_nonneg_right (cn e) (pos e))
    · exact tp
  let totalI:=∫G, total*firstEnvelope G ∂gaugeHaar
  have fp(G:Fin 4→Frame):0 ≤ firstEnvelope G:=prod_nonneg (fun e _=>(mass_pos ..).le)
  have ie:= (first_integrable (labelData data)).const_mul total
  refine ⟨totalI,integral_nonneg (fun G=>mul_nonneg tp (fp G)),?_⟩
  intro m;rw [←integral_const_mul]
  calc _  ≤  ∫G in Uᶜ,total*firstEnvelope G ∂gaugeHaar:=
         setIntegral_mono_on (((bare_integrable data p (m+1)).norm.const_mul _).integrableOn) ie.integrableOn uo.measurableSet.compl (dom m)
       _  ≤  totalI:=setIntegral_le_integral ie (ae_of_all _ fun G=>mul_nonneg tp (fp G))
theorem off_regge_flat(U:Set (Fin 4→Frame))(uo:IsOpen U)(contains:reggeFrames⊆U)(p:Face→ℝ)(k:ℕ):
    Tendsto (fun m:ℕ=>(m:ℝ)^k*(∫G in Uᶜ,‖bare4 data p m G‖ ∂gaugeHaar)) atTop (𝓝 0):=by
  apply (tendsto_add_atTop_iff_nat 1).1
  obtain ⟨C,_,H⟩:=off_regge_rapid U uo contains p (k+1)
  have T:Tendsto (fun m:ℕ=>C*(1/((m:ℝ)+1))) atTop (𝓝 0):=by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul C
  refine squeeze_zero (fun m=>mul_nonneg (by positivity) (integral_nonneg (fun G=>norm_nonneg _))) ?_ T
  intro m;have h:=H m
  let a:ℝ:=∫G in Uᶜ,‖bare4 data p (m+1) G‖ ∂gaugeHaar
  change ((m+1:ℕ):ℝ)^k*a ≤ _
  change ((m+1:ℕ):ℝ)^(k+1)*a ≤ C at h
  rw [Nat.cast_add_one,pow_succ] at h
  rw [Nat.cast_add_one,mul_one_div,le_div_iff₀ (by positivity)];simpa only [mul_assoc,mul_left_comm,mul_comm] using h
#print axioms off_regge_rapid
#print axioms off_regge_flat
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
