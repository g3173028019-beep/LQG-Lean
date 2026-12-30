import LQG.SpinFoam.MovingLabelFace
import LQG.SpinFoam.GramReggeExterior
/-! Uniform asymptotic localization for noncompact, physical Lorentz
four-frame integrals with face-dependent moving compact label ranges.
A finite shift of ρ is thus controlled at infinity, not merely at a
localized stationary point. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
open MeasureTheory Complex Set Finset Metric KernelIBP GroupHessian Filter
open scoped ContDiff Topology
noncomputable section
lemma uniform_subchart(k n:ℕ){K:Set ℝ}(kc:IsCompact K){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε)
    {b:ℂ→ℝ}(sb:ContDiff ℝ ∞ b)(wb:tsupport b⊆closedBall 0 2):∃C:ℝ,0≤C ∧ ∀p∈K,∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖subchart b (n+1) (m+1) p X Y ξ η‖≤C*mass2 X Y:=by
  obtain ⟨C,cp,H⟩:=family_chart k n kc ux uy ep sb wb
  refine ⟨C,cp,?_⟩;intro p pk X Y mis m
  rw [subchart_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (const_pos X Y).le,←mass_denP]
  calc _=constantMass X Y*(((m+1:ℕ):ℝ)^k*‖obs (n+1) p X Y ξ η (m+1) (liftWindow b)‖):=by ring
       _≤constantMass X Y*(C*(∫u,denP X Y u)):=mul_le_mul_of_nonneg_left (H p pk X Y mis m) (const_pos X Y).le
       _= _:=by ring
lemma uniform_face(k n:ℕ){K:Set ℝ}(kc:IsCompact K){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1){ε:ℝ}(ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀p∈K,∀X Y:Frame,ε≤columnMis X Y ξ (antipode η)→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖propag (n+1) (m+1) p X Y ξ η‖≤C*mass2 X Y:=by
  obtain ⟨A,ap,hA⟩:=uniform_subchart k n kc ux uy ep atlas_smooth.1 atlas_compact.1
  obtain ⟨B,bp,hB⟩:=uniform_subchart k n kc ux uy ep atlas_smooth.2 atlas_compact.2
  refine ⟨A+B,add_nonneg ap bp,?_⟩;intro p pk X Y mis m
  have q:mass2 (flipFrame*X) (flipFrame*Y)=mass2 X Y:=by simp [mass2,frame_pair_radial_mass]
  have h:=hB p pk (flipFrame*X) (flipFrame*Y) (by rwa [flip_mis]) m
  rw [q] at h;rw [propag_atlas _ _ _ _ _ ux uy,add_mul]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans (by rw [mul_add];exact add_le_add (hA p pk X Y mis m) h)
variable {γ:ℝ}
theorem noncompact_moving(S:GramSector γ){U:Set (Fin 4→Frame)}(uo:IsOpen U)(su:range S.center⊆U)(q:ℕ→Face→ℝ)(K:Face→Set ℝ)(kc:∀e,IsCompact (K e))(belongs:∀m e,q m e∈K e)(k:ℕ):
    Tendsto (fun m:ℕ=>(m:ℝ)^k*(∫G in Uᶜ,‖bare4 S.D (q m) m G‖ ∂haar4)) atTop (𝓝 0):=by
  classical
  obtain ⟨ε,ep,select⟩:=S.mismatch uo su
  have single(e:Face):∃C:ℝ,0≤C ∧ ∀p∈K e,∀X Y:Frame,ε≤columnMis X Y (S.D.front e) (antipode (S.D.back e))→∀m:ℕ,
     ((m+1:ℕ):ℝ)^(k+1)*‖propag (S.D.twoSpin e) (m+1) p X Y (S.D.front e) (S.D.back e)‖ ≤ C*mass2 X Y:=by
    simpa only [Nat.sub_add_cancel (S.pos e)] using uniform_face (k+1) (S.D.twoSpin e-1) (kc e) (S.D.unitFront e) (S.D.unitBack e) ep
  choose C cp hc using single
  let A:=∑e:Face,C e
  have ap:0≤A:=sum_nonneg (fun e _=>cp e)
  have cl(e:Face):C e≤A:=single_le_sum (fun j _=>cp j) (mem_univ e)
  have point(m:ℕ)(G:Fin 4→Frame)(out:G∈Uᶜ):
       ((m+1:ℕ):ℝ)^(k+1)*‖bare4 S.D (q (m+1)) (m+1) G‖≤A*firstEnvelope G:=by
    obtain ⟨e,mis⟩:=select G out
    rw [bare4,norm_prod];apply selected_product _ _ _ A e (fun _=>norm_nonneg _) (fun f=>(mass_pos ..).le) _ _ ap
    · intro f;exact all_envelope _ _ _ _ _ (S.D.unitFront f) (S.D.unitBack f)
    · exact (hc e _ (belongs (m+1) e) _ _ mis m).trans (mul_le_mul_of_nonneg_right (cl e) (mass_pos ..).le)
  let V:=∫G,A*firstEnvelope G ∂haar4
  have im:Integrable (fun G=>A*firstEnvelope G) haar4:=(env_haar4 S.D).const_mul A
  have absI(m:ℕ):Integrable (fun G=>‖bare4 S.D (q m) m G‖) haar4:=
     ((env_haar4 S.D).mono' (bare_measurable S.D (q m) m).aestronglyMeasurable (ae_of_all _ (bare_bound S.D (q m) m))).norm
  have H(m:ℕ):((m+1:ℕ):ℝ)^(k+1)*(∫G in Uᶜ,‖bare4 S.D (q (m+1)) (m+1) G‖ ∂haar4)≤V:=by
    rw [←integral_const_mul]
    exact (setIntegral_mono_on ((absI _).const_mul _).integrableOn im.integrableOn uo.measurableSet.compl (point m)).trans (setIntegral_le_integral im (ae_of_all _ fun G=>mul_nonneg ap (positive_env G)))
  apply (tendsto_add_atTop_iff_nat 1).1
  have L:Tendsto (fun m:ℕ=>V/((m:ℝ)+1)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul V
  refine squeeze_zero (fun m=>mul_nonneg (by positivity) (integral_nonneg (fun G=>norm_nonneg _))) ?_ L
  intro m;have h:=H m;rw [Nat.cast_add_one,pow_succ] at h
  change ((m+1:ℕ):ℝ)^k*_≤_;rw [Nat.cast_add_one,le_div_iff₀ (by positivity)];simpa only [mul_comm,mul_assoc,mul_left_comm] using h
#print axioms noncompact_moving
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.MovingLabel
