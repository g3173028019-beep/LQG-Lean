import LQG.SpinFoam.ShiftedFullLocalPatch
import LQG.SpinFoam.GramReggePackets
/-! Central lifts preserve the full moving-label propagators at every
spin, while the two opposite orientations reverse the finite phase.
Both complex Hessian weights are independent of δ. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
open Complex MeasureTheory Set Filter GroupHessian CriticalConfiguration
open scoped Topology
noncomputable section
variable {γ:ℝ}
def driftingPacket(S:GramSector γ)(δ:Face→ℝ)(W:GroupWindow)(m:ℕ):ℂ:=spinFactors γ S.D.twoSpin m*(∫G,(W G:ℂ)*bare4 S.D (drifting S.labels δ m) m G ∂haar4)
def branchInsertion (S:GramSector γ)(o:Bool)(δ:Face→ℝ):ℂ:=exp (↑(∑e,δ e*logRatio (S.config o).D e)*I)
lemma offset_def(S:GramSector γ)(o:Bool)(δ:Face→ℝ):(S.config o).insertion δ 0=S.branchInsertion o δ:=(S.config o).insertion_zero δ
attribute [local irreducible] logRatio in
lemma offsets_opposite(S:GramSector γ)(δ:Face→ℝ):S.branchInsertion true δ=(S.branchInsertion false δ)⁻¹:=by
  change exp (↑(∑e,δ e*logRatio (parityData S.D) e)*I)=(exp (↑(∑e,δ e*logRatio S.D e)*I))⁻¹
  simp only [paired_log S.D S.stationary.spinor,mul_neg,Finset.sum_neg_distrib,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
lemma config_shift(S:GramSector γ)(o:Bool)(δ:Face→ℝ)(W:GroupWindow)(m:ℕ):(S.config o).shiftedPatch γ δ W m=S.driftingPacket δ W m:=by cases o <;>rfl
theorem shifted_signed(S:GramSector γ)(o:Bool):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (S.config o) S.labels)).det ∧ (S.config o).fresnelWeight γ a≠0 ∧
    ∀b:Fin 4→Bool,∀O:Set (Fin 4→Frame),O∈𝓝 (S.center (o,b))→∃W:GroupWindow,Measurable W ∧ (∀G,0≤W G ∧ W G≤1) ∧ Function.support W⊆O ∧ W=ᶠ[𝓝 (S.center (o,b))] 1 ∧
    ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*S.driftingPacket δ W m-(S.phase o)^m*(S.branchInsertion o δ*(S.config o).fresnelWeight γ a)) atTop (𝓝 0):=by
  have h:=(S.config o).moving_saddle γ (S.config_base o) (S.config_stationary o) (S.config_cover o)
  simp only [config_label,config_ref,config_shift,offset_def] at h
  obtain ⟨a,an,sq,nz,packet⟩:=h
  refine ⟨a,an,sq,nz,?_⟩;intro b O nb
  have T:Tendsto (liftMap b) (𝓝 (S.ref o)) (𝓝 (S.center (o,b))):=(lift_cont b).continuousAt
  obtain ⟨W,wm,wr,ws,wone,L⟩:=packet _ (T.eventually nb)
  let V:=fun G=>W (liftMap b G)
  have orig(δ:Face→ℝ)(m:ℕ):S.driftingPacket δ V m=S.driftingPacket δ W m:=congrArg (fun v:ℂ=>spinFactors γ S.D.twoSpin m*v) (same_signed_patch S.D S.admissible (drifting S.labels δ m) m b (fun G=>(W G:ℂ)))
  have c:liftMap b (S.center (o,b))=S.ref o:=undo_lift b (S.ref o)
  have R:Tendsto (liftMap b) (𝓝 (S.center (o,b))) (𝓝 (S.ref o)):=c ▸ (lift_cont b).continuousAt
  refine ⟨V,wm.comp (lift_cont b).measurable,fun G=>wr _,?_,R.eventually wone,?_⟩
  · intro G vg;have hg:=ws (show liftMap b G∈Function.support W from vg);change liftMap b (liftMap b G)∈O at hg;rwa [undo_lift] at hg
  · intro δ;simpa only [orig,phase] using L δ
#print axioms shifted_signed
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
