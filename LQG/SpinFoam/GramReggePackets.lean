import LQG.SpinFoam.GramReggeGeometry
import LQG.SpinFoam.TrueHaarSaddleCoefficient
import LQG.SpinFoam.ReggePatchPartition
/-! Original Haar-integrated local coefficients for all signed
geometric saddle frames in a Gram-regular Lorentzian boundary. Each
orientation's coefficient is chosen before the physical neighborhoods,
and central signs change neither coefficient nor phase. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
open Complex MeasureTheory Set Filter GroupHessian CriticalConfiguration
open scoped Topology
noncomputable section
variable {γ:ℝ}
def labels(S:GramSector γ):Face→ℝ:=shiftLabel γ 0 S.D
def config(S:GramSector γ):Bool→CriticalConfiguration
  | false=>ofStationary S.labels S.D S.stationary S.pos
  | true=>ofStationary S.labels (parityData S.D) (paired_stationary _ _ S.stationary) S.pos
def phase(S:GramSector γ)(o:Bool):ℂ:=labelledVertex S.labels (S.config o).D
def packetIntegral(S:GramSector γ)(W:GroupWindow)(m:ℕ):ℂ:=
  spinFactors γ S.D.twoSpin m*(∫G,(W G:ℂ)*bare4 S.D S.labels m G ∂haar4)
theorem phase_separation(S:GramSector γ):
    S.phase true=exp (↑(-2*(∑e,S.labels e*logRatio S.D e))*I)*S.phase false:=
  paired_vertex_phase _ _ S.stationary.spinor
theorem config_base(S:GramSector γ)(o:Bool):(S.config o).D.frame 0=1:=by
  cases o
  · exact S.base
  · change parityFrame (S.D.frame 0)=1;rw [S.base,parity_compact compact_one]
theorem config_cover(S:GramSector γ)(o:Bool):RapidityCover (S.config o).D.frame:=by cases o;exact S.cover;exact (parity_cover S.D.frame).mpr S.cover
theorem config_stationary(S:GramSector γ)(o:Bool):StationaryData (shiftLabel γ 0 (S.config o).D) (S.config o).D:=by cases o;exact S.stationary;exact paired_stationary _ _ S.stationary
theorem config_ref(S:GramSector γ)(o:Bool):(S.config o).reference=S.ref o:=by cases o <;>rfl
theorem config_label(S:GramSector γ)(o:Bool):shiftLabel γ 0 (S.config o).D=S.labels:=by cases o <;>rfl
theorem config_int(S:GramSector γ)(o:Bool)(W:GroupWindow)(m:ℕ):(S.config o).originalPatch γ W m=S.packetIntegral W m:=by cases o <;>rfl
theorem signed_packets(S:GramSector γ)(o:Bool):
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (S.config o) S.labels)).det ∧ (S.config o).fresnelWeight γ a≠0 ∧
    ∀b:Fin 4→Bool,∀O:Set (Fin 4→Frame),O∈𝓝 (S.center (o,b))→∃W:GroupWindow,Measurable W ∧ (∀G,0≤W G ∧ W G≤1) ∧ Function.support W⊆O ∧ W=ᶠ[𝓝 (S.center (o,b))] 1 ∧
    Tendsto (fun m:ℕ=>(m:ℂ)^12*S.packetIntegral W m-(S.phase o)^m*(S.config o).fresnelWeight γ a) atTop (𝓝 0):=by
  have h:=(S.config o).original_saddle γ (S.config_base o) (S.config_stationary o) (S.config_cover o)
  simp only [config_label,config_ref,config_int] at h
  obtain ⟨a,an,sq,nz,packet⟩:=h
  refine ⟨a,an,sq,nz,?_⟩;intro b O nb
  have T:Tendsto (liftMap b) (𝓝 (S.ref o)) (𝓝 (S.center (o,b))):=(lift_cont b).continuousAt
  obtain ⟨W,wm,wr,ws,wone,L⟩:=packet _ (T.eventually nb)
  let V:=fun G=>W (liftMap b G)
  have orig(m:ℕ):S.packetIntegral V m=S.packetIntegral W m:=congrArg (fun v:ℂ=>spinFactors γ S.D.twoSpin m*v) (same_signed_patch S.D S.admissible S.labels m b (fun G=>(W G:ℂ)))
  have c:liftMap b (S.center (o,b))=S.ref o:=undo_lift b (S.ref o)
  have R:Tendsto (liftMap b) (𝓝 (S.center (o,b))) (𝓝 (S.ref o)):=c ▸ (lift_cont b).continuousAt
  refine ⟨V,wm.comp (lift_cont b).measurable,fun G=>wr _,?_,R.eventually wone,?_⟩
  · intro G vg;have hg:=ws (show liftMap b G∈Function.support W from vg);change liftMap b (liftMap b G)∈O at hg;rwa [undo_lift] at hg
  · simpa only [orig,phase] using L
#print axioms phase_separation
#print axioms signed_packets
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved.GramSector
