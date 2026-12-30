import LQG.SpinFoam.TrueHaarSaddleCoefficient
import LQG.SpinFoam.ReggePatchPartition
import LQG.SpinFoam.PairedReggeHessian

/-! The two physical wave packets of the nondegenerate quantized 5:2
Lorentzian boundary with equal boundary spinors, ten weights and one
fixed Haar normalization; their independent, generally complex
coefficients are not identified by assuming parity conjugacy. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Filter MeasureTheory GroupHessian CriticalConfiguration Benchmark
open scoped Topology
noncomputable section
def phaseBranch(γ:ℝ)(o:Bool):ℂ:=if o then exp (-↑(γ*(20*aBoost-12*bBoost))*I) else exp (↑(γ*(20*aBoost-12*bBoost))*I)
def branchSaddle(γ:ℝ):Bool→CriticalConfiguration
  | false=>ofStationary (shiftLabel γ 0 data) data (stationary γ) benchmark_positive
  | true=>ofStationary (shiftLabel γ 0 data) (parityData data) (paired_stationary _ data (stationary γ)) benchmark_positive
def branchIntegral(γ:ℝ)(W:GroupWindow)(m:ℕ):ℂ:=spinFactors γ data.twoSpin m*(∫G,(W G:ℂ)*bare4 data (shiftLabel γ 0 data) m G ∂haar4)
theorem branch_base(γ:ℝ)(o:Bool):(branchSaddle γ o).D.frame 0=1:=by
  cases o
  · exact benchmark_base
  · change parityFrame (frames 0)=1;rw [benchmark_base,parity_compact compact_one]
theorem branch_st(γ:ℝ)(o:Bool):StationaryData (shiftLabel γ 0 (branchSaddle γ o).D) (branchSaddle γ o).D:=by
  cases o
  · exact stationary γ
  · exact paired_stationary _ data (stationary γ)
theorem branch_cover(γ:ℝ)(o:Bool):RapidityCover (branchSaddle γ o).D.frame:=by
  cases o
  · exact benchmark_cover
  · exact (parity_cover frames).mpr benchmark_cover
theorem branch_ref(γ:ℝ)(o:Bool):(branchSaddle γ o).reference=branchRef o:=by cases o <;>rfl
theorem same_labels(γ:ℝ)(o:Bool):shiftLabel γ 0 (branchSaddle γ o).D=shiftLabel γ 0 data:=by cases o <;>rfl
theorem phase_branch(γ:ℝ)(o:Bool):labelledVertex (shiftLabel γ 0 data) (branchSaddle γ o).D=phaseBranch γ o:=by
  cases o
  · exact plusValue γ
  · exact minusValue γ
theorem branch_int(γ:ℝ)(o:Bool)(W:GroupWindow)(m:ℕ):(branchSaddle γ o).originalPatch γ W m=branchIntegral γ W m:=by cases o <;>rfl
theorem geometric_packet(γ:ℝ)(o:Bool):
    let S:=branchSaddle γ o
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S (shiftLabel γ 0 data))).det ∧ S.fresnelWeight γ a≠0 ∧
    ∀O:Set (Fin 4→Frame),O∈𝓝 (branchRef o)→∃W:GroupWindow,Measurable W ∧ (∀G,0≤W G ∧ W G≤1) ∧ Function.support W⊆O ∧ W=ᶠ[𝓝 (branchRef o)] 1 ∧
      Tendsto (fun m:ℕ=>(m:ℂ)^12*branchIntegral γ W m-phaseBranch γ o^m*S.fresnelWeight γ a) atTop (𝓝 0):=by
  have h:=(branchSaddle γ o).original_saddle γ (branch_base γ o) (branch_st γ o) (branch_cover γ o)
  simp only [same_labels,branch_ref,phase_branch,branch_int] at h;exact h
#print axioms geometric_packet
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
