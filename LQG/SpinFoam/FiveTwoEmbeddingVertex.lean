import LQG.SpinFoam.GeometricEmbeddingComparison
/-! Full normalized 5:2 one-vertex interference, including the shifted
embedding of Martinon (arXiv:2612.32464, §8.2). All η share the same
complex determinant weights: changing ρ=γmj to γ(mj+η) adds ±γχ⋅η
rather than changing the leading Regge slope or overall decay power. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Finset Filter Benchmark
open scoped Topology
noncomputable section
theorem five_two_embeddings(γ:ℝ)(cross:ℕ):∃A B:ℂ,A≠0 ∧ B≠0 ∧ ∀η:ℝ,
    Tendsto (fun m:ℕ=>(m:ℂ)^12*modelAmplitude γ (fun _=>γ*η) (labelData data) m cross-
       16*(A*exp (↑((m:ℝ)*(γ*(20*aBoost-12*bBoost))+η*(γ*(4*aBoost-6*bBoost)))*I)+
           B*exp (-↑((m:ℝ)*(γ*(20*aBoost-12*bBoost))+η*(γ*(4*aBoost-6*bBoost)))*I))) atTop (𝓝 0):=by
  obtain ⟨A,B,a,b,L⟩:=add_physical_angles (GramSector.calibrated γ) cross _ _ (plusValue γ) (minusValue γ) signed_rapidities
  refine ⟨A,B,a,b,?_⟩;intro η
  have z:(∑e,γ*η*signedAtlas e)=η*(γ*(4*aBoost-6*bBoost)):=by
    rw [←mul_sum,←shiftOffset];ring
  simpa only [z,GramSector.calibrated] using L (fun _=>γ*η)
#print axioms five_two_embeddings
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
