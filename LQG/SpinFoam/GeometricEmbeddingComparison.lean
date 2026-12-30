import LQG.SpinFoam.CanonicalShiftedVertex
import LQG.SpinFoam.InvariantSimplexVolume
/-! The physical comparison of embeddings at fixed nondegenerate Lorentzian
simplex data: shifts of each principal label rotate the two saddle
coefficients in opposite directions. Neither independent nonzero
coefficient nor the power of the full canonical integral is changed.
A crossing sign is included in the common coefficients. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Finset Filter GroupHessian Benchmark
open scoped Topology
noncomputable section
lemma angle_product(m:ℕ)(r s:ℝ):
    exp (↑r*I)^m*exp (↑s*I)=exp (↑((m:ℝ)*r+s)*I):=by
  rw [←exp_natCast_mul,←exp_add];congr 1;push_cast;ring
lemma neg_angle_product(m:ℕ)(r s:ℝ):
    exp (-↑r*I)^m*(exp (↑s*I))⁻¹=exp (-↑((m:ℝ)*r+s)*I):=by
  rw [←exp_natCast_mul,←exp_neg,←exp_add];congr 1;push_cast;ring
lemma add_physical_angles{γ:ℝ}(S:GramSector γ)(cross:ℕ)(r:ℝ)(θ:Face→ℝ)
    (P:S.phase false=exp (↑r*I))(M:S.phase true=exp (-↑r*I))
    (I0:∀e,logRatio S.D e=θ e):
    ∃A B:ℂ,A≠0 ∧ B≠0 ∧ ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*modelAmplitude γ δ (labelData S.D) m cross-
       16*(A*exp (↑((m:ℝ)*r+∑e,δ e*θ e)*I)+B*exp (-↑((m:ℝ)*r+∑e,δ e*θ e)*I))) atTop (𝓝 0):=by
  obtain ⟨c,n,L⟩:=canonical_shifted S cross
  refine ⟨c false,c true,n false,n true,?_⟩;intro δ
  have F:S.branchInsertion false δ=exp (↑(∑e,δ e*θ e)*I):=by
    change exp (↑(∑e,δ e*logRatio S.D e)*I)=_;simp_rw [I0]
  apply (L δ).congr';filter_upwards with m
  rw [P,M,S.offsets_opposite,F,angle_product,neg_angle_product];ring
theorem displaced_simplex(P:NormalGeometry)(γ:ℝ)(cross:ℕ)(h:NodeParity P)(vol:(projectedGram P).det≠0):
    ∃R:NormalGeometry.GeometricDatum P,∃A B:ℂ,A≠0 ∧ B≠0 ∧ ∀δ:Face→ℝ,
      Tendsto (fun m:ℕ=>(m:ℂ)^12*modelAmplitude γ δ (labelData R.D) m cross-
        16*(A*exp (↑((m:ℝ)*(γ*normalAction P)+∑e,δ e*normalAngle P e)*I)+
            B*exp (-↑((m:ℝ)*(γ*normalAction P)+∑e,δ e*normalAngle P e)*I))) atTop (𝓝 0):=by
  rw [invariant_volume_sq] at vol
  have g:=strict_of_volume P (fun z=>vol (by rw [z];norm_num))
  obtain ⟨R⟩:=P.resolved;obtain ⟨plus,minus⟩:=signed_phases R γ h g
  exact ⟨R,add_physical_angles (normalSector R γ h g) cross _ _ plus minus (normal_log R)⟩
#print axioms displaced_simplex
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
