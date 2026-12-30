import LQG.SpinFoam.GramReggeVertex
import LQG.SpinFoam.GeometricReggePhases
import LQG.SpinFoam.CanonicalReggeAmplitude
/-! Reconstructed non-benchmark Lorentzian Regge theorem on the full
physical (four canonical Haar and ten complete projective) EPRL vertex.
There are no stationary frame variables, assumed Hessians, angular
tail bounds or cutoff coefficients in the inputs. The boundary spinors
are constructed in the aligned phase convention. Constants can depend
on the simplex and γ; this is a fixed-shape asymptotic, not a uniform
statement near degenerate boundary data or a multiple-vertex spin sum. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Filter MeasureTheory Finset GroupHessian CriticalConfiguration LightlikePort Laplace Benchmark
open scoped ENNReal Topology
noncomputable section
def canonicalAmplitude(D:VertexDatum)(γ:ℝ)(m cross:ℕ):ℂ:=vertexAmplitude γ (scaledBoundary (labelData D) m) cross (vertex_absolutely_convergent _ _)
attribute [local irreducible] bare4 spinFactors
lemma canonical_sector {γ:ℝ}(S:GramSector γ)(m cross:ℕ):
    canonicalAmplitude S.D γ m cross=(-1)^cross*haarConversion⁻¹*S.original m:=by
  have q:=exchange_gauge.integral_comp' (HaarFrameDensity γ (labelData S.D) m)
  simp_rw [fixed_last_density] at q;rw [integral_const_mul] at q
  unfold GramSector.original GramSector.labels;rw [normalized_four,integral_smul_measure,Complex.real_smul]
  change (-1:ℂ)^cross*(∫G,HaarFrameDensity γ (labelData S.D) m G ∂gaugeHaar)=_
  rw [←q];change _=(-1:ℂ)^cross*haarConversion⁻¹*(_*(haarConversion*_));field_simp [haarConversion_ne] <;>ring
lemma geometric_vertex {P:NormalGeometry}(R:NormalGeometry.GeometricDatum P)(γ:ℝ)(cross:ℕ)(h:NodeParity P)(g:StrictGram P):
    let S:=normalSector R γ h g
    ∃a:Bool→ℂ,(∀o:Bool,a o≠0 ∧ (a o)^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix (S.config o) S.labels)).det ∧ (S.config o).fresnelWeight γ (a o)≠0) ∧
    Tendsto (fun m:ℕ=>(m:ℂ)^12*canonicalAmplitude R.D γ m cross-
      (((-1:ℂ)^cross*haarConversion⁻¹)*16)*
      (exp (↑(γ*normalAction P)*I)^m*(S.config false).fresnelWeight γ (a false)+
       exp (-↑(γ*normalAction P)*I)^m*(S.config true).fresnelWeight γ (a true))) atTop (𝓝 0):=by
  let S:=normalSector R γ h g
  obtain ⟨a,H,L⟩:=S.regge_pair
  obtain ⟨plus,minus⟩:=signed_phases R γ h g
  have q:=L.const_mul ((-1:ℂ)^cross*haarConversion⁻¹);rw [mul_zero] at q
  refine ⟨a,H,q.congr' ?_⟩;filter_upwards with m
  change _=(m:ℂ)^12*canonicalAmplitude S.D γ m cross-_
  rw [canonical_sector,show S.phase false=_ from plus,show S.phase true=_ from minus];ring
/-- Physical geometric inputs; an honest coherent state and the two
nonzero complex stationary weights are constructed, not external data. -/
theorem quantized_simplex(P:NormalGeometry)(γ:ℝ)(cross:ℕ)(h:NodeParity P)(g:StrictGram P):
    ∃R:NormalGeometry.GeometricDatum P,∃A B:ℂ,A≠0 ∧ B≠0 ∧
      Tendsto (fun m:ℕ=>(m:ℂ)^12*canonicalAmplitude R.D γ m cross-
        16*(A*exp (↑((m:ℝ)*γ*normalAction P)*I)+B*exp (-↑((m:ℝ)*γ*normalAction P)*I))) atTop (𝓝 0):=by
  obtain ⟨R⟩:=P.resolved;let S:=normalSector R γ h g
  obtain ⟨a,H,L⟩:=geometric_vertex R γ cross h g
  let K:ℂ:=(-1:ℂ)^cross*haarConversion⁻¹
  have kn:K≠0:=mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero haarConversion_ne)
  refine ⟨R,K*(S.config false).fresnelWeight γ (a false),K*(S.config true).fresnelWeight γ (a true),mul_ne_zero kn (H false).2.2,mul_ne_zero kn (H true).2.2,L.congr' ?_⟩
  filter_upwards with m;unfold K
  have p:(m:ℂ)*(↑(γ*normalAction P)*I)=↑((m:ℝ)*γ*normalAction P)*I:=by push_cast;ring
  have n:(m:ℂ)*(-↑(γ*normalAction P)*I)= -↑((m:ℝ)*γ*normalAction P)*I:=by push_cast;ring
  simp only [←Complex.exp_natCast_mul,p,n];ring
#print axioms geometric_vertex
#print axioms quantized_simplex
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
