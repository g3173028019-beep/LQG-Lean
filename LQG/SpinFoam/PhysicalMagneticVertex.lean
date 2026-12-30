import LQG.SpinFoam.VertexMagneticDensity

/-! Honest magnetic-basis expansion of an integrated *Lorentzian EPRL*
vertex at tetrahedron zero. Both inner ten-ray and outer four-Lorentz-frame
integrals are justified independently; no certificate for an unknown
magnetic state or unrestricted spin sum is postulated. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem vertex_magnetic (γ : ℝ) (D : Boundary) (c : ℕ) : hasMagnetic (localSpins D) (jointValue γ D c) := by
  let s := localSpins D
  have innerM (G : Fin 4→Frame) : hasMagnetic s (fun u => ∏ e,propagator γ (atJoint D u) G e) := by
    have h := magnetic_integral (μ:=volume) s (fun (z:Face→ℂ) u => ∏ e,weightedFace γ (atJoint D u) G e (z e))
      (raw_magnetic γ D G) (fun u => fixedFrameJoint_integrable γ (atJoint D u) G)
    simpa only [integrate_ten_spinors] using h
  have h := magnetic_integral (μ:=gaugeHaar) s (fun (G:Fin 4→Frame) u => ∏ e,propagator γ (atJoint D u) G e)
      innerM (fun u => vertex_absolutely_convergent γ (atJoint D u))
  obtain ⟨a,ha⟩ := h
  refine ⟨fun p => (-1:ℂ)^c*a p,fun u => ?_⟩
  unfold jointValue finiteVertex vertexAmplitude
  have hu : (∫ G : Fin 4→Frame,∏ f,propagator γ (atJoint D u) G f ∂gaugeHaar)=∑ p,a p*coherentBasis s u p := ha u
  rw [hu,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _;ring

def readMag (s : Spins) (p : Ix s) (F : Directions→ℂ) := weights s * ∫ u,conj (coherentBasis s u p)*F u ∂Ω

theorem orthogonal_leg (s : Spins) (i j : Ix s) :
    weights s*(∫ u,conj (coherentBasis s u i)*coherentBasis s u j ∂Ω)=if j=i then 1 else 0 := by
  have h := congrArg (fun M : Operators s => M j i) (raw_resolution s)
  change weights s*(∫ u,coherentBasis s u j*star (coherentBasis s u i) ∂Ω)=(1:Operators s) j i at h
  rw [Matrix.one_apply] at h
  simpa only [Complex.star_def,mul_comm (coherentBasis s _ j)] using h

theorem read_expansion (s : Spins) (p : Ix s) (a : Ix s→ℂ) :
    readMag s p (fun u => ∑ q,a q*coherentBasis s u q)=a p := by
  classical
  unfold readMag
  simp_rw [Finset.mul_sum]
  have it (q : Ix s) : Integrable (fun u => conj (coherentBasis s u p)*(a q*coherentBasis s u q)) Ω :=
    (((Complex.continuous_conj.comp (basis_cont s p)).mul (continuous_const.mul (basis_cont s q))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [integral_finsetSum _ (fun q _ => it q),Finset.mul_sum]
  have term (q : Ix s) : weights s*(∫ u,conj (coherentBasis s u p)*(a q*coherentBasis s u q) ∂Ω)=
      a q*(if q=p then 1 else 0) := by
    rw [←orthogonal_leg]
    have hp (u : Directions) : conj (coherentBasis s u p)*(a q*coherentBasis s u q)=
        a q*(conj (coherentBasis s u p)*coherentBasis s u q) := by ring
    simp_rw [hp,integral_const_mul];ring
  simp_rw [term];simp [mul_ite]

theorem magnetic_recover (s : Spins) (F : Directions→ℂ) (h : hasMagnetic s F) (u : Directions) :
    F u=∑ p, readMag s p F * coherentBasis s u p := by
  obtain ⟨a,ha⟩ := h
  have hh : F=(fun u => ∑ p,a p*coherentBasis s u p) := funext ha
  simpa only [hh,read_expansion] using (show (∑ p,a p*coherentBasis s u p)=∑ p,a p*coherentBasis s u p from rfl)

theorem integrated_magnetic_vertex (γ : ℝ) (D : Boundary) (c : ℕ) (u : Directions) :
    jointValue γ D c u=∑ p,readMag (localSpins D) p (jointValue γ D c)*coherentBasis (localSpins D) u p :=
  magnetic_recover _ _ (vertex_magnetic γ D c) u

#print axioms vertex_magnetic
#print axioms integrated_magnetic_vertex
end
end LQG.SpinFoam.Edge
