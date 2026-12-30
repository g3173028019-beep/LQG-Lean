import LQG.SpinFoam.PhysicalMagneticVertex

/-! A concrete two-vertex Lorentzian gluing computation. The four common
spins may be arbitrary and need not be equal to one another. The compact
coherent sewing integral is *exactly* the finite magnetic contraction of
the two actual EPRL vertices, with no truncated magnetic tower. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem magnetic_pairing (s : Spins) (F G : Directions→ℂ) (hF : hasMagnetic s F) (cG : Continuous G) :
    weights s * (∫ u,conj (F u)*G u ∂Ω) = ∑ p,conj (readMag s p F)*readMag s p G := by
  classical
  let f := fun p (u:Directions) => conj (readMag s p F)*(conj (coherentBasis s u p)*G u)
  have ht (u : Directions) : conj (F u)*G u=∑ p,f p u := by
    rw [magnetic_recover s F hF u,map_sum,Finset.sum_mul]
    simp [f,mul_assoc]
  have hint (p : Ix s) : Integrable (f p) Ω :=
    (continuous_const.mul ((Complex.continuous_conj.comp (basis_cont s p)).mul cG)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [ht]
  rw [integral_finsetSum (f:=f) univ (fun p _ => hint p),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _
  unfold f readMag
  rw [integral_const_mul]
  ring

theorem sew_is_magnetic_sum (γ : ℝ) (A B : Boundary) (ca cb : ℕ) (matched : localSpins A=localSpins B) :
    sew γ A B ca cb matched=∑ p,conj (readMag (localSpins A) p (jointValue γ A ca))*
      readMag (localSpins A) p (jointValue γ B cb) :=
  magnetic_pairing _ _ _ (vertex_magnetic γ A ca) (joint_cont γ B cb)

theorem doubled_sum_squares (γ : ℝ) (A : Boundary) (c : ℕ) :
    sew γ A A c c rfl=↑(∑ p,normSq (readMag (localSpins A) p (jointValue γ A c))) := by
  rw [sew_is_magnetic_sum,ofReal_sum]
  simp_rw [normSq_eq_conj_mul_self]

theorem doubled_vanishes_iff (γ : ℝ) (A : Boundary) (c : ℕ) :
    sew γ A A c c rfl=0 ↔ ∀ u,jointValue γ A c u=0 := by
  classical
  rw [doubled_sum_squares,ofReal_eq_zero]
  constructor
  · intro h u
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p (_:p∈univ) => normSq_nonneg _)).mp h
    rw [integrated_magnetic_vertex]
    apply Finset.sum_eq_zero
    intro p hp;rw [normSq_eq_zero.mp (h0 p hp),zero_mul]
  · intro h
    have H : jointValue γ A c=(fun _=>0) := funext h
    simp [H,readMag]

#print axioms sew_is_magnetic_sum
#print axioms doubled_vanishes_iff
end
end LQG.SpinFoam.Edge
