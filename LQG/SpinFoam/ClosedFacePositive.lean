import LQG.SpinFoam.InternalTriangleSum
import LQG.SpinFoam.ZeroSpinSewing

/-! The finite internal state sum is not vacuous: for external zero labels
the doubled two-tetrahedron amplitude is |V₀|²>0, independent of γ,
the arbitrary dual crossing phase, and all boundary coherent directions. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Finset
open scoped ComplexConjugate BigOperators
noncomputable section

theorem allzero_double (γ:ℝ) (D:Boundary) (hD:∀ e,D.twoSpin e=0) (c:ℕ) :
    twoTetraSew γ D D c c rfl rfl=↑((∫ G,radialVertex G ∂gaugeHaar)^2) := by
  let R:=∫ G,radialVertex G ∂gaugeHaar
  let b:=(-1:ℂ)^c*unitFacePhase γ^(Fintype.card Face)
  have hv (uv:Directions×Directions) : doubleValue γ D c uv=b*(R:ℝ) :=
    zero_vertex_phase γ (atJoint (secondJoint D uv.2) uv.1) hD c
  have hb : ‖b‖=1 := by simp [b,norm_mul,norm_pow,unitFacePhase_norm]
  have hprod : conj (b*(R:ℝ))*(b*(R:ℝ))=(↑(R^2):ℂ) := by
    rw [←normSq_eq_conj_mul_self,map_mul,normSq_eq_norm_sq b,hb,normSq_ofReal];push_cast;ring
  have w0 : weights (localSpins D)=1 := by simp [weights,localSpins,hD]
  have w1 : weights (secondSpins D)=1 := by simp [weights,secondSpins,hD]
  letI : IsProbabilityMeasure doubleMeasure:=by unfold doubleMeasure;infer_instance
  unfold twoTetraSew
  simp only [hv,hprod,w0,w1,one_mul]
  simp [R]

theorem allzero_internal_positive (γ:ℝ) (D:Boundary) (hD:∀ e,D.twoSpin e=0) (c:ℕ) :
    0<(∑' n:ℕ,triangleTerm γ D D c c rfl rfl (fun n=>(n:ℂ)+1) n).re := by
  have hs : outerAtZero D=0 := by simp [outerAtZero,localSpins,hD]
  have hd : ∀ e,(relabel D 0).twoSpin e=0 := fun e=>by simp [relabel,hD]
  rw [standard_face_state_sum,hs]
  simp only [zero_add,Finset.range_one,Finset.sum_singleton,triangleTerm,Nat.cast_zero,zero_add,one_mul,
    allzero_double γ (relabel D 0) hd c,ofReal_re]
  exact sq_pos_of_pos (radial_integral_positive γ D hD)

#print axioms allzero_double
#print axioms allzero_internal_positive
end
end LQG.SpinFoam.Edge
