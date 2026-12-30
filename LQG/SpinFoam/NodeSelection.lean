import LQG.SpinFoam.BasisIndependentSewing

/-! The actual Lorentzian vertex magnetic covector has total magnetic
weight zero. If the sum of doubled spins is odd, or any spin exceeds the
sum of the other three, the full integrated vertex vanishes for *every*
boundary direction at this tetrahedron. No saddle approximation is used. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def tor (θ : ℝ) : SU2 := Lightlike.SU2.torus (Complex.exp ((θ:ℂ)*Complex.I)) (by
  rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_add];simp [Complex.conj_ofReal])
def magneticWeight (s : Spins) (p : Ix s) : ℝ := ∑ i,((s i:ℝ)-2*(p i:ℕ))

theorem on_torus (s : Spins) (θ : ℝ) (p q : Ix s) : action s (tor θ) p q=
    if p=q then exp (↑(magneticWeight s p*θ)*Complex.I) else 0 := by
  classical
  have ht (i : Fin 4) : D (s i) (tor θ)=Matrix.diagonal fun k:Fin (s i+1) =>
      Complex.exp (↑(((s i:ℝ)-2*(k:ℕ))*θ)*Complex.I) := Lightlike.SU2.spinMat_torus_exp θ
  change (∏ i,D (s i) (tor θ) (p i) (q i))=_
  by_cases he : p=q
  · subst q;simp only [ht,Matrix.diagonal_apply_eq,if_true]
    rw [←exp_sum];congr 1
    simp only [magneticWeight,ofReal_mul,ofReal_sum,Finset.sum_mul]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ht,Matrix.diagonal_apply_ne _ hi]

theorem zero_weight {γ : ℝ} {D : Boundary} {c : ℕ} (q : Ix (localSpins D)) (hq : vertexCovector γ D c q≠0) :
    magneticWeight (localSpins D) q=0 := by
  by_contra hn
  let w:=magneticWeight (localSpins D) q
  let t:=Real.pi/w
  have H:= magnetic_gauss γ D c (tor t) q
  simp_rw [on_torus,mul_ite,mul_zero] at H
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  have hw : w*t=Real.pi := by unfold t;field_simp [show w≠0 from hn]
  change vertexCovector γ D c q*exp (↑(w*t)*Complex.I)=vertexCovector γ D c q at H
  rw [hw,Complex.exp_pi_mul_I,mul_neg_one] at H
  apply hq
  linear_combination -(1/2:ℂ)*H

theorem integer_balance {γ : ℝ} {D : Boundary} {c : ℕ} (q : Ix (localSpins D)) (hq : vertexCovector γ D c q≠0) :
    (∑ i,localSpins D i)=2*∑ i,(q i:ℕ) := by
  have H := zero_weight q hq
  unfold magneticWeight at H
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_eq_zero] at H
  exact_mod_cast H

theorem parity_forbids (γ : ℝ) (D : Boundary) (c : ℕ) (h : Odd (∑ i,localSpins D i)) (u : Directions) :
    jointValue γ D c u=0 := by
  have hc (q : Ix (localSpins D)) : vertexCovector γ D c q=0 := by
    by_contra hn
    have H := integer_balance q hn
    obtain ⟨k,hk⟩ := h
    omega
  rw [integrated_magnetic_vertex]
  exact Finset.sum_eq_zero fun q _ => by rw [show readMag _ q _=0 from hc q,zero_mul]

theorem highest_forbidden (γ : ℝ) (D : Boundary) (c : ℕ) (i : Fin 4)
    (h : (∑ j,localSpins D j)<2*localSpins D i) (q : Ix (localSpins D)) (hq : q i=0) :
    vertexCovector γ D c q=0 := by
  by_contra hn
  have H := integer_balance q hn
  have H1 : ∑ j,((q j:ℕ)+(if j=i then localSpins D i else 0))≤∑ j,localSpins D j := by
    apply Finset.sum_le_sum;intro j _
    by_cases he : j=i
    · subst j;simp [hq]
    · simp [he,Nat.lt_succ_iff.mp (q j).isLt]
  simp [Finset.sum_add_distrib] at H1
  omega

theorem polygon_forbids (γ : ℝ) (D : Boundary) (c : ℕ) (i : Fin 4)
    (h : (∑ j,localSpins D j)<2*localSpins D i) (u : Directions) : jointValue γ D c u=0 := by
  rw [←joint_rotation γ D c (u i)⁻¹ u,integrated_magnetic_vertex]
  apply Finset.sum_eq_zero;intro q _
  by_cases he : q i=0
  · rw [show readMag _ q _=0 from highest_forbidden γ D c i h q he,zero_mul]
  · apply mul_eq_zero_of_right
    unfold coherentBasis
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change LQG.Kinematics.Graph.Spin.D (localSpins D i) ((u i)⁻¹*u i) (q i) 0=0
    simp only [inv_mul_cancel]
    have hd : LQG.Kinematics.Graph.Spin.D (localSpins D i) 1=1 := congrArg Subtype.val ((Lightlike.SU2.spinRep (localSpins D i)).map_one)
    rw [hd,Matrix.one_apply_ne he]

#print axioms integer_balance
#print axioms parity_forbids
#print axioms polygon_forbids
end
end LQG.SpinFoam.Edge
