import LQG.SpinFoam.EdgeTorusClass
import LQG.SpinFoam.ChannelCoupling

/-! Actual Haar SU₂ spin characters, not formal labels: the two-spin product
is exactly the multiplicity-one Clebsch–Gordan character sum. The same
class parametrization proves the characters are real, including half spins. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex Matrix Finset
open scoped ComplexConjugate Matrix BigOperators
noncomputable section

theorem character_torus_terms (n : ℕ) (z : ℂ) (hz : z*star z=1) :
    character n (Lightlike.SU2.torus z hz)=∑ i : Fin (n+1),z^(n-(i:ℕ))*(star z)^(i:ℕ) := by
  unfold character D
  change (Lightlike.SU2.spinMat n (Matrix.diagonal ![z,star z])).trace=_
  rw [Lightlike.SU2.spinMat_diagonal,Matrix.trace_diagonal]
  rfl

theorem character_torus (n : ℕ) (z : ℂ) (hz : z*star z=1) :
    character n (Lightlike.SU2.torus z hz)=charLaurent z n := by
  rw [character_torus_terms]
  have zne : z≠0 := by rintro rfl;simp at hz
  have hstar : star z=z⁻¹ := by apply (mul_right_inj' zne).mp;rw [hz,mul_inv_cancel₀ zne]
  apply Finset.sum_congr rfl;intro i _
  calc
    _ = z^((n-(i:ℕ):ℕ):ℤ)/z^((i:ℕ):ℤ) := by simp [hstar,div_eq_mul_inv]
    _ = _ := by rw [←zpow_sub₀ zne];congr 1;unfold characterWeight;have := i.isLt;omega

theorem real_character (n : ℕ) (g : SU2) : star (character n g)=character n g := by
  obtain ⟨h,z,hz,rfl⟩ := conjugate_torus g
  simp only [character_conjugate,character_torus_terms,star_sum,star_mul',star_pow,star_star]
  refine Fintype.sum_equiv Fin.revPerm _ _ ?_
  intro i
  change (star z)^(n-(i:ℕ))*z^(i:ℕ)=z^(n-(i.rev:ℕ))*(star z)^(i.rev:ℕ)
  have h : (i.rev:ℕ)=n-(i:ℕ) := by rw [Fin.val_rev];omega
  have h' : n-(i.rev:ℕ)=(i:ℕ) := by rw [h];have:=i.isLt;omega
  rw [h',h,mul_comm]

theorem character_fusion (a b:ℕ) (g:SU2) : character a g*character b g =
    ∑ k:Channel a b,character (sizeAt a b k) g := by
  obtain ⟨h,z,hz,rfl⟩ := conjugate_torus g
  simp only [character_conjugate,character_torus]
  exact laurent_fusion _ (by rintro rfl;simp at hz) _ _

#print axioms real_character
#print axioms character_fusion
end
end LQG.SpinFoam.Edge
