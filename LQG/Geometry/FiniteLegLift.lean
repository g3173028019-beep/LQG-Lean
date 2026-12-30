import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace LQG.Geometry.FiniteLegLift
noncomputable section
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : ι → Type) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
abbrev Basis := ∀ i, d i

def place (i : ι) (M : Matrix (d i) (d i) ℂ) : Matrix (Basis d) (Basis d) ℂ :=
 fun a b => if ∀ k, k≠i → a k=b k then M (a i) (b i) else 0

theorem fibre_sum (i : ι) (a : Basis d) (G : Basis d → ℂ) :
    ∑ b : Basis d, (if ∀ k, k≠i → a k=b k then G b else 0) =
      ∑ c : d i, G (Function.update a i c) := by
  rw [← sum_filter]
  have hF : (univ.filter fun b : Basis d => ∀ k, k≠i → a k=b k) =
      univ.image (fun c : d i => Function.update a i c) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      refine ⟨b i, funext fun k => ?_⟩
      by_cases hk : k=i
      · subst k; simp
      · rw [Function.update_of_ne hk]
        exact h k hk
    · rintro ⟨c,rfl⟩ k hk
      rw [Function.update_of_ne hk]
  rw [hF,sum_image]
  intro c _ e _ h
  simpa using congrFun h i

theorem action (i : ι) (M : Matrix (d i) (d i) ℂ) (v : Basis d→ℂ) (a : Basis d) :
    (place d i M *ᵥ v) a = ∑ c : d i, M (a i) c * v (Function.update a i c) := by
  unfold mulVec dotProduct
  simp only [place,ite_mul,zero_mul]
  rw [fibre_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Function.update_self]

theorem commuting (i j : ι) (h : i ≠ j) (A : Matrix (d i) (d i) ℂ) (B : Matrix (d j) (d j) ℂ) :
     place d i A * place d j B = place d j B * place d i A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext a
  simp only [← mulVec_mulVec,action]
  simp only [Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [Function.update_comm h]
  ring

theorem herm_lift (i : ι) (A : Matrix (d i) (d i) ℂ) (h : Aᴴ=A) :
    (place d i A)ᴴ=place d i A := by
  ext a b
  have hx : (∀ k, k≠i → a k=b k) ↔ (∀ k, k≠i → b k=a k) :=
     ⟨fun h k hk => (h k hk).symm,fun h k hk => (h k hk).symm⟩
  simp only [conjTranspose_apply,place]
  by_cases hp : ∀ k, k≠i → a k=b k
  · simp only [if_pos hp,if_pos (hx.mp hp)]
    exact congrFun (congrFun h (a i)) (b i)
  · have hp' : ¬ (∀ k, k≠i → b k=a k) := fun h' => hp (hx.mpr h')
    simp [hp,hp']

theorem conjugate_lift (i : ι) (A : Matrix (d i) (d i) ℂ) (r : ℝ)
    (h : A.map (starRingEnd ℂ)=(r:ℂ) • A) :
    (place d i A).map (starRingEnd ℂ) = (r:ℂ) • place d i A := by
  ext a b
  simp only [Matrix.map_apply,Matrix.smul_apply,place,smul_eq_mul]
  split_ifs with hp
  · exact congrFun (congrFun h (a i)) (b i)
  · simp

#print axioms fibre_sum
#print axioms action
#print axioms commuting
#print axioms herm_lift
#print axioms conjugate_lift
end
end LQG.Geometry.FiniteLegLift
