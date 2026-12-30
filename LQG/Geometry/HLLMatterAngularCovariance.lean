import LQG.Kinematics.RepairALStarGaugeSpectators
import LQG.Canonical.HLLGaugeMatrixAlgebra

/-! Finite group covariance of the actual original angular matrices
used by the §7 current coframe. Use the symmetric tensor representation
rather than treating SU(2) covariance as an independent premise. -/
namespace LQG.Geometry.HLLMatterAngularCovariance
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff
open Lightlike.SU2 (Str kron emb spinMat)
open LQG.Kinematics.ALStarGauge
open LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

theorem full_transport (n : ℕ) (g X Y : Two) (h : g*X=Y*g) :
    kron n g * full n X = full n Y * kron n g := by
  unfold full
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : kron n g = tensor (fun _ : Fin n=>g) := by
    ext s t
    simp [Lightlike.SU2.kron_apply,tensor]
  rw [he,slot,slot,tensor_mul,tensor_mul]
  congr 1
  funext j
  by_cases hj : j=i
  · simpa [oneAt,hj] using h
  · simp [oneAt,hj]

theorem small_transport (n : ℕ) (g X Y : Two) (h : g*X=Y*g) :
    spinMat n g * small n X = small n Y * spinMat n g := by
  have he : emb n*(spinMat n g*small n X)=emb n*(small n Y*spinMat n g) := by
    rw [←Matrix.mul_assoc,←Lightlike.SU2.kron_mul_emb,Matrix.mul_assoc,
      ←full_intertwine,←Matrix.mul_assoc,full_transport n g X Y h,
      Matrix.mul_assoc,Lightlike.SU2.kron_mul_emb,←Matrix.mul_assoc,full_intertwine,
      Matrix.mul_assoc]
  have hh := congrArg (fun Z : Matrix (Str n) (Fin (n+1)) ℂ => (emb n)ᴴ*Z) he
  simpa only [←Matrix.mul_assoc,Lightlike.SU2.emb_conjTranspose_mul_emb,Matrix.one_mul] using hh

private theorem place_as_tensor' (n : E → ℕ) (e : E)
    (X : Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) :
    place (dim n) e X = tensorOf n (Function.update (fun k => 1) e X) := by
  ext a b
  symm
  change ∏ k, (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k)
      (a k) (b k) = _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e),Function.update_self]
  by_cases h : ∀ k, k≠e → a k=b k
  · have he : ∏ k ∈ Finset.univ.erase e,
      (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k) (a k) (b k) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hk' := (Finset.mem_erase.mp hk).1
        rw [Function.update_of_ne hk',Matrix.one_apply,if_pos (h k hk')]
    rw [he,one_mul]
    unfold place
    exact (if_pos h).symm
  · have h' := h
    push Not at h'
    obtain ⟨k,hke,hab⟩ := h'
    have he : ∏ k ∈ Finset.univ.erase e,
      (Function.update (fun k => (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e X k) (a k) (b k) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hke,Finset.mem_univ k⟩)
        rw [Function.update_of_ne hke,Matrix.one_apply,if_neg hab]
    simp [he,place,h]

/-- Actual tensor family includes arbitrary spectator source rotations;
on the selected edge it intertwines the transformed genuine generator. -/
theorem sourceFamily_angular_transport (n : E→ℕ) (g : E→SU2) (e : E)
    (X Y : Two) (h : (g e).val*X=Y*(g e).val) :
    sourceRepFamily n g * place (dim n) e (small (n e) X) =
      place (dim n) e (small (n e) Y)*sourceRepFamily n g := by
  let f := fun j=>D (n j) (g j)
  let l := Function.update (fun k=> (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e (small (n e) X)
  let r := Function.update (fun k=> (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ)) e (small (n e) Y)
  rw [place_as_tensor',place_as_tensor']
  change tensorOf n f*tensorOf n l=tensorOf n r*tensorOf n f
  have he : (fun k=>f k*l k)=(fun k=>r k*f k) := by
    funext k
    by_cases hk : k=e
    · subst k
      simp only [l,r,f,Function.update_self]
      exact small_transport (n e) (g e).val X Y h
    · simp only [l,r,f,Function.update_of_ne hk,Matrix.mul_one,Matrix.one_mul]
  calc
    _ = tensorOf n (fun k=>f k*l k) := (tensorOf_mul n f l).symm
    _ = tensorOf n (fun k=>r k*f k) := congrArg (tensorOf n) he
    _ = _ := tensorOf_mul n r f


/-- On actual wavefunction coefficients the source action is transposed.
The reversed orientation of the intertwining equation is therefore
essential for the physical covariant current contraction. -/
theorem sourceTranspose_angular_transport (n : E→ℕ) (g : E→SU2) (e : E)
    (X Y : Two) (h : X*(g e).val=(g e).val*Y) :
    (sourceRepFamily n g)ᵀ*(place (dim n) e (small (n e) X))ᵀ =
      (place (dim n) e (small (n e) Y))ᵀ*(sourceRepFamily n g)ᵀ := by
  have he := sourceFamily_angular_transport n g e Y X h.symm
  have hh := congrArg Matrix.transpose he
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at hh
  exact hh.symm

#print axioms small_transport
#print axioms sourceFamily_angular_transport
#print axioms sourceTranspose_angular_transport
end
end LQG.Geometry.HLLMatterAngularCovariance
