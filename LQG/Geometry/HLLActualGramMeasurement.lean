import LQG.Geometry.ActualVolume
import LQG.Geometry.WedgeFlux
import LQG.Geometry.HLLChronologicalMeasurement
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! Actual finite Peter-Weyl angular bins of the HLL normalized centered
flux-Gram and AL volume meters. The spin block is genuine (six original
outgoing angular momenta), not an abstract commuting replacement. -/
namespace LQG.Geometry.HLLActualGramMeasurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.FiniteLegGauss
open LQG.Geometry.WedgeFlux
noncomputable section

abbrev Colors := Fin 6 → ℕ
abbrev StarMat (n : Colors) := Mat (SpinBasis n)
def plusArm (i : Fin 3) : Fin 6 := ⟨2*i.val, by omega⟩
def minusArm (i : Fin 3) : Fin 6 := ⟨2*i.val+1, by omega⟩

/-- Actual oriented centered flux, with its physical normalization c
(including the centered half difference and the material face area). -/
def centered (n : Colors) (c : ℝ) (i : Fin 3) (a : Axis) : StarMat n :=
  (c:ℂ) • (geomLegs n (plusArm i) a-geomLegs n (minusArm i) a)

def gram (n : Colors) (c : ℝ) (i j : Fin 3) : StarMat n :=
  ((1/2:ℝ):ℂ) • (dot (centered n c i) (centered n c j)+dot (centered n c j) (centered n c i))

theorem centered_herm (n : Colors) (c : ℝ) (i : Fin 3) (a : Axis) :
    (centered n c i a)ᴴ = centered n c i a := by
  simp [centered,conjTranspose_smul,conjTranspose_sub,legs_herm]

theorem centered_rot (n : Colors) (c : ℝ) (i : Fin 3) (a b : Axis) :
    br (∑ e,geomLegs n e a) (centered n c i b)=rot a b (centered n c i) := by
  have h (k : Fin 6) (a b : Axis) :
      br (∑ e,geomLegs n e a) (geomLegs n k b)=rot a b (geomLegs n k) :=
    total_br (dim n) (fun l=>LQG.Geometry.SpinParity.localSpin (n l)) (fun l=>local_lie (n l)) k a b
  simp only [centered,br,smul_mul_assoc,mul_smul_comm,←smul_sub]
  change (c:ℂ) • br (∑ e,geomLegs n e a) (geomLegs n (plusArm i) b-geomLegs n (minusArm i) b) = _
  rw [br_sub,h,h]
  cases a <;> cases b <;> simp only [rot,centered,smul_sub,smul_smul,smul_neg,smul_zero,sub_zero,neg_sub,mul_comm] <;> abel

theorem gram_herm (n : Colors) (c : ℝ) (i j : Fin 3) :
    (gram n c i j).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [gram,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,dot,centered_herm]
  simp
  abel

theorem gram_sym (n : Colors) (c : ℝ) (i j : Fin 3) :
    gram n c i j=gram n c j i := by simp [gram,add_comm]

theorem gram_commutes (n : Colors) (c : ℝ) (i j : Fin 3) (a : Axis) :
    Commute (gram n c i j) (∑ e,geomLegs n e a) := by
  let G (b:Axis) := ∑ e,geomLegs n e b
  have h₁ := dot_invariant (centered n c i) (centered n c j)
    G (centered_rot n c i) (centered_rot n c j) a
  have h₂ := dot_invariant (centered n c j) (centered n c i)
    G (centered_rot n c j) (centered_rot n c i) a
  have hh : br (G a) (gram n c i j)=0 := by
    unfold gram
    simp only [br,mul_smul_comm,smul_mul_assoc,←smul_sub]
    change ((1/2:ℝ):ℂ) • br (G a) (_+_)=0
    rw [br_add,h₁,h₂,add_zero,smul_zero]
  exact (sub_eq_zero.mp hh).symm

/-- Arbitrary finite spectral bins commute with the true Gauss action
even though two different flux Gram operators need not commute. -/
theorem gram_function_gauss (n : Colors) (c : ℝ) (i j : Fin 3)
    (f : ℝ→ℝ) (v : SpinBasis n→ℂ) (hv : gauss (geomLegs n) v) :
    gauss (geomLegs n) (cfc f (gram n c i j)*ᵥv) := by
  intro a
  have hp := (gram_commutes n c i j a).cfc_real f
  rw [mulVec_mulVec,← hp.eq,← mulVec_mulVec,hv a,mulVec_zero]

section Spectral
variable {m : Type} [Fintype m] [DecidableEq m]
def goodMask (a d r : ℝ) : ℝ := if |r-a|<d then 1 else 0
def badMask (a d r : ℝ) : ℝ := if |r-a|<d then 0 else 1
def goodMatrix (A : Mat m) (a d : ℝ) : Mat m := cfc (goodMask a d) A
def badMatrix (A : Mat m) (a d : ℝ) : Mat m := cfc (badMask a d) A
def action (A : Mat m) (v : EuclideanSpace ℂ m) : EuclideanSpace ℂ m := A.toEuclideanLin v

theorem eigen_action (A : Mat m) (hA : A.IsHermitian) (j : m) :
    action A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j:ℂ) • hA.eigenvectorBasis j := by
  apply PiLp.ext
  intro i
  exact congrFun (hA.mulVec_eigenvectorBasis j) i

theorem cfc_action (A : Mat m) (hA : A.IsHermitian) (f : ℝ→ℝ) (j : m) :
    action (cfc f A) (hA.eigenvectorBasis j) =
      (f (hA.eigenvalues j):ℂ) • hA.eigenvectorBasis j := by
  apply PiLp.ext
  intro i
  have h := LQG.Geometry.ALVolumeSpectral.function_on_eigen A hA f
    (hA.eigenvectorBasis j) (hA.eigenvalues j) (hA.mulVec_eigenvectorBasis j)
  simpa [action, hA.cfc_eq] using congrFun h i

theorem repr_action (A : Mat m) (hA : A.IsHermitian) (f : ℝ→ℝ)
    (v : EuclideanSpace ℂ m) (j : m) :
    hA.eigenvectorBasis.repr (action (cfc f A) v) j =
      (f (hA.eigenvalues j):ℂ) * hA.eigenvectorBasis.repr v j := by
  have he (i : m) : (cfc f A).toEuclideanLin (hA.eigenvectorBasis i) =
      (f (hA.eigenvalues i):ℂ) • hA.eigenvectorBasis i := cfc_action A hA f i
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr v]
  simp only [action,map_sum,map_smul,he]
  simp [smul_smul,OrthonormalBasis.repr_apply_apply,Pi.single_apply,mul_comm]

theorem repr_A (A : Mat m) (hA : A.IsHermitian)
    (v : EuclideanSpace ℂ m) (j : m) :
    hA.eigenvectorBasis.repr (action A v) j =
      (hA.eigenvalues j:ℂ) * hA.eigenvectorBasis.repr v j := by
  have he (i : m) : A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i:ℂ) • hA.eigenvectorBasis i := eigen_action A hA i
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr v]
  simp only [action,map_sum,map_smul,he]
  simp [smul_smul,OrthonormalBasis.repr_apply_apply,Pi.single_apply,mul_comm]

theorem norm_sq_repr (A : Mat m) (hA : A.IsHermitian) (v : EuclideanSpace ℂ m) :
    ‖v‖^2=∑ j, ‖hA.eigenvectorBasis.repr v j‖^2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map v,PiLp.norm_sq_eq_of_L2]

/-- Exact spectral Chebyshev bound on the actual Hilbert-space matrix
action. The squared norm is the true Peter-Weyl block norm. -/
theorem bad_norm_estimate (A : Mat m) (hA : A.IsHermitian)
    (v : EuclideanSpace ℂ m) (a d : ℝ) (hd : 0<d) :
    d^2*‖action (badMatrix A a d) v‖^2 ≤ ‖action A v-(a:ℂ) • v‖^2 := by
  rw [norm_sq_repr A hA (action (badMatrix A a d) v),
    norm_sq_repr A hA (action A v-(a:ℂ) • v),mul_sum]
  apply sum_le_sum
  intro j _
  rw [badMatrix, repr_action, norm_mul, mul_pow, map_sub, map_smul]
  change _ ≤ ‖hA.eigenvectorBasis.repr (action A v) j-(a:ℂ)*hA.eigenvectorBasis.repr v j‖^2
  rw [repr_A]
  rw [← sub_mul,norm_mul,mul_pow,← Complex.ofReal_sub,Complex.norm_real]
  unfold badMask
  split_ifs with hj
  · simp; positivity
  · simp only [Complex.ofReal_one,norm_one,one_pow,one_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd.le (le_of_not_gt hj) 2) (sq_nonneg _)


theorem good_idempotent (A : Mat m) (hA : A.IsHermitian) (a d : ℝ)
    (v : EuclideanSpace ℂ m) :
    action (goodMatrix A a d) (action (goodMatrix A a d) v) =
      action (goodMatrix A a d) v := by
  apply hA.eigenvectorBasis.repr.injective
  apply PiLp.ext
  intro j
  change hA.eigenvectorBasis.repr _ j = hA.eigenvectorBasis.repr _ j
  simp only [goodMatrix,repr_action,goodMask]
  split_ifs <;> simp

theorem good_bad_complement (A : Mat m) (hA : A.IsHermitian) (a d : ℝ)
    (v : EuclideanSpace ℂ m) :
    action (badMatrix A a d) v = v-action (goodMatrix A a d) v := by
  apply hA.eigenvectorBasis.repr.injective
  apply PiLp.ext
  intro j
  change hA.eigenvectorBasis.repr _ j = hA.eigenvectorBasis.repr _ j
  rw [map_sub]
  change hA.eigenvectorBasis.repr _ j =
    hA.eigenvectorBasis.repr v j-hA.eigenvectorBasis.repr _ j
  simp only [goodMatrix,badMatrix,repr_action,goodMask,badMask]
  split_ifs <;> simp

def goodSubspace (A : Mat m) (a d : ℝ) : Submodule ℂ (EuclideanSpace ℂ m) :=
  LinearMap.range (goodMatrix A a d).toEuclideanLin

/-- This is the actual orthogonal projection, not an extra spectral
identity assumed about the defined finite quantum matrix. -/
theorem actual_good_projection (A : Mat m) (hA : A.IsHermitian) (a d : ℝ)
    (v : EuclideanSpace ℂ m) :
    (goodSubspace A a d).starProjection v = action (goodMatrix A a d) v := by
  have hP : (goodMatrix A a d).IsHermitian := (IsSelfAdjoint.cfc (a:=A) (f:=goodMask a d)).isHermitian
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff).2 hP
  apply (goodSubspace A a d).eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨v,rfl⟩
  · intro w hw
    obtain ⟨z,rfl⟩ := hw
    change inner ℂ (v-action (goodMatrix A a d) v) ((goodMatrix A a d).toEuclideanLin z)=0
    rw [← hsym]
    change inner ℂ ((goodMatrix A a d).toEuclideanLin (v-action (goodMatrix A a d) v)) z=0
    rw [map_sub]
    change inner ℂ (action (goodMatrix A a d) v-action (goodMatrix A a d) (action (goodMatrix A a d) v)) z=0
    rw [good_idempotent A hA,sub_self,inner_zero_left]

def chronologicalBin (A : Mat m) (a d : ℝ)
    (U : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m) :
    LQG.Geometry.HLLChronologicalMeasurement.Bin (EuclideanSpace ℂ m) :=
  ⟨U,goodSubspace A a d,inferInstance⟩

theorem actual_bin_bad_square (A : Mat m) (hA : A.IsHermitian)
    (a d : ℝ) (hd : 0<d) (U : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m)
    (v : EuclideanSpace ℂ m) :
    d^2*‖LQG.Geometry.HLLChronologicalMeasurement.good (chronologicalBin A a d U) v-v‖^2 ≤
      ‖action A v-(a:ℂ) • v‖^2 := by
  change d^2*‖(goodSubspace A a d).starProjection v-v‖^2≤_
  rw [actual_good_projection A hA]
  have h := bad_norm_estimate A hA v a d hd
  rw [good_bad_complement A hA] at h
  simpa [norm_sub_rev] using h

#print axioms actual_good_projection
#print axioms actual_bin_bad_square

end Spectral

theorem actual_gram_bad (n : Colors) (c : ℝ) (i j : Fin 3)
    (v : EuclideanSpace ℂ (SpinBasis n)) (a d : ℝ) (hd : 0<d) :
    d^2*‖action (badMatrix (gram n c i j) a d) v‖^2 ≤
      ‖action (gram n c i j) v-(a:ℂ) • v‖^2 :=
  bad_norm_estimate _ (gram_herm n c i j) _ _ _ hd

theorem actual_volume_bad (κ : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (v : EuclideanSpace ℂ (SpinBasis n)) (a d : ℝ) (hd : 0<d) :
    d^2*‖action (badMatrix (LQG.Geometry.ActualVolume.Vop κ n T) a d) v‖^2 ≤
      ‖action (LQG.Geometry.ActualVolume.Vop κ n T) v-(a:ℂ) • v‖^2 := by
  apply bad_norm_estimate _ _ _ _ _ hd
  simpa using (LQG.Geometry.ActualVolume.V_positive κ n T).isHermitian


theorem actual_gram_bin_bad_square (n : Colors) (c : ℝ) (i j : Fin 3)
    (a d : ℝ) (hd : 0<d)
    (U : EuclideanSpace ℂ (SpinBasis n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinBasis n))
    (v : EuclideanSpace ℂ (SpinBasis n)) :
    d^2*‖LQG.Geometry.HLLChronologicalMeasurement.good
      (chronologicalBin (gram n c i j) a d U) v-v‖^2 ≤
      ‖action (gram n c i j) v-(a:ℂ) • v‖^2 :=
  actual_bin_bad_square _ (gram_herm n c i j) _ _ hd U v

theorem actual_volume_bin_bad_square (κ : ℝ) (n : Colors)
    (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (a d : ℝ) (hd : 0<d)
    (U : EuclideanSpace ℂ (SpinBasis n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinBasis n))
    (v : EuclideanSpace ℂ (SpinBasis n)) :
    d^2*‖LQG.Geometry.HLLChronologicalMeasurement.good
      (chronologicalBin (LQG.Geometry.ActualVolume.Vop κ n T) a d U) v-v‖^2 ≤
      ‖action (LQG.Geometry.ActualVolume.Vop κ n T) v-(a:ℂ) • v‖^2 := by
  apply actual_bin_bad_square _ _ _ _ hd U v
  simpa using (LQG.Geometry.ActualVolume.V_positive κ n T).isHermitian

theorem actual_volume_bin_gauss (κ : ℝ) (n : Colors)
    (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (f : ℝ→ℝ) (v : SpinBasis n→ℂ) (hv : gauss (geomLegs n) v) :
    gauss (geomLegs n) (cfc f (LQG.Geometry.ActualVolume.Vop κ n T)*ᵥv) := by
  intro a
  have h := raw_invariant (geomLegs n) (fun b => ∑ k, geomLegs n k b)
    (fun b i c=>total_br (dim n) (fun k=>LQG.Geometry.SpinParity.localSpin (n k)) (fun k=>local_lie (n k)) i b c)
    triples (orientation T) a
  change br (∑ k, geomLegs n k a) (actualQ n T)=0 at h
  rw [br,sub_eq_zero] at h
  have hc : Commute (actualQ n T) (∑ k,geomLegs n k a) := h.symm
  have hp := (hc.cfc_real (LQG.Geometry.ActualVolume.shape κ)).cfc_real f
  change Commute (cfc f (LQG.Geometry.ActualVolume.Vop κ n T)) (∑ k,geomLegs n k a) at hp
  rw [mulVec_mulVec,←hp.eq,←mulVec_mulVec,hv a,mulVec_zero]

#print axioms actual_gram_bin_bad_square
#print axioms actual_volume_bin_bad_square
#print axioms actual_volume_bin_gauss

#print axioms centered_rot
#print axioms gram_herm
#print axioms gram_function_gauss
#print axioms actual_gram_bad
#print axioms actual_volume_bad
end
end LQG.Geometry.HLLActualGramMeasurement
