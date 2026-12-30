import LQG.Canonical.HLLVectorColumnNelson
import LQG.Canonical.HLLActualJointVectorSquare

/-! The literal original HLL vector square (including the 1/4
coefficient) is the square of the genuine finite-column operator
constructed from the original HLL words. This applies the universal
Nelson analytic-vector square consequence to their actual growth. -/
namespace LQG.Canonical.HLLActualVectorSquareMain
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open HLLNativeFiniteWords ReducedDustSpinCore HLLVectorWordGrowth HLLVectorColumnNelson
open HLLActualGaussSpinCore HLLActualHolonomyBandGrowth HLLActualHaarHolonomyWord
open HLLActualCoreGaugeAction HLLActualCloverCovariance HLLActualVertexVolumeGauge
open HLLOriginalPositiveRealization HLLOriginalScalarGauge HLLActualJointVectorSquare
open HLLClosedGraphCutLimit HLLGaussSquareClosure
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {b : HilbertBasis I ℂ H} (cap : I→ℕ)

theorem word_eq {A B : Word b} (hf : A.forward=B.forward) (hb : A.backward=B.backward) : A=B := by
  cases A; cases B; simp_all

theorem zero_comp (A : Word b) : comp A (zero b)=zero b := by
  apply word_eq <;> simp [comp,zero,HLLNativeFiniteWords.scale]

theorem comp_zero (A : Word b) : comp (zero b) A=zero b := by
  apply word_eq <;> simp [comp,zero,HLLNativeFiniteWords.scale]

theorem diag_right (A : WordMat b) (W : Word b) (i j : Fin 2) :
    matMul A (diagW W) i j=comp (A i j) W := by
  apply word_eq
  · change (∑ k : Fin 2,(comp (A i k) (diagW W k j)).forward)=_
    rw [Finset.sum_eq_single j]
    · simp [diagW]
    · intro k _ h; simp [diagW,h,comp,zero,HLLNativeFiniteWords.scale]
    · simp
  · change (∑ k : Fin 2,(comp (A i k) (diagW W k j)).backward)=_
    rw [Finset.sum_eq_single j]
    · simp [diagW]
    · intro k _ h; simp [diagW,h,comp,zero,HLLNativeFiniteWords.scale]
    · simp

theorem diag_left (A : WordMat b) (W : Word b) (i j : Fin 2) :
    matMul (diagW W) A i j=comp W (A i j) := by
  apply word_eq
  · change (∑ k : Fin 2,(comp (diagW W i k) (A k j)).forward)=_
    rw [Finset.sum_eq_single i]
    · simp [diagW]
    · intro k _ h; simp [diagW,Ne.symm h,comp,zero,HLLNativeFiniteWords.scale]
    · simp
  · change (∑ k : Fin 2,(comp (diagW W i k) (A k j)).backward)=_
    rw [Finset.sum_eq_single i]
    · simp [diagW]
    · intro k _ h; simp [diagW,Ne.symm h,comp,zero,HLLNativeFiniteWords.scale]
    · simp

theorem diag_difference (A : WordMat b) (W : Word b) (i j : Fin 2) :
    matSub (matMul A (diagW W)) (matMul (diagW W) A) i j=comm (A i j) W := by
  rw [matSub,diag_right,diag_left,HLLNativeFiniteWords.comm]

theorem comm_swap (A B : Word b) : comm B A=HLLNativeFiniteWords.scale (-1) (comm A B) := by
  apply word_eq <;> apply LinearMap.ext <;> intro x <;>
    simp only [HLLNativeFiniteWords.comm,HLLNativeFiniteWords.sub,HLLNativeFiniteWords.add,
      HLLNativeFiniteWords.scale,HLLNativeFiniteWords.comp,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,
      star_neg,star_one,neg_one_smul] <;> abel

theorem adj_comm_swap (A W : Word b) (h : W.backward=W.forward) :
    comm (adj A) W=adj (comm W A) := by
  apply word_eq <;> simp [HLLNativeFiniteWords.comm,sub,add,HLLNativeFiniteWords.scale,comp,adj,h]

theorem comm_other_side {W A : Word b} (h : Growth cap 1 (comm W A)) :
    Growth cap 1 (comm A W) := by
  rw [comm_swap W A]
  exact growth_scale cap h _

theorem half_square (D : Fin 3→Word b) :
    sumW (fun i=>comp (adj (HLLNativeFiniteWords.scale (1/2) (D i))) (HLLNativeFiniteWords.scale (1/2) (D i))) =
      HLLNativeFiniteWords.scale (1/4) (sumW (fun i=>comp (adj (D i)) (D i))) := by
  apply word_eq <;> apply LinearMap.ext <;> intro x <;>
    simp [comp,adj,HLLNativeFiniteWords.scale,sumW,LinearMap.sum_apply,LinearMap.smul_apply,
      map_smul,smul_smul,Finset.smul_sum] <;> norm_num

variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V] (Γ : Graph V E)

theorem step_comm_growth {v w : V} (s : Γ.Step v w) (W : Word (basis E))
    (hW : W.backward=W.forward)
    (hroot : ∀ (f : E) (i j : Fin 2),Growth rawCap 1 (comm W (entryWord f i j)))
    (i j : Fin 2) : Growth rawCap 1 (comm (stepWord Γ s i j) W) := by
  cases s with
  | fwd e => exact comm_other_side rawCap (hroot e i j)
  | bwd e =>
    change Growth rawCap 1 (comm (adj (entryWord e j i)) W)
    rw [adj_comm_swap _ W hW]
    exact growth_adj rawCap (hroot e j i)

theorem vertex_vector_coframe (C : Clover Γ) (v : V) (W : Word (basis E))
    (hW : W.backward=W.forward)
    (hroot : ∀ (f : E) (i j : Fin 2),Growth rawCap 1 (comm W (entryWord f i j)))
    (d : Dir) :
    MatGrowth rawCap 1 (matSub (matMul (hiC Γ C v d) (diagW W)) (matMul (diagW W) (hiC Γ C v d))) := by
  intro i j
  rw [diag_difference]
  exact step_comm_growth Γ (C.step v d).rev W hW hroot i j

theorem original_vector_growth (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (hroot : ∀ (f : E) (i j : Fin 2),Growth rawCap 1 (comm (actualVolume Γ T p v) (entryWord f i j)))
    (a : Fin 3) : Growth rawCap 1 (vectorRaw Γ C T p v a) :=
  actual_vector_growth Γ C v (actualVolume Γ T p v) a p.beta p.kappa p.lp2
    (vertex_vector_coframe Γ C v _ rfl hroot)

theorem original_full_vector_square_esa (nelson : NelsonColumnSquare (basis E) (Fin 3))
    (C : Clover Γ) (T : VertexTangents Γ) (p : Params) (v : V)
    (hroot : ∀ (f : E) (i j : Fin 2),Growth rawCap 1 (comm (actualVolume Γ T p v) (entryWord f i j))) :
    IsSelfAdjoint (T0 (basis E) (vectorSquare Γ C T p v)).closure := by
  let W : Fin 3→Word (basis E) := fun a=>HLLNativeFiniteWords.scale (1/2) (vectorRaw Γ C T p v a)
  have hh : IsSelfAdjoint (T0 (basis E) (sumW (fun i=>comp (adj (W i)) (W i)))).closure :=
    column_square_esa rawCap nelson W (fun a=>growth_scale rawCap (original_vector_growth Γ C T p v hroot a) _)
  rw [show sumW (fun i=>comp (adj (W i)) (W i))=vectorSquare Γ C T p v from half_square (vectorRaw Γ C T p v)] at hh
  exact hh

#print axioms half_square
#print axioms original_full_vector_square_esa
end
end LQG.Canonical.HLLActualVectorSquareMain
