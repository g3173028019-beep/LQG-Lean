import LQG.SpinFoam.RepairPhysicalInvariantMarginal
import LQG.SpinFoam.RepairRotatedPhysicalCarrier
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual crossed one-leg marginal of the genuine normalized
four-leg invariant cap. Distinct cap tags give orthogonal magnetic
slices for each fixed h-leg vector; this is the missing input to
the all-output finite cap compression (7). -/
namespace LQG.SpinFoam.Edge
open Complex Matrix Finset MeasureTheory
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 250000
attribute [local irreducible] D action

def crossMarginal (s : Spins) (v w : intertwinerSpace s) : Matrix (FirstIx s) (FirstIx s) ℂ :=
  asRow s v.val * (asRow s w.val)ᴴ

theorem cross_marginal_fixed (s : Spins) (v w : intertwinerSpace s) (g : SU2) :
    D (s 0) g * crossMarginal s v w * (D (s 0) g)ᴴ = crossMarginal s v w := by
  let A:=D (s 0) g*asRow s v.val
  let B:=D (s 0) g*asRow s w.val
  let U:=(restAction s g)ᵀ
  have ha : A*U=asRow s v.val := actualInvariantRow s v g
  have hb : B*U=asRow s w.val := actualInvariantRow s w g
  have hu : U*Uᴴ=1 := transpose_rest_unitary s g
  change D (s 0) g*(asRow s v.val*(asRow s w.val)ᴴ)*(D (s 0) g)ᴴ = _
  calc
    _ = A*Bᴴ := by simp only [A,B,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (A*(U*Uᴴ))*Bᴴ := by rw [hu,Matrix.mul_one]
    _ = (A*U)*(B*U)ᴴ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [ha,hb]; rfl

theorem cross_marginal_scalar (s : Spins) (v w : intertwinerSpace s) :
    crossMarginal s v w = ((crossMarginal s v w).trace/((s 0:ℂ)+1)) • 1 := by
  have ht : twirl (crossMarginal s v w)=crossMarginal s v w := by
    ext i j
    change (∫g,conjugate (crossMarginal s v w) g i j ∂H)=_
    have h(g:SU2):conjugate (crossMarginal s v w) g=crossMarginal s v w :=
      cross_marginal_fixed s v w g
    simp_rw [h]
    simp
  exact ht.symm.trans (twirl_diagonal _)

theorem cross_marginal_trace (s : Spins) (v w : intertwinerSpace s) :
    (crossMarginal s v w).trace=∑p : Ix s,v.val p*conj (w.val p) := by
  unfold crossMarginal Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,asRow,Matrix.of_apply,Complex.star_def]
  rw [←Fintype.sum_prod_type (f:=fun q:FirstIx s×RestIx s=>
    v.val (Fin.cons q.1 q.2)*conj (w.val (Fin.cons q.1 q.2)))]
  let e := Fin.consEquiv (fun i:Fin 4=>Fin (s i+1))
  exact Fintype.sum_equiv e _ _ (fun q=>rfl)

private theorem euclid_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    (A*B).toEuclideanLin=A.toEuclideanLin.comp B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun K ℂ).toBasis (EuclideanSpace.basisFun J ℂ).toBasis
    (EuclideanSpace.basisFun I ℂ).toBasis A B

private theorem euclid_one {I : Type*} [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℂ).toEuclideanLin=LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.toLin_one]

def capSlice (s : Spins) (v : intertwinerSpace s) (u : EuclideanSpace ℂ (FirstIx s)) :
    EuclideanSpace ℂ (RestIx s) := (asRow s v.val)ᴴ.toEuclideanLin u

theorem capSlice_inner (s : Spins) (v w : intertwinerSpace s)
    (u z : EuclideanSpace ℂ (FirstIx s)) :
    inner ℂ (capSlice s v u) (capSlice s w z) =
      ((∑p : Ix s,v.val p*conj (w.val p))/((s 0:ℂ)+1)) * inner ℂ u z := by
  unfold capSlice
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_left]
  change inner ℂ u ((asRow s v.val).toEuclideanLin ((asRow s w.val)ᴴ.toEuclideanLin z))=_
  rw [←LinearMap.comp_apply,←euclid_mul]
  change inner ℂ u ((crossMarginal s v w).toEuclideanLin z)=_
  rw [cross_marginal_scalar,cross_marginal_trace,map_smul,LinearMap.smul_apply,euclid_one,LinearMap.id_apply,inner_smul_right]

def normalizedCapSlice (s : Spins) (v : intertwinerSpace s)
    (u : EuclideanSpace ℂ (FirstIx s)) : EuclideanSpace ℂ (RestIx s) :=
  (Real.sqrt ((s 0:ℝ)+1):ℂ) • capSlice s v u

theorem normalizedCapSlice_inner (s : Spins) (v w : intertwinerSpace s)
    (u z : EuclideanSpace ℂ (FirstIx s)) :
    inner ℂ (normalizedCapSlice s v u) (normalizedCapSlice s w z) =
      (∑p : Ix s,v.val p*conj (w.val p))* inner ℂ u z := by
  have hs : (Real.sqrt ((s 0:ℝ)+1):ℂ)*(Real.sqrt ((s 0:ℝ)+1):ℂ)=((s 0:ℂ)+1) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : 0≤(s 0:ℝ)+1)
  have hn : ((s 0:ℂ)+1)≠0 := by exact_mod_cast (show (s 0:ℝ)+1≠0 by positivity)
  simp only [normalizedCapSlice,inner_smul_left,inner_smul_right,Complex.conj_ofReal,capSlice_inner]
  rw [←mul_assoc,hs]
  field_simp

theorem actual_normalized_cap_isometry (s : Spins) (v : intertwinerSpace s)
    (hv : ∑p : Ix s,v.val p*conj (v.val p)=1) (u : EuclideanSpace ℂ (FirstIx s)) :
    ‖normalizedCapSlice s v u‖=‖u‖ := by
  have h := normalizedCapSlice_inner s v v u u
  rw [hv,one_mul] at h
  have he := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast he)

theorem actual_cap_tag_orthonormal {B : Type*} [Fintype B] [DecidableEq B] (s : Spins)
    (caps : B→intertwinerSpace s)
    (hc : ∀ b d,∑p : Ix s,(caps b).val p*conj ((caps d).val p)=if b=d then 1 else 0)
    (u : EuclideanSpace ℂ (FirstIx s)) (hu : ‖u‖=1) :
    Orthonormal ℂ (fun b=>normalizedCapSlice s (caps b) u) := by
  rw [orthonormal_iff_ite]
  intro b d
  rw [normalizedCapSlice_inner,hc]
  by_cases h : b=d
  · simp [h,inner_self_eq_norm_sq_to_K,hu]
  · simp [h]

#print axioms cross_marginal_scalar
#print axioms normalizedCapSlice_inner
#print axioms actual_normalized_cap_isometry
#print axioms actual_cap_tag_orthonormal
end
end LQG.SpinFoam.Edge
