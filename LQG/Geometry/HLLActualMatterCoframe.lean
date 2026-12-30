import LQG.Geometry.HLLActualGramMeasurement
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Original HLL regular coframe meter from normalized six-arm angular
momentum, with the actual AL spectral inverse-volume calibration.
No strict inverse output-volume domain is assumed. -/
namespace LQG.Geometry.HLLActualMatterCoframe
open Matrix Finset
open scoped ComplexOrder MatrixOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALGauss LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.FiniteLegGauss
open LQG.Geometry.ActualVolume LQG.Geometry.WedgeFlux
open LQG.Geometry.HLLActualGramMeasurement
noncomputable section

theorem centered_commute (n : Colors) (c : ℝ) (i j : Fin 3) (hij : i≠j) (a b : Axis) :
    Commute (centered n c i a) (centered n c j b) := by
  have hpp : plusArm i≠plusArm j := by
    intro h
    apply hij
    have h' := congrArg Fin.val h
    apply Fin.ext
    simp [plusArm] at h'
    omega
  have hmm : minusArm i≠minusArm j := by
    intro h
    apply hij
    have h' := congrArg Fin.val h
    apply Fin.ext
    simp [minusArm] at h'
    omega
  have hpm : plusArm i≠minusArm j := by
    intro h
    have h' := congrArg Fin.val h
    simp [plusArm,minusArm] at h'
    omega
  have hmp : minusArm i≠plusArm j := by
    intro h
    have h' := congrArg Fin.val h
    simp [plusArm,minusArm] at h'
    omega
  unfold centered
  exact (((show Commute _ _ from legs_commute n _ _ hpp a b).sub_right
    (show Commute _ _ from legs_commute n _ _ hpm a b)).sub_left
      ((show Commute _ _ from legs_commute n _ _ hmp a b).sub_right
       (show Commute _ _ from legs_commute n _ _ hmm a b))).smul_left (c:ℂ) |>.smul_right (c:ℂ)

def next (i : Fin 3) : Fin 3 := i+1
def prev (i : Fin 3) : Fin 3 := i+2
theorem cyclic_distinct (i : Fin 3) : next i≠prev i := by decide +revert

/-- B_i^a = (1/2) ε_ijk ε^abc X_j^b X_k^c, after using the exact
commutation of flux words on different cubical axes. -/
def cofactor (n : Colors) (c : ℝ) (i : Fin 3) : Axis→StarMat n :=
  crossOp (centered n c (next i)) (centered n c (prev i))

theorem cofactor_herm (n : Colors) (c : ℝ) (i : Fin 3) (a : Axis) :
    (cofactor n c i a)ᴴ=cofactor n c i a :=
  cross_herm _ _ (centered_herm n c _) (centered_herm n c _)
    (fun a b=>(centered_commute n c _ _ (cyclic_distinct i) a b).eq) a

theorem cofactor_rot (n : Colors) (c : ℝ) (i : Fin 3) (a b : Axis) :
    br (∑ e,geomLegs n e a) (cofactor n c i b)=rot a b (cofactor n c i) := by
  cases a <;> cases b <;>
    simp only [cofactor,crossOp,br_sub,br_product,centered_rot,rot,smul_mul_assoc,
      mul_smul_comm,smul_neg,neg_mul,mul_neg,zero_mul,mul_zero,zero_add,add_zero,sub_zero,smul_sub] <;> abel

/-- Bounded real calibration of the actual physical volume divided by
the cubical coordinate cell volume. -/
def reciprocalVolume (κ μ : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) : StarMat n := cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T)

theorem reciprocalVolume_eq (κ μ : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) (hr : Continuous r) :
    reciprocalVolume κ μ n T r = cfc (fun q=>r (q/μ^3)) (Vop κ n T) := by
  unfold reciprocalVolume Vop
  rw [←cfc_comp' (fun q : ℝ=>r (q/μ^3)) (shape κ) (actualQ n T)
    (hr.comp (continuous_id.div_const _)).continuousOn (by unfold shape; fun_prop)
    (LQG.Geometry.ActualVolume.herm n T).isSelfAdjoint]

theorem reciprocalVolume_herm (κ μ : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) : (reciprocalVolume κ μ n T r)ᴴ=reciprocalVolume κ μ n T r :=
  (IsSelfAdjoint.cfc (a:=actualQ n T) (f:=fun q=>r (shape κ q/μ^3))).isHermitian

theorem reciprocalVolume_commutes (κ μ : ℝ) (n : Colors)
    (T : Fin 6→LQG.Geometry.FluxTetrahedron.V) (r : ℝ→ℝ) (a : Axis) :
    Commute (reciprocalVolume κ μ n T r) (∑ e,geomLegs n e a) := by
  have h := raw_invariant (geomLegs n) (fun b=>∑ k,geomLegs n k b)
    (fun b j c=>total_br (dim n) (fun l=>LQG.Geometry.SpinParity.localSpin (n l))
        (fun l=>local_lie (n l)) j b c) triples (orientation T) a
  change br (∑ k,geomLegs n k a) (actualQ n T)=0 at h
  rw [br,sub_eq_zero] at h
  exact (show Commute (actualQ n T) _ from h.symm).cfc_real _

def coframe (κ μ c : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) (i : Fin 3) (a : Axis) : StarMat n :=
  ((1/2:ℝ):ℂ) • (reciprocalVolume κ μ n T r * cofactor n c i a+
     cofactor n c i a * reciprocalVolume κ μ n T r)

theorem coframe_herm (κ μ c : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) (i : Fin 3) (a : Axis) : (coframe κ μ c n T r i a).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [coframe,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
      reciprocalVolume_herm,cofactor_herm]
  simp
  abel

private theorem sym_rot {m : Type} [Fintype m] [DecidableEq m]
    (R : Mat m) (A G : Axis→Mat m) (a : Axis)
    (hR : br (G a) R=0) (hA : ∀ b, br (G a) (A b)=rot a b A) (b : Axis) :
    br (G a) (((1/2:ℝ):ℂ) • (R*A b+A b*R))=
      rot a b (fun d=>((1/2:ℝ):ℂ) • (R*A d+A d*R)) := by
  rw [br_smul,br_add,br_product,br_product,hR,hA,zero_mul,zero_add,mul_zero,add_zero]
  let S : Mat m → Mat m := fun B => ((1/2:ℝ):ℂ) • (R*B+B*R)
  change S (rot a b A)=rot a b (fun d=>S (A d))
  have hsmul (z : ℂ) (B : Mat m) : S (z • B)=z • S B := by
    dsimp [S]
    simp only [mul_smul_comm,smul_mul_assoc,←smul_add,smul_smul]
    exact smul_comm (1/2:ℝ) z (R*B+B*R)
  have hneg (B : Mat m) : S (-B)=-S B := by
    simp only [S,mul_neg,neg_mul,←neg_add,smul_neg]
  have hzero : S 0=0 := by simp [S]
  cases a <;> cases b <;> simp only [rot,hsmul,hneg,hzero]


theorem coframe_rot (κ μ c : ℝ) (n : Colors) (T : Fin 6→LQG.Geometry.FluxTetrahedron.V)
    (r : ℝ→ℝ) (i : Fin 3) (a b : Axis) :
    br (∑ e,geomLegs n e a) (coframe κ μ c n T r i b)=rot a b (coframe κ μ c n T r i) :=
  sym_rot (reciprocalVolume κ μ n T r) (cofactor n c i) (fun d=>∑ e,geomLegs n e d) a
    (sub_eq_zero.mpr (reciprocalVolume_commutes κ μ n T r a).eq.symm)
    (cofactor_rot n c i a) b


/- Classical principal calibration from the actual oriented densitized
triad, not an independent freely assigned frame. -/
def classicalFrame (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt X.det)⁻¹ • X.adjugate.transpose

theorem frame_reciprocity (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : 0<X.det) :
    X*(classicalFrame X)ᵀ = Real.sqrt X.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold classicalFrame
  rw [Matrix.transpose_smul,Matrix.transpose_transpose,mul_smul_comm,Matrix.mul_adjugate,smul_smul]
  congr 1
  calc
    (Real.sqrt X.det)⁻¹ * X.det =
      (Real.sqrt X.det)⁻¹ * (Real.sqrt X.det * Real.sqrt X.det) :=
        congrArg ((Real.sqrt X.det)⁻¹ * ·) (Real.mul_self_sqrt hX.le).symm
    _ = Real.sqrt X.det := by
      rw [←mul_assoc,inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hX)),one_mul]

#print axioms cofactor_rot
#print axioms reciprocalVolume_eq
#print axioms coframe_herm
#print axioms coframe_rot
#print axioms frame_reciprocity
end
end LQG.Geometry.HLLActualMatterCoframe
