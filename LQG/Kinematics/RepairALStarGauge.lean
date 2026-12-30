import LQG.Kinematics.RepairALStarVolumeHilbert
import LQG.Geometry.AxisSurjective
import Mathlib.Analysis.Calculus.MeanValue

/-! Full finite SU(2) gauge covariance of the actual AL radicand and
positive volume. The source-only tensor representation is made from the
same group-derived spin coefficients as the normalized Haar states.
Differentiate the actual one-parameter group, use the checked invariant
cubic bracket, and integrate the zero derivative on every real interval.
Axis-angle surjectivity reaches every SU(2) matrix. The wavefunction
transpose is accounted for, not identified with the ket matrix. -/
noncomputable section
namespace LQG.Kinematics.ALStarGauge
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinAxis LQG.Kinematics.Graph.SpinDiff
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss
open LQG.Geometry.FiniteLegLift LQG.Geometry.FiniteLegGauss
open scoped Matrix InnerProductSpace
open Matrix Finset
variable {E : Type} [Fintype E] [LinearOrder E]

abbrev M (n : E → ℕ) := Matrix (SpinBasis n) (SpinBasis n) ℂ

def sourceRep (n : E → ℕ) (g : SU2) : M n :=
  Matrix.of fun a b => ∏ e, D (n e) g (a e) (b e)

private theorem D_one (k : ℕ) : D k 1 = 1 :=
  congrArg Subtype.val ((Lightlike.SU2.spinRep k).map_one)

theorem sourceRep_one (n : E → ℕ) : sourceRep n 1 = 1 := by
  ext a b
  simp only [sourceRep,Matrix.of_apply,D_one,Matrix.one_apply]
  by_cases h : a=b
  · subst b; simp
  · rw [if_neg h]
    obtain ⟨e,he⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

theorem sourceRep_mul (n : E → ℕ) (g h : SU2) :
    sourceRep n (g*h) = sourceRep n g * sourceRep n h := by
  ext a b
  simp only [sourceRep,Matrix.of_apply,Dmul,Matrix.mul_apply]
  rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]

def axisRep (n : E → ℕ) (d : Direction) (t : ℝ) := sourceRep n (curve d t)

def axisGenerator (n : E → ℕ) (d : Direction) : M n :=
  ∑ e, place (dim n) e (small (n e) (generator d))

private theorem erase_id_prod (n : E → ℕ) (a b : SpinBasis n) (e : E) :
    (∏ k ∈ Finset.univ.erase e, (1 : Matrix (Fin (n k+1)) (Fin (n k+1)) ℂ) (a k) (b k)) =
      if ∀ k, k≠e → a k=b k then 1 else 0 := by
  by_cases h : ∀ k, k≠e → a k=b k
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro k hk
    rw [Matrix.one_apply,if_pos (h k (Finset.mem_erase.mp hk).1)]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hke,hab⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hke,Finset.mem_univ k⟩)
      (by rw [Matrix.one_apply,if_neg hab])

theorem sourceRep_tangent (n : E → ℕ) (d : Direction) (a b : SpinBasis n) :
    HasDerivAt (fun t => axisRep n d t a b) (axisGenerator n d a b) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun e t => D (n e) (curve d t) (a e) (b e))
    (f' := fun e => small (n e) (generator d) (a e) (b e))
    (fun e _ => axis_spin_tangent (n e) d (a e) (b e))
  apply h.congr_deriv
  simp only [axisGenerator,Matrix.sum_apply,curve_zero,D_one,smul_eq_mul,erase_id_prod]
  apply Finset.sum_congr rfl
  intro e _
  unfold place
  split_ifs <;> simp

private theorem small_add' (n : ℕ) (A B : Two) : small n (A+B) = small n A + small n B := by
  have hs (i : Fin n) : slot i (A+B) = slot i A + slot i B := by
    ext p q
    simp [slot_entry,mul_add]
  rw [small,small,small]
  simp only [full,hs,Finset.sum_add_distrib,Matrix.mul_add,Matrix.add_mul]

private theorem place_add' (n : E → ℕ) (e : E)
    (A B : Matrix (Fin (n e+1)) (Fin (n e+1)) ℂ) :
    place (dim n) e (A+B) = place (dim n) e A + place (dim n) e B := by
  ext a b
  simp only [place,Matrix.add_apply]
  split_ifs <;> simp

private theorem generator_expand (d : Direction) :
    generator d =
      (Complex.I*(d.y:ℂ)) • half .x +
      (Complex.I*(d.x:ℂ)) • half .y +
      (Complex.I*(d.z:ℂ)) • half .z := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [generator,pairMat,half,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] <;> ring

private theorem axisGenerator_expand (n : E → ℕ) (d : Direction) :
    axisGenerator n d =
      (Complex.I*(d.y:ℂ)) • (∑ e, geomLegs n e Axis.x) +
      (Complex.I*(d.x:ℂ)) • (∑ e, geomLegs n e Axis.y) +
      (Complex.I*(d.z:ℂ)) • (∑ e, geomLegs n e Axis.z) := by
  unfold axisGenerator
  simp only [generator_expand,small_add',small_smul,place_add',place_smul,
    Finset.sum_add_distrib,← Finset.smul_sum]
  rfl

theorem axisGenerator_commutes (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (d : Direction) : Commute (axisGenerator n d) (actualQ n T) := by
  have h (a : Axis) : Commute (∑ e, geomLegs n e a) (actualQ n T) := by
    have hh := raw_invariant (geomLegs n) (fun b => ∑ e, geomLegs n e b)
      (fun b i c => total_br (dim n) (fun k => LQG.Geometry.SpinParity.localSpin (n k))
        (fun k => local_lie (n k)) i b c) triples (orientation T) a
    exact sub_eq_zero.mp hh
  rw [axisGenerator_expand]
  exact ((h .x).smul_left _ |>.add_left ((h .y).smul_left _)).add_left ((h .z).smul_left _)

private theorem axisRep_add (n : E → ℕ) (d : Direction) (s t : ℝ) :
    axisRep n d (s+t) = axisRep n d s * axisRep n d t := by
  rw [axisRep,curve_add,sourceRep_mul]
  rfl

private theorem axisRep_zero (n : E → ℕ) (d : Direction) : axisRep n d 0 = 1 := by
  rw [axisRep,curve_zero,sourceRep_one]

private theorem axis_deriv_left (n : E → ℕ) (d : Direction) (t : ℝ) (a b : SpinBasis n) :
    HasDerivAt (fun s => axisRep n d s a b)
      ((axisRep n d t * axisGenerator n d) a b) t := by
  have h := tan_lmul (sourceRep_tangent n d) (axisRep n d t) a b
  have hh := h.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have he : (fun s => (axisRep n d t * axisRep n d (s-t)) a b) =
      (fun s => axisRep n d s a b) := by
    funext s
    rw [← axisRep_add,show t+(s-t)=s by ring]
  simpa only [Function.comp_def,id_eq,one_smul,he] using hh

private theorem axis_deriv_right (n : E → ℕ) (d : Direction) (t : ℝ) (a b : SpinBasis n) :
    HasDerivAt (fun s => axisRep n d s a b)
      ((axisGenerator n d * axisRep n d t) a b) t := by
  have h := tan_rmul (sourceRep_tangent n d) (axisRep n d t) a b
  have hh := h.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have he : (fun s => (axisRep n d (s-t) * axisRep n d t) a b) =
      (fun s => axisRep n d s a b) := by
    funext s
    rw [← axisRep_add,sub_add_cancel]
  simpa only [Function.comp_def,id_eq,one_smul,he] using hh

private theorem conjugation_deriv_zero (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (d : Direction) (t : ℝ) (a b : SpinBasis n) :
    HasDerivAt (fun s => (axisRep n d s * actualQ n T * axisRep n d (-s)) a b) 0 t := by
  let A := axisRep n d
  let Q := actualQ n T
  let G := axisGenerator n d
  have hAQ (i j : SpinBasis n) : HasDerivAt (fun s => (A s*Q) i j) ((A t*G*Q) i j) t := by
    simpa only [Matrix.mul_apply] using
      (HasDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => (axis_deriv_left n d t i k).mul_const (Q k j)))
  have hneg (i j : SpinBasis n) : HasDerivAt (fun s => A (-s) i j) (-(G*A (-t)) i j) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (axis_deriv_right n d (-t) i j).scomp t (hasDerivAt_id t).neg
  have hF : HasDerivAt (fun s => (A s*Q*A (-s)) a b)
      (((A t*G*Q)*A (-t)+(A t*Q)*(-(G*A (-t)))) a b) t := by
    simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.neg_apply,← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hAQ a k).mul (hneg k b))
  have hg : G*Q = Q*G := (axisGenerator_commutes n T d).eq
  have hz : (A t*G*Q)*A (-t)+(A t*Q)*(-(G*A (-t))) = 0 := by
    rw [Matrix.mul_assoc (A t) G Q,hg,← Matrix.mul_assoc (A t) Q G,
      Matrix.mul_assoc (A t*Q) G (A (-t)),Matrix.mul_neg,add_neg_cancel]
  rw [hz,Matrix.zero_apply] at hF
  exact hF

private theorem conjugation_const (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (d : Direction) (t : ℝ) :
    axisRep n d t * actualQ n T * axisRep n d (-t) = actualQ n T := by
  ext a b
  let f (s : ℝ) := (axisRep n d s * actualQ n T * axisRep n d (-s)) a b
  have hD (s : ℝ) : HasDerivAt f 0 s := conjugation_deriv_zero n T d s a b
  have hconst : ∀ s ∈ Set.Icc (min 0 t) (max 0 t), f s = f (min 0 t) :=
    constant_of_has_deriv_right_zero (fun s _ => (hD s).continuousAt.continuousWithinAt)
      (fun s _ => (hD s).hasDerivWithinAt)
  have ht := hconst t ⟨min_le_right _ _,le_max_right _ _⟩
  have h0 := hconst 0 ⟨min_le_left _ _,le_max_left _ _⟩
  have hh : f t = f 0 := ht.trans h0.symm
  simpa only [f,neg_zero,axisRep_zero,Matrix.one_mul,Matrix.mul_one] using hh

/-- Genuine group action, all rotations not just the Lie algebra. -/
theorem sourceRep_commutes_Q (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (g : SU2) : Commute (sourceRep n g) (actualQ n T) := by
  obtain ⟨d,t,rfl⟩ := LQG.Geometry.AxisSurjective.exists_axis_curve g
  change axisRep n d t * actualQ n T = actualQ n T * axisRep n d t
  have hinv : axisRep n d (-t) * axisRep n d t = 1 := by
    rw [← axisRep_add,neg_add_cancel,axisRep_zero]
  have h := congrArg (fun A : M n => A*axisRep n d t) (conjugation_const n T d t)
  rw [Matrix.mul_assoc _ (axisRep n d (-t)),hinv,Matrix.mul_one] at h
  exact h

private theorem Q_transpose (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V) :
    (actualQ n T)ᵀ = -actualQ n T := by
  ext i j
  have h1 := congrArg (fun M : M n => M j i) (actual_herm n T)
  have h2 := congrArg (fun M : M n => M i j) (actual_imaginary n T)
  change star (actualQ n T i j) = actualQ n T j i at h1
  change star (actualQ n T i j) = -(actualQ n T i j) at h2
  exact h1.symm.trans h2

theorem sourceTranspose_commutes_Q (n : E → ℕ) (T : E → LQG.Geometry.FluxTetrahedron.V)
    (g : SU2) : Commute (sourceRep n g)ᵀ (actualQ n T) := by
  have h := congrArg Matrix.transpose (sourceRep_commutes_Q n T g).eq
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Q_transpose,Matrix.neg_mul,Matrix.mul_neg,
    neg_inj] at h
  exact h.symm

/-- On actual magnetic wavefunctions the transpose is the finite matrix.
The same genuine CFC construction gives volume covariance. -/
theorem sourceTranspose_commutes_volume (κ : ℝ) (n : E → ℕ)
    (T : E → LQG.Geometry.FluxTetrahedron.V) (g : SU2) :
    Commute (sourceRep n g)ᵀ (Vop κ n T) := by
  exact ((sourceTranspose_commutes_Q n T g).symm.cfc_real (shape κ)).symm

#print axioms sourceRep_tangent
#print axioms axisGenerator_commutes
#print axioms sourceRep_commutes_Q
#print axioms sourceTranspose_commutes_volume
end LQG.Kinematics.ALStarGauge
