import LQG.Geometry.UnequalMagneticPackets
import LQG.Kinematics.RepairHeronMatrixGap

/-! Exact normalization of the already-derived actual unequal
Schwinger magnetic columns. The asymmetric positive hops are
symmetrized by an explicit positive diagonal change of coordinates;
their symmetric bond is the standard physical Heron bond. This
closes the raw-chart/eigenvalue bridge without assuming a root. -/
noncomputable section
namespace LQG.Kinematics.HeronNative
open LQG.Geometry.UnequalShapeEnvelope LQG.Geometry.UnequalShapeWitness
open LQG.Geometry.UnequalMagneticVolumeGap LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.FourSpinLabelGap LQG.Kinematics.HeronMatrixGap
open scoped Matrix
open Matrix

def up (m:Spins) (k:ℕ):ℝ := (upv m k:ℝ)
def dn (m:Spins) (k:ℕ):ℝ := (dnv m k:ℝ)

def bond (m:Spins) (k:ℕ):ℝ := Real.sqrt (up m (k-1)*dn m (k-1))

theorem dn_pos (m:Spins) (k:ℕ) : 0<dn m k := by unfold dn; exact_mod_cast dnpos m k

theorem up_pos (m:Spins) (T:ℕ) (h:admissible m T) (k:ℕ) (hk:k<rankDegree m) : 0<up m k := by
  have h1 := heronSq_pos (m .a) (m .b) (m .c) (m .d) (physical_cut m T h).1 (k+1) (by omega)
    (by rw [(physical_cut m T h).2]; omega)
  have he : up m k*dn m k=heronSq (m .a) (m .b) (m .c) (m .d) (physical_cut m T h).1 (k+1) := by
    unfold up dn heronSq
    exact_mod_cast link m T h k
  rw [← he] at h1
  exact pos_of_mul_pos_left h1 (dn_pos m k).le

theorem heron_link (m:Spins) (T:ℕ) (h:admissible m T) (k:ℕ) (hk:0<k) :
    bond m k=heronBond (m .a) (m .b) (m .c) (m .d) (physical_cut m T h).1 k := by
  unfold bond heronBond heronSq up dn
  rw [← Rat.cast_mul,link m T h,show k-1+1=k by omega]

def normalScale (m:Spins) : ℕ→ℝ
  | 0=>1
  | k+1=>normalScale m k*Real.sqrt (up m k/dn m k)

theorem scale_pos (m:Spins) (T:ℕ) (h:admissible m T) (k:ℕ) (hk:k≤rankDegree m) :
    0<normalScale m k := by
  induction k with
  | zero => simp [normalScale]
  | succ k ih =>
    rw [normalScale]
    exact mul_pos (ih (by omega)) (Real.sqrt_pos_of_pos (div_pos (up_pos m T h k (by omega)) (dn_pos m k)))

/-- Actual unnormalized phase-adjusted cut chart matrix with the
genuine asymmetric native magnetic coefficients. -/
def nativeMatrix (m:Spins) : Matrix (Fin (rankDegree m+1)) (Fin (rankDegree m+1)) ℝ :=
  of fun i j => (if i.val=j.val+1 then up m j.val else 0)+
    (if j.val=i.val+1 then dn m i.val else 0)

def phaseNormalized (m:Spins) := jacobi (rankDegree m) (bond m)

def scaleMatrix (m:Spins) : Matrix (Fin (rankDegree m+1)) (Fin (rankDegree m+1)) ℝ :=
  diagonal (fun i => normalScale m i.val)

private theorem scales_contract (u d:ℝ) (hu:0<u) (hd:0<d) :
    Real.sqrt (u/d)*Real.sqrt (u*d)=u ∧
    d*Real.sqrt (u/d)=Real.sqrt (u*d) := by
  have hs : Real.sqrt (u/d)*Real.sqrt (u*d)=Real.sqrt (u*u) := by
    rw [← Real.sqrt_mul (div_nonneg hu.le hd.le)]
    congr 1
    field_simp
  have h1 : Real.sqrt (u/d)*Real.sqrt (u*d)=u := by
    rw [show Real.sqrt (u*u)=u from Real.sqrt_mul_self hu.le] at hs
    exact hs
  have h2 : (d*Real.sqrt (u/d))^2=(Real.sqrt (u*d))^2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hu.le hd.le),Real.sq_sqrt (mul_nonneg hu.le hd.le)]
    field_simp
  exact ⟨h1,(sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp h2⟩

/-- Complete explicit normalization, an equality of actual matrices.
No generic eigenvalue gap, orthogonal change of coordinates, or
pretabulated normalized Wigner bond is assumed. -/
theorem native_similarity (m:Spins) (T:ℕ) (h:admissible m T) :
    nativeMatrix m*scaleMatrix m=scaleMatrix m*phaseNormalized m := by
  ext i j
  simp only [nativeMatrix,scaleMatrix,phaseNormalized,jacobi,HeronMatrixGap.lower,mul_diagonal,diagonal_mul,
    Matrix.of_apply,Matrix.add_apply,Matrix.transpose_apply]
  by_cases hij:i.val=j.val+1
  · have hji : ¬j.val=i.val+1 := by omega
    simp only [if_pos hij,if_neg hji,add_zero]
    have hlt : j.val<rankDegree m := by omega
    have hc:=scales_contract (up m j.val) (dn m j.val) (up_pos m T h _ hlt) (dn_pos m _)
    rw [hij,normalScale]
    unfold bond
    rw [show j.val+1-1=j.val by omega]
    calc
      _=(normalScale m j.val)*up m j.val := by ring
      _=_ := by symm; rw [mul_assoc,hc.1]
  · by_cases hji:j.val=i.val+1
    · simp only [if_neg hij,if_pos hji,zero_add]
      have hlt : i.val<rankDegree m := by omega
      have hc:=scales_contract (up m i.val) (dn m i.val) (up_pos m T h _ hlt) (dn_pos m _)
      rw [hji,normalScale]
      unfold bond
      rw [show i.val+1-1=i.val by omega]
      calc
        _=normalScale m i.val*(dn m i.val*Real.sqrt (up m i.val/dn m i.val)) := by ring
        _=_ := by rw [hc.2]
    · simp [hij,hji]

theorem scale_invertible (m:Spins) (T:ℕ) (h:admissible m T) :
    ∃ E:Matrix (Fin (rankDegree m+1)) (Fin (rankDegree m+1)) ℝ,
      scaleMatrix m*E=1 ∧ E*scaleMatrix m=1 := by
  let E := diagonal (fun i:Fin (rankDegree m+1)=> (normalScale m i.val)⁻¹)
  have h1 : scaleMatrix m*E=1 := by
    unfold scaleMatrix E
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases e:i=j
    · subst j
      simp [diagonal,Matrix.one_apply,mul_inv_cancel₀ (scale_pos m T h i.val (by omega)).ne']
    · simp [diagonal,Matrix.one_apply,e]
  have h2 : E*scaleMatrix m=1 := by
    unfold scaleMatrix E
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases e:i=j
    · subst j
      simp [diagonal,Matrix.one_apply,inv_mul_cancel₀ (scale_pos m T h i.val (by omega)).ne']
    · simp [diagonal,Matrix.one_apply,e]
  exact ⟨E,h1,h2⟩

#print axioms native_similarity
#print axioms scale_invertible
#print axioms heron_link
end LQG.Kinematics.HeronNative
