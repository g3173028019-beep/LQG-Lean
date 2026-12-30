import LQG.Geometry.AngleMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

namespace LQG.Geometry.AngleSpectral
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.AngleMatrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def angle (n:ι→ℕ) (i j:ι) := cfc Real.arccos (cosine n i j)
def interior (n:ι→ℕ) (i j:ι) := (Real.pi:ℝ) • (1:Mat (SpinBasis n))-angle n i j

theorem angle_nonneg (n:ι→ℕ) (i j:ι) : 0≤angle n i j :=
  cfc_nonneg (fun x _=>Real.arccos_nonneg x)

theorem angle_upper (n:ι→ℕ) (i j:ι) (hij:i≠j) : angle n i j≤(Real.pi:ℝ) • (1:Mat (SpinBasis n)) := by
  unfold angle
  rw [←Algebra.algebraMap_eq_smul_one]
  exact (cfc_le_algebraMap_iff Real.arccos Real.pi (cosine n i j) Real.continuous_arccos.continuousOn
    (cosine_herm n i j hij).isSelfAdjoint).mpr (fun x _=>Real.arccos_le_pi x)

theorem interior_nonneg (n:ι→ℕ) (i j:ι) (hij:i≠j) : 0 ≤ interior n i j := sub_nonneg.mpr (angle_upper n i j hij)

theorem cosine_of_angle (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j) :
    cfc Real.cos (angle n i j)=cosine n i j := by
  unfold angle
  have hh := (cosine_herm n i j hij).isSelfAdjoint
  rw [←cfc_comp Real.cos Real.arccos (cosine n i j) hh Real.continuous_cos.continuousOn Real.continuous_arccos.continuousOn]
  calc
    _ = cfc (id:ℝ→ℝ) (cosine n i j) := by
      apply cfc_congr
      intro x hx
      obtain ⟨h1,h2⟩:=cosine_spectrum n i j hij hi hj x hx
      exact Real.cos_arccos h1 h2
    _ = _ := cfc_id ℝ _ hh

/-- Pair spin squared j_ij(j_ij+1) fixes the measured normalized flux angle.
 This formula holds for any eigenstate of the actual pair Casimir. -/
def cosValue (ni nj:ℕ) (z:ℝ) : ℝ := (z-c ni-c nj)/(2*Real.sqrt (c ni)*Real.sqrt (c nj))

theorem pair_dot_eigen (n:ι→ℕ) (i j:ι) (hij:i≠j) (z:ℝ) (v:SpinBasis n→ℂ)
    (he:pairCas (geomLegs n i) (geomLegs n j)*ᵥv=(z:ℂ) • v) :
    dot (geomLegs n i) (geomLegs n j)*ᵥv=(((z-c (n i)-c (n j))/2:ℝ):ℂ) • v := by
  rw [pair_decompose _ _ (fun a=>legs_commute n i j hij a a),geom_leg_casimir,geom_leg_casimir,
      ←c_cast (n i),←c_cast (n j),add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec] at he
  simp only [one_mulVec] at he
  funext s
  have hs := congrFun he s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hs ⊢
  push_cast
  linear_combination (1/2:ℂ)*hs

theorem cosine_eigen (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j) (z:ℝ) (v:SpinBasis n→ℂ)
    (he:pairCas (geomLegs n i) (geomLegs n j)*ᵥv=(z:ℂ) • v) : cosine n i j*ᵥv=(cosValue (n i) (n j) z:ℂ) • v := by
  have hp : cosine n i j=((((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ)*(((Real.sqrt (c (n j)))⁻¹:ℝ):ℂ)) • dot (geomLegs n i) (geomLegs n j) :=
    dot_scaled _ _ _ _
  rw [hp,smul_mulVec,pair_dot_eigen n i j hij z v he,smul_smul,←Complex.ofReal_mul,←Complex.ofReal_mul]
  have hs : (Real.sqrt (c (n i)))⁻¹*(Real.sqrt (c (n j)))⁻¹*((z-c (n i)-c (n j))/2)=cosValue (n i) (n j) z := by
    unfold cosValue
    field_simp [(Real.sqrt_pos.mpr (c_pos _ hi)).ne',(Real.sqrt_pos.mpr (c_pos _ hj)).ne']
    <;> ring
  rw [hs]

theorem angle_eigen (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j) (z:ℝ) (v:SpinBasis n→ℂ)
    (he:pairCas (geomLegs n i) (geomLegs n j)*ᵥv=(z:ℂ) • v) :
    angle n i j*ᵥv=(Real.arccos (cosValue (n i) (n j) z):ℂ) • v := by
  unfold angle
  rw [(cosine_herm n i j hij).cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ _ _ _ _ (cosine_eigen n i j hij hi hj z v he)

theorem interior_eigen (n:ι→ℕ) (i j:ι) (hij:i≠j) (hi:0<n i) (hj:0<n j) (z:ℝ) (v:SpinBasis n→ℂ)
    (he:pairCas (geomLegs n i) (geomLegs n j)*ᵥv=(z:ℂ) • v) :
    interior n i j*ᵥv=((Real.pi-Real.arccos (cosValue (n i) (n j) z):ℝ):ℂ) • v := by
  unfold interior
  rw [sub_mulVec,angle_eigen n i j hij hi hj z v he]
  funext s
  simp [smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub]
  <;> ring

theorem normalized_rot (n:ι→ℕ) (i:ι) (a b:Axis) :
    br (∑ k,geomLegs n k a) (normalized n i b)=rot a b (normalized n i) := by
  unfold normalized
  rw [br_smul]
  have h := LQG.Geometry.FiniteLegGauss.total_br (dim n) (fun k=>LQG.Geometry.SpinParity.localSpin (n k))
    (fun k=>local_lie (n k)) i a b
  change br (∑ k,geomLegs n k a) (geomLegs n i b)=rot a b (geomLegs n i) at h
  rw [h]
  cases a <;>cases b <;>simp [rot,smul_smul,mul_comm]

theorem cosine_commutes (n:ι→ℕ) (i j:ι) (a:Axis) : Commute (cosine n i j) (∑ k,geomLegs n k a) := by
  have prod (A B C:Mat (SpinBasis n)) : br A (B*C)=br A B*C+B*br A C := by unfold br; noncomm_ring
  have h : br (∑ k,geomLegs n k a) (cosine n i j)=0 := by
    cases a <;>simp only [cosine,dot,br_add,prod,normalized_rot,rot,neg_mul,mul_neg,
      zero_mul,mul_zero,smul_mul_assoc,mul_smul_comm,neg_zero,zero_add,add_zero] <;> abel
  exact (sub_eq_zero.mp h).symm

theorem angle_gauss (n:ι→ℕ) (i j:ι) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    gauss (geomLegs n) (angle n i j*ᵥv) := by
  intro a
  unfold angle
  rw [mulVec_mulVec,←((cosine_commutes n i j a).cfc_real Real.arccos).eq,←mulVec_mulVec,hv a,mulVec_zero]

#print axioms angle_upper
#print axioms cosine_of_angle
#print axioms pair_dot_eigen
#print axioms angle_eigen
#print axioms interior_eigen
#print axioms angle_gauss
end
end LQG.Geometry.AngleSpectral
