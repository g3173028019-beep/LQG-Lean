import LQG.Geometry.FourGaussGrasp
import LQG.Geometry.ActualVolume

namespace LQG.Geometry.FourVolumeRegularizations
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FourGaussGrasp LQG.Geometry.FluxTetrahedron

theorem triples_four : (triples (ι:=Fin 4)) = {(0,1,2),(0,1,3),(0,2,3),(1,2,3)} := by
  ext t
  obtain ⟨i,j,k⟩ := t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

def g012 (n:Fin 4→ℕ) := grasp (geomLegs n) (0,1,2)
def sigma (T:Fin 4→V) : ℝ := orientation T (0,1,2)-orientation T (0,1,3)+orientation T (0,2,3)-orientation T (1,2,3)

theorem raw_four (n:Fin 4→ℕ) (T:Fin 4→V) :
    actualQ n T = (orientation T (0,1,2):ℂ) • g012 n +
      (orientation T (0,1,3):ℂ) • grasp (geomLegs n) (0,1,3) +
      (orientation T (0,2,3):ℂ) • grasp (geomLegs n) (0,2,3) +
      (orientation T (1,2,3):ℂ) • grasp (geomLegs n) (1,2,3) := by
  simp [actualQ,raw,triples_four,g012]
  <;> abel

theorem Gauss_signed_AL (n:Fin 4→ℕ) (T:Fin 4→V) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    actualQ n T*ᵥv=(sigma T:ℂ) • (g012 n*ᵥv) := by
  obtain ⟨h1,h2,h3⟩ := actual_four_relations n v hv
  rw [raw_four,add_mulVec,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,h1,h2,h3]
  simp only [g012,smul_neg,←neg_smul,←add_smul,sigma]
  push_cast
  rw [sub_eq_add_neg,sub_eq_add_neg]

theorem AL_four_eigen (κ:ℝ) (n:Fin 4→ℕ) (T:Fin 4→V) (v:SpinBasis n→ℂ) (r:ℝ)
    (hv:gauss (geomLegs n) v) (he:g012 n*ᵥv=(r:ℂ) • v) :
    Vop κ n T*ᵥv=(shape κ (sigma T*r):ℂ) • v := by
  apply V_eigen κ n T v (sigma T*r)
  rw [Gauss_signed_AL n T v hv,he,smul_smul,Complex.ofReal_mul]

/-- The RS graph-projective convention of Lewandowski gr-qc/9602035 Eq. 8–9,
 with ascending triples counted once, and κ=8πγℓP². This is the
 unsigned sum inside the square root, not the other sum-of-roots form. -/
def absG (n:Fin 4→ℕ) (t:Triple (Fin 4)) := cfc (fun x:ℝ=>|x|) (grasp (geomLegs n) t)

def RSrad (n:Fin 4→ℕ) := absG n (0,1,2)+absG n (0,1,3)+absG n (0,2,3)+absG n (1,2,3)
def RSvolume (κ:ℝ) (n:Fin 4→ℕ) := cfc (fun x:ℝ=>Real.sqrt (κ^3*x/8)) (RSrad n)

theorem absG_nonneg (n:Fin 4→ℕ) (t:Triple (Fin 4)) : 0≤absG n t := cfc_nonneg (fun x _=>abs_nonneg x)
theorem RSrad_positive (n:Fin 4→ℕ) : 0≤RSrad n :=
  add_nonneg (add_nonneg (add_nonneg (absG_nonneg n _) (absG_nonneg n _)) (absG_nonneg n _)) (absG_nonneg n _)

theorem absG_eigen (n:Fin 4→ℕ) (t:Triple (Fin 4)) (hd:distinct t) (v:SpinBasis n→ℂ) (r:ℝ)
    (he:grasp (geomLegs n) t*ᵥv=(r:ℂ) • v) : absG n t*ᵥv=((|r|:ℝ):ℂ) • v := by
  have hh : (grasp (geomLegs n) t).IsHermitian := grasp_hermitian _ _ hd (legs_herm n) (legs_commute n)
  unfold absG
  rw [hh.cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ hh _ _ _ he

theorem RS_four_rad (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (r:ℝ) (hv:gauss (geomLegs n) v)
    (he:g012 n*ᵥv=(r:ℂ) • v) : RSrad n*ᵥv=((4*|r|:ℝ):ℂ) • v := by
  obtain ⟨h1,h2,h3⟩ := actual_four_relations n v hv
  change grasp (geomLegs n) (0,1,2)*ᵥv=(r:ℂ) • v at he
  have h1' : grasp (geomLegs n) (0,1,3)*ᵥv=((-r:ℝ):ℂ) • v := by rw [h1,he,Complex.ofReal_neg,neg_smul]
  have h2' : grasp (geomLegs n) (0,2,3)*ᵥv=(r:ℂ) • v := h2.trans he
  have h3' : grasp (geomLegs n) (1,2,3)*ᵥv=((-r:ℝ):ℂ) • v := by rw [h3,he,Complex.ofReal_neg,neg_smul]
  simp only [RSrad,add_mulVec,absG_eigen n (0,1,2) (by unfold distinct; decide) v r he,
    absG_eigen n (0,1,3) (by unfold distinct; decide) v (-r) h1',absG_eigen n (0,2,3) (by unfold distinct; decide) v r h2',
    absG_eigen n (1,2,3) (by unfold distinct; decide) v (-r) h3',abs_neg,←add_smul]
  push_cast
  congr 1 <;> ring

theorem RS_four_eigen (κ:ℝ) (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (r:ℝ) (hv:gauss (geomLegs n) v)
    (he:g012 n*ᵥv=(r:ℂ) • v) : RSvolume κ n*ᵥv=(Real.sqrt (κ^3*(4*|r|)/8):ℂ) • v := by
  unfold RSvolume
  have hh : (RSrad n).IsHermitian := by simpa using (RSrad_positive n).isHermitian
  rw [hh.cfc_eq]
  exact ALVolumeSpectral.function_on_eigen _ hh _ _ _ (RS_four_rad n v r hv he)

/-- All four triples are linearly independent yet their signed AL
 combination vanishes on gauge intertwiners. -/
def zeroEmbedding : Fin 4→V := ![![1,0,0],![0,1,0],![0,0,1],![1,-1,1]]
def maximalEmbedding : Fin 4→V := ![![1,0,0],![0,1,0],![0,0,1],![-1,-1,-1]]

theorem zero_signs : (orientation zeroEmbedding (0,1,2),orientation zeroEmbedding (0,1,3),
    orientation zeroEmbedding (0,2,3),orientation zeroEmbedding (1,2,3))=(1,1,1,1) := by
  norm_num [zeroEmbedding,orientation,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem zero_sigma : sigma zeroEmbedding=0 := by
  norm_num [sigma,zeroEmbedding,orientation,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem maximal_sigma : sigma maximalEmbedding=4 := by
  norm_num [sigma,maximalEmbedding,orientation,jac,cross_apply,vec3_dotProduct,Matrix.vecHead,Matrix.vecTail]

theorem AL_zero_embedding (κ:ℝ) (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    Vop κ n zeroEmbedding*ᵥv=0 := by
  have hz : actualQ n zeroEmbedding*ᵥv=((0:ℝ):ℂ) • v := by rw [Gauss_signed_AL n _ _ hv,zero_sigma]; simp
  simpa [shape] using V_eigen κ n zeroEmbedding v 0 (by simpa using hz)

theorem maximal_RS_match (κ:ℝ) (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (r:ℝ)
    (hv:gauss (geomLegs n) v) (he:g012 n*ᵥv=(r:ℂ) • v) :
    Vop κ n maximalEmbedding*ᵥv=RSvolume κ n*ᵥv := by
  rw [AL_four_eigen κ n _ v r hv he,RS_four_eigen κ n v r hv he,maximal_sigma]
  simp [shape,abs_mul]

#print axioms Gauss_signed_AL
#print axioms AL_four_eigen
#print axioms RS_four_eigen
#print axioms zero_signs
#print axioms AL_zero_embedding
#print axioms maximal_RS_match
end
end LQG.Geometry.FourVolumeRegularizations
