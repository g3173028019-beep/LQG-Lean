import LQG.Geometry.BianchiLength

namespace LQG.Geometry.LengthReality
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.WedgeFlux
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.BianchiLength
variable {m:Type} [Fintype m] [DecidableEq m]

def conjugation : Mat m →⋆ₐ[ℝ] Mat m where
  toAlgHom := Complex.conjAe.toAlgHom.mapMatrix
  map_star' := by intro A; ext i j; rfl

theorem conj_cfc (f:ℝ→ℝ) (A:Mat m) (hA:A.IsHermitian) :
    cjM (cfc f A)=cfc f (cjM A) := by
  let C : Mat m →⋆ₐ[ℝ] Mat m := conjugation
  have hC : Continuous C := C.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hCA : IsSelfAdjoint (C A) := by
    unfold IsSelfAdjoint
    rw [←map_star,hA.isSelfAdjoint.star_eq]
  change C (cfc f A)=cfc f (C A)
  exact C.map_cfc f A (A.finite_real_spectrum.continuousOn f) hC hA.isSelfAdjoint hCA

theorem conj_real_cfc (f:ℝ→ℝ) (A:Mat m) (hA:A.IsHermitian) (hr:cjM A=A) :
    cjM (cfc f A)=cfc f A := by rw [conj_cfc f A hA,hr]

theorem cj_rsmul (r:ℝ) (A:Mat m) : cjM (r • A)=r • cjM A := cj_smul_real r A

theorem abs_grasp_real (n:Fin 4→ℕ) (t:Triple (Fin 4)) (h:distinct t) : cjM (absG n t)=absG n t := by
  have hh : (grasp (geomLegs n) t).IsHermitian := grasp_hermitian (geomLegs n) t h (legs_herm n) (legs_commute n)
  unfold absG
  rw [conj_cfc _ _ hh,grasp_is_imaginary (geomLegs n) t (geom_x n) (geom_y n) (geom_z n)]
  rw [←cfc_comp_neg (f:=fun x:ℝ=>|x|) (a:=grasp (geomLegs n) t) (by fun_prop) hh.isSelfAdjoint]
  simp only [abs_neg]

theorem RSrad_real (n:Fin 4→ℕ) : cjM (RSrad n)=RSrad n := by
  simp only [RSrad,map_add,abs_grasp_real n (0,1,2) (by unfold distinct; decide),
    abs_grasp_real n (0,1,3) (by unfold distinct; decide),
    abs_grasp_real n (0,2,3) (by unfold distinct; decide),
    abs_grasp_real n (1,2,3) (by unfold distinct; decide)]

theorem RSvolume_real (κ:ℝ) (n:Fin 4→ℕ) : cjM (RSvolume κ n)=RSvolume κ n :=
  by
    have hh : (RSrad n).IsHermitian := by simpa only [sub_zero] using (RSrad_positive n).isHermitian
    exact conj_real_cfc (fun x : ℝ=>Real.sqrt (κ^3*x/8)) (RSrad n) hh (RSrad_real n)

theorem volume_real (κ:ℝ) (n:Fin 4→ℕ) : cjM (volume κ n)=volume κ n := by
  simp only [volume,cj_rsmul,RSvolume_real]

theorem inverse_real (κ:ℝ) (n:Fin 4→ℕ) : cjM (inverse κ n)=inverse κ n :=
  by
    have hh : (volume κ n).IsHermitian := by simpa only [sub_zero] using (volume_nonneg κ n).isHermitian
    exact conj_real_cfc (fun x:ℝ=>x⁻¹) (volume κ n) hh (volume_real κ n)

theorem dot_real {ι:Type} [Fintype ι] [DecidableEq ι] (n:ι→ℕ) (i j:ι) :
    cjM (dot (geomLegs n i) (geomLegs n j))=dot (geomLegs n i) (geomLegs n j) := by
  simp only [dot,map_add,map_mul,geom_x,geom_y,geom_z,neg_mul_neg]

theorem wedge_real (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) : cjM (normSquared n i j)=normSquared n i j := by
  rw [actual_norm_identity n i j hij]
  simp only [cas,map_sub,map_mul,dot_real]

theorem length_real (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) : cjM (length κ n i j)=length κ n i j := by
  unfold length
  have hh : (lengthRad κ n i j).IsHermitian := by simpa only [sub_zero] using (rad_nonneg κ n i j hij).isHermitian
  apply conj_real_cfc _ _ hh
  simp only [lengthRad,fluxNormSq,map_mul,cj_rsmul,inverse_real,wedge_real n i j hij]

theorem length_symmetric (κ:ℝ) (n:Fin 4→ℕ) (i j:Fin 4) (hij:i≠j) :
    (length κ n i j)ᵀ=length κ n i j := by
  let A := length κ n i j
  have hr : cjM A=A := length_real κ n i j hij
  have hh : Aᴴ=A := by simpa using (length_nonneg κ n i j).isHermitian.eq
  ext p q
  exact (congrFun (congrFun hr q) p).symm.trans (congrFun (congrFun hh p) q)

#print axioms conj_cfc
#print axioms abs_grasp_real
#print axioms length_real
#print axioms length_symmetric
end
end LQG.Geometry.LengthReality
