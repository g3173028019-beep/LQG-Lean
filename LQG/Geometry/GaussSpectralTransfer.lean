import LQG.Geometry.GaussBell
import LQG.Geometry.BianchiLength

namespace LQG.Geometry.GaussSpectralTransfer
noncomputable section
open Matrix Finset Unitary
open LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.GaussBell (P P_commutes P_range P_fixes)
open LQG.Geometry.FourVolumeRegularizations
open LQG.Geometry.BianchiLength (grasp_commutes)
open LQG.Geometry.FluxTetrahedron (V)

theorem projected_eigen_suffices (s:Spins) (A B C:Mat (SpinBasis s)) (hA:A.IsHermitian)
    (hG:∀v,gauss (geomLegs s) v → gauss (geomLegs s) (A*ᵥv))
    (he:∀ (v:SpinBasis s→ℂ) (r:ℝ),gauss (geomLegs s) v→A*ᵥv=(r:ℂ) •v→B*ᵥv=C*ᵥv)
    (v:SpinBasis s→ℂ) (hv:gauss (geomLegs s) v) : B*ᵥv=C*ᵥv := by
  let U:Mat (SpinBasis s):=hA.eigenvectorUnitary
  let e (j:SpinBasis s):SpinBasis s→ℂ := ⇑(hA.eigenvectorBasis j)
  have hunit : U*star U=1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hP : A*P s=P s*A := P_commutes s A hA hG
  have hE (j:SpinBasis s) : A*ᵥe j=(hA.eigenvalues j:ℂ) •e j := by
    have h := hA.mulVec_eigenvectorBasis j
    convert h using 1
  have hEP (j:SpinBasis s) : A*ᵥ(P s*ᵥe j)=(hA.eigenvalues j:ℂ) • (P s*ᵥe j) := by
    rw [mulVec_mulVec,hP,←mulVec_mulVec,hE,mulVec_smul]
  have hU (j:SpinBasis s) : U*ᵥPi.single j 1=e j := hA.eigenvectorUnitary_mulVec j
  have hcol (j:SpinBasis s) : (B*P s*U)*ᵥPi.single j 1=(C*P s*U)*ᵥPi.single j 1 := by
    simp only [←mulVec_mulVec,hU]
    exact he (P s*ᵥe j) (hA.eigenvalues j) (P_range s _) (hEP j)
  have hM : B*P s*U=C*P s*U := by
    ext i j
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using congrFun (hcol j) i
  have hBP : B*P s=C*P s := by
    calc
      _ = (B*P s*U)*star U := by rw [Matrix.mul_assoc (B*P s) U (star U),hunit,mul_one]
      _ = (C*P s*U)*star U := by rw [hM]
      _ = _ := by rw [Matrix.mul_assoc (C*P s) U (star U),hunit,mul_one]
  calc
    B*ᵥv=B*ᵥ(P s*ᵥv) := by rw [P_fixes s v hv]
    _ = C*ᵥ(P s*ᵥv) := by rw [mulVec_mulVec,hBP,←mulVec_mulVec]
    _ = _ := by rw [P_fixes s v hv]

theorem grasp_herm4 (n:Spins) : (g012 n).IsHermitian := grasp_hermitian _ _ (by unfold distinct; decide) (legs_herm _) (legs_commute _)

theorem grasp_closed4 (n:Spins) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) : gauss (geomLegs n) (g012 n*ᵥv) := by
  intro a
  have h:=grasp_commutes n (0,1,2) a
  change Commute (g012 n) (∑i,geomLegs n i a) at h
  rw [mulVec_mulVec,←h.eq,←mulVec_mulVec,hv a,mulVec_zero]

theorem RS_on_gauss (κ:ℝ) (n:Spins) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    RSvolume κ n*ᵥv=cfc (fun x:ℝ=>Real.sqrt (κ^3*(4*|x|)/8)) (g012 n)*ᵥv := by
  let hA:=grasp_herm4 n
  rw [hA.cfc_eq]
  apply projected_eigen_suffices n (g012 n) _ _ hA (grasp_closed4 n) _ v hv
  intro w r hw he
  rw [RS_four_eigen κ n w r hw he,LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hA _ w r he]

theorem AL_on_gauss (κ:ℝ) (n:Spins) (T:Fin 4→V) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    Vop κ n T*ᵥv=cfc (fun x:ℝ=>shape κ (sigma T*x)) (g012 n)*ᵥv := by
  let hA:=grasp_herm4 n
  rw [hA.cfc_eq]
  apply projected_eigen_suffices n (g012 n) _ _ hA (grasp_closed4 n) _ v hv
  intro w r hw he
  rw [AL_four_eigen κ n T w r hw he,LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hA _ w r he]

#print axioms projected_eigen_suffices
#print axioms RS_on_gauss
#print axioms AL_on_gauss
end
end LQG.Geometry.GaussSpectralTransfer
