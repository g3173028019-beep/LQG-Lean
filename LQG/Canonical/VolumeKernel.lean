import LQG.Canonical.ExtraordinaryVolume

/-! For κ>0 the actual finite-valence AL square-root normalization has
the identical kernel to its oriented triple-grasp matrix. No inverse-
volume prescription or lower spectral gap is assumed. -/
namespace LQG.Canonical.VolumeKernel
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.FluxTetrahedron
variable {I:Type} [Fintype I] [DecidableEq I]
theorem cfc_kernel (A:Matrix I I ℂ) (hA:A.IsHermitian) (κ:ℝ) (hk:0<κ) (v:I→ℂ):
      cfc (shape κ) A*ᵥv=0 ↔ A*ᵥv=0 :=by
  constructor
  · intro h
    let g (x:ℝ):=x/shape κ x
    have ff: (fun x=>g x*shape κ x)=(id:ℝ→ℝ):=by
      funext x;by_cases hx:x=0
      · simp [g,hx]
      · have h₁:0<shape κ x:=by unfold shape; have:=abs_pos.mpr hx;positivity
        exact div_mul_cancel₀ _ h₁.ne'
    have hd:cfc g A*cfc (shape κ) A=A:=by
      rw [←cfc_mul g (shape κ) A (A.finite_real_spectrum.continuousOn _) (by unfold shape;fun_prop),ff,cfc_id ℝ A hA.isSelfAdjoint]
    rw [←hd,←mulVec_mulVec,h,mulVec_zero]
  · intro h
    rw [hA.cfc_eq]
    have hh:=LQG.Geometry.ALVolumeSpectral.function_on_eigen A hA (shape κ) v 0 (by simpa using h)
    simpa [shape] using hh

theorem kernel {ι:Type} [Fintype ι] [LinearOrder ι] (n:ι→ℕ) (T:ι→V) {κ:ℝ} (hk:0<κ) (v:SpinBasis n→ℂ):
    Vop κ n T*ᵥv=0 ↔ actualQ n T*ᵥv=0:=cfc_kernel _ (herm n T) _ hk _
#print axioms kernel
end
end LQG.Canonical.VolumeKernel
