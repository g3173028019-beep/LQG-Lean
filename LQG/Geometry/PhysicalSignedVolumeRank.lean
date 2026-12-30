import LQG.Geometry.HighValenceRealHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace LQG.Geometry.PhysicalSignedVolumeRank
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.HighValenceRealHaar (gauss_conj cjV_involutive)
variable {ι:Type} [Fintype ι] [LinearOrder ι]

def signedSpace (n:ι→ℕ) (T:ι→V) (r:ℝ) : Submodule ℂ (SpinBasis n→ℂ) where
  carrier := {v | gauss (geomLegs n) v ∧ actualQ n T*ᵥv=(r:ℂ) •v}
  zero_mem' := ⟨fun _=>Matrix.mulVec_zero _,by simp⟩
  add_mem' hv hw := ⟨fun a=>by rw [Matrix.mulVec_add,hv.1 a,hw.1 a,add_zero],by rw [Matrix.mulVec_add,hv.2,hw.2,smul_add]⟩
  smul_mem' z v hv := ⟨fun a=>by rw [Matrix.mulVec_smul,hv.1 a,smul_zero],by rw [Matrix.mulVec_smul,hv.2,smul_comm z (r:ℂ)]⟩

theorem conjugate_eigen (n:ι→ℕ) (T:ι→V) (r:ℝ) (v:SpinBasis n→ℂ) (h:actualQ n T*ᵥv=(r:ℂ) •v) : actualQ n T*ᵥcjV v=((-r:ℝ):ℂ) •cjV v := by
  have he:=cj_eigen (actualQ n T) v r h
  rw [actual_imaginary,neg_mulVec] at he
  have hh:=congrArg Neg.neg he
  simpa only [neg_neg,neg_smul,Complex.ofReal_neg] using hh

theorem conjugate_sector (n:ι→ℕ) (T:ι→V) (r:ℝ) (v:SpinBasis n→ℂ) (hv:v∈signedSpace n T r) : cjV v∈signedSpace n T (-r) :=
  ⟨gauss_conj n v hv.1,conjugate_eigen n T r v hv.2⟩

def sectorEquivReal (n:ι→ℕ) (T:ι→V) (r:ℝ) : signedSpace n T r≃ₗ[ℝ]signedSpace n T (-r) where
  toFun v:=⟨cjV v.val,conjugate_sector n T r v.val v.property⟩
  invFun v:=⟨cjV v.val,by simpa only [neg_neg] using conjugate_sector n T (-r) v.val v.property⟩
  left_inv v:=Subtype.ext (cjV_involutive v.val)
  right_inv v:=Subtype.ext (cjV_involutive v.val)
  map_add' v w:=by
    apply Subtype.ext;funext p
    change starRingEnd ℂ (v.val p+w.val p)=starRingEnd ℂ (v.val p)+starRingEnd ℂ (w.val p)
    exact map_add _ _ _
  map_smul' z v:=by
    apply Subtype.ext;funext p
    change starRingEnd ℂ ((z:ℂ)*v.val p)=(z:ℂ)*starRingEnd ℂ (v.val p)
    simp

theorem signed_rank_pair (n:ι→ℕ) (T:ι→V) (r:ℝ) : Module.finrank ℂ (signedSpace n T r)=Module.finrank ℂ (signedSpace n T (-r)) := by
  have h:=(sectorEquivReal n T r).finrank_eq
  rw [←Module.finrank_mul_finrank ℝ ℂ (signedSpace n T r),←Module.finrank_mul_finrank ℝ ℂ (signedSpace n T (-r)),Complex.finrank_real_complex] at h
  omega

#print axioms sectorEquivReal
#print axioms signed_rank_pair
end
end LQG.Geometry.PhysicalSignedVolumeRank
