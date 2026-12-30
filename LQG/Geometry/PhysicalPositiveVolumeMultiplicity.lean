import LQG.Geometry.PhysicalVolumeFourthPower
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace LQG.Geometry.PhysicalPositiveVolumeMultiplicity
noncomputable section
open Matrix Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Geometry.PhysicalSignedVolumeRank (signedSpace signed_rank_pair)
open LQG.Geometry.PhysicalVolumeFourthPower
variable {ι:Type} [Fintype ι] [LinearOrder ι]

def volumeSpace (κ:ℝ) (n:ι→ℕ) (T:ι→V) (ℓ:ℝ) : Submodule ℂ (SpinBasis n→ℂ) where
  carrier := {v | gauss (geomLegs n) v ∧ Vop κ n T*ᵥv=(ℓ:ℂ) •v}
  zero_mem' := ⟨fun _=>Matrix.mulVec_zero _,by simp⟩
  add_mem' hv hw := ⟨fun a=>by rw [Matrix.mulVec_add,hv.1 a,hw.1 a,add_zero],by rw [Matrix.mulVec_add,hv.2,hw.2,smul_add]⟩
  smul_mem' z v hv := ⟨fun a=>by rw [Matrix.mulVec_smul,hv.1 a,smul_zero],by rw [Matrix.mulVec_smul,hv.2,smul_comm z (ℓ:ℂ)]⟩

theorem positive_volume_split (κ ℓ:ℝ) (hκ:0<κ) (hℓ:0<ℓ) (n:ι→ℕ) (T:ι→V) :
    volumeSpace κ n T ℓ=signedSpace n T (signedRadius κ ℓ) ⊔ signedSpace n T (-signedRadius κ ℓ) := by
  let r:=signedRadius κ ℓ
  let Q:=actualQ n T
  have hr:(r:ℂ)≠0 := by exact_mod_cast (radius_pos κ ℓ hκ hℓ).ne'
  apply le_antisymm
  · intro v hv
    have hV : gauss (geomLegs n) v ∧ Vop κ n T*ᵥv=(ℓ:ℂ) •v := hv
    have hQ2 : (Q*Q)*ᵥv=((r:ℂ)^2) •v := volume_eigen_square κ ℓ hκ n T v hV.2
    let z:= (r:ℂ)⁻¹ • (Q*ᵥv)
    have hgz:gauss (geomLegs n) z := by
      intro a;unfold z
      rw [Matrix.mulVec_smul,(actual_preserves_gauss n T v hV.1) a,smul_zero]
    have hz : Q*ᵥz=(r:ℂ) •v := by
      unfold z
      rw [Matrix.mulVec_smul,mulVec_mulVec,hQ2,smul_smul]
      have hs:(r:ℂ)⁻¹*(r:ℂ)^2=(r:ℂ) := by field_simp [hr] <;> ring
      rw [hs]
    have hq : Q*ᵥv=(r:ℂ) •z := by unfold z;rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    let u:=(1/2:ℂ) •(v+z)
    let w:=(1/2:ℂ) •(v-z)
    have hu:u∈signedSpace n T r := by
      constructor
      · intro a;unfold u;rw [Matrix.mulVec_smul,Matrix.mulVec_add,hV.1 a,hgz a,add_zero,smul_zero]
      · change Q*ᵥu=(r:ℂ) •u
        unfold u
        rw [Matrix.mulVec_smul,Matrix.mulVec_add,hq,hz]
        funext p
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
    have hw:w∈signedSpace n T (-r) := by
      constructor
      · intro a;unfold w;rw [Matrix.mulVec_smul,Matrix.mulVec_sub,hV.1 a,hgz a,sub_zero,smul_zero]
      · change Q*ᵥw=((-r:ℝ):ℂ) •w
        unfold w
        rw [Matrix.mulVec_smul,Matrix.mulVec_sub,hq,hz]
        funext p
        simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_neg]
        ring
    have hsum:u+w=v := by unfold u w;funext p;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [←hsum]
    exact (signedSpace n T r⊔signedSpace n T (-r)).add_mem (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hw)
  · apply sup_le
    · intro v hv
      exact ⟨hv.1,by rw [V_eigen κ n T v r hv.2,shape_radius κ ℓ hκ hℓ]⟩
    · intro v hv
      exact ⟨hv.1,by rw [V_eigen κ n T v (-r) hv.2,shape_negative_radius κ ℓ hκ hℓ]⟩

theorem opposite_disjoint (n:ι→ℕ) (T:ι→V) (r:ℝ) (hr:0<r) : Disjoint (signedSpace n T r) (signedSpace n T (-r)) := by
  rw [Submodule.disjoint_def]
  intro v hv hw
  by_contra hv0
  have he : (r:ℂ) •v=((-r:ℝ):ℂ) •v := hv.2.symm.trans hw.2
  have hsc := smul_left_injective ℂ hv0 he
  have hR:r=-r:=by exact_mod_cast hsc
  linarith

theorem even_positive_volume_rank (κ ℓ:ℝ) (hκ:0<κ) (hℓ:0<ℓ) (n:ι→ℕ) (T:ι→V) : Even (Module.finrank ℂ (volumeSpace κ n T ℓ)) := by
  let r:=signedRadius κ ℓ
  let U:=signedSpace n T r
  let W:=signedSpace n T (-r)
  have hd:Disjoint U W := opposite_disjoint n T r (radius_pos κ ℓ hκ hℓ)
  have hr:Module.finrank ℂ U=Module.finrank ℂ W := signed_rank_pair n T r
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hd.eq_bot,finrank_bot,add_zero] at hsum
  have hs:volumeSpace κ n T ℓ=U⊔W := positive_volume_split κ ℓ hκ hℓ n T
  rw [hs,hsum,hr]
  exact Even.add_self _

#print axioms positive_volume_split
#print axioms even_positive_volume_rank
end
end LQG.Geometry.PhysicalPositiveVolumeMultiplicity
