import LQG.Geometry.BianchiLength
import LQG.Geometry.HalfSpinAngles
import LQG.Canonical.EntireHalfSpinVolume
import LQG.Canonical.LorentzianWedge

namespace LQG.Geometry.BianchiHalfSpectrum
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.AngleMatrix LQG.Geometry.AngleSpectral
open LQG.Geometry.HalfSpinAngles LQG.Geometry.WedgeFlux
open LQG.Geometry.BianchiLength (length volume length_eigen)
open LQG.Canonical.CoarseTetra (S Tt physical retained_nonzero)
open LQG.Canonical.VarTetra.Realized (root3 root3_positive)
open LQG.Canonical.WedgeDynamics (D radial)

def vB (κ:ℝ) := (1/Real.sqrt 6)*LQG.Canonical.VarTetra.Realized.volume κ

theorem vB_pos (κ:ℝ) (hk:0<κ) : 0<vB κ :=
  mul_pos (by positivity) (LQG.Canonical.VarTetra.Realized.volume_pos hk)

theorem vB_sq (κ:ℝ) (hk:0<κ) : (vB κ)^2=κ^3*root3/48 := by
  change ((1/Real.sqrt 6)*Real.sqrt (κ^3*root3/8))^2=_
  have hp:0≤κ^3*root3/8 := by positivity [root3_positive]
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt (by norm_num:0≤(6:ℝ)),Real.sq_sqrt hp]
  ring

theorem volume_on_half (κ:ℝ) (w:B→ℂ) (hw:gauss (geomLegs n) w) : volume κ n*ᵥw=(vB κ:ℂ) •w := by
  change (((1/Real.sqrt 6:ℝ):ℂ) • LQG.Geometry.FourVolumeRegularizations.RSvolume κ n)*ᵥw=_
  rw [smul_mulVec,LQG.Canonical.CoarseTetra.Full.whole_RS κ hw,smul_smul,←Complex.ofReal_mul]
  rfl

theorem wedge_S : normSquared n 0 1*ᵥS=(3/4:ℂ) •S := by
  have h : D 0 1*ᵥS=(-3/4:ℂ) •S := by
    have h' := pair_dot_eigen n 0 1 (by decide) 0 S (by simpa using pair_S)
    norm_num [D,c] at h' ⊢ <;>exact h'
  have h' := radial 0 1 (by decide) S (-3/4) (by exact_mod_cast h)
  norm_num at h' ⊢ <;>exact h'

theorem wedge_Tt : normSquared n 0 1*ᵥTt=(1/4:ℂ) •Tt := by
  have h : D 0 1*ᵥTt=(1/4:ℂ) •Tt := by
    have h' := pair_dot_eigen n 0 1 (by decide) 2 Tt (by simpa using pair_Tt)
    norm_num [D,c] at h' ⊢ <;>exact h'
  have h' := radial 0 1 (by decide) Tt (1/4) (by norm_num; exact h)
  norm_num at h' ⊢ <;>exact h'

def coeff (κ y:ℝ) := Real.sqrt ((vB κ)⁻¹*(κ^4*y)*(vB κ)⁻¹)/2

theorem coeff_nonneg (κ y:ℝ) : 0≤coeff κ y := by unfold coeff; positivity

theorem coeff_sq (κ y:ℝ) (hk:0<κ) (hy:0≤y) : (coeff κ y)^2=12*κ*y/root3 := by
  have hp:0≤(vB κ)⁻¹*(κ^4*y)*(vB κ)⁻¹ := by positivity [vB_pos κ hk]
  unfold coeff
  rw [div_pow,Real.sq_sqrt hp]
  calc
    _ = κ^4*y/(4*(vB κ)^2) := by field_simp [(vB_pos κ hk).ne'] <;>ring
    _ = κ^4*y/(4*(κ^3*root3/48)) := by rw [vB_sq κ hk]
    _ = _ := by field_simp [hk.ne',root3_positive.ne'] <;>ring

theorem root3_recip : (3:ℝ)/root3=root3 := by
  apply (div_eq_iff root3_positive.ne').mpr
  exact (Real.mul_self_sqrt (by norm_num:0≤(3:ℝ))).symm

theorem coeff_S (κ:ℝ) (hk:0<κ) : coeff κ (3/4)=Real.sqrt (3*κ*root3) := by
  have h:0≤3*κ*root3:=by positivity [root3_positive]
  have hh : (coeff κ (3/4))^2=(Real.sqrt (3*κ*root3))^2 := by
    rw [coeff_sq κ _ hk (by norm_num),Real.sq_sqrt h]
    calc _ = (3*κ)*(3/root3) := by ring
         _ = _ := by rw [root3_recip]
  nlinarith [coeff_nonneg κ (3/4), Real.sqrt_nonneg (3*κ*root3)]

theorem coeff_Tt (κ:ℝ) (hk:0<κ) : coeff κ (1/4)=Real.sqrt (κ*root3) := by
  have h:0≤κ*root3:=by positivity [root3_positive]
  have hh : (coeff κ (1/4))^2=(Real.sqrt (κ*root3))^2 := by
    rw [coeff_sq κ _ hk (by norm_num),Real.sq_sqrt h]
    calc _ = κ*(3/root3) := by ring
         _ = _ := by rw [root3_recip]
  nlinarith [coeff_nonneg κ (1/4), Real.sqrt_nonneg (κ*root3)]

theorem length_S (κ:ℝ) (hk:0<κ) : length κ n 0 1*ᵥS=(Real.sqrt (3*κ*root3):ℂ) •S := by
  have h:=length_eigen κ n 0 1 (by decide) S (vB κ) (3/4) (volume_on_half κ S physical.1) (by simpa using wedge_S)
  change length κ n 0 1*ᵥS=(coeff κ (3/4):ℂ) •S at h
  rwa [coeff_S κ hk] at h

theorem length_Tt (κ:ℝ) (hk:0<κ) : length κ n 0 1*ᵥTt=(Real.sqrt (κ*root3):ℂ) •Tt := by
  have h:=length_eigen κ n 0 1 (by decide) Tt (vB κ) (1/4) (volume_on_half κ Tt physical.2) (by simpa using wedge_Tt)
  change length κ n 0 1*ᵥTt=(coeff κ (1/4):ℂ) •Tt at h
  rwa [coeff_Tt κ hk] at h

/-- Eq.55 + Eq.61 + Eq.37 imply the same two spectral values as §4.2
 but the actual k=0 state (pair Casimir 0) has the larger, not smaller,
 length. The k=1 state (pair Casimir 2) has the smaller length. -/
theorem labels_order (κ:ℝ) (hk:0<κ) : Real.sqrt (κ*root3)<Real.sqrt (3*κ*root3) := by
  apply Real.sqrt_lt_sqrt (by positivity [root3_positive])
  have hp:0<κ*root3:=mul_pos hk root3_positive
  nlinarith

#print axioms volume_on_half
#print axioms wedge_S
#print axioms wedge_Tt
#print axioms coeff_S
#print axioms coeff_Tt
#print axioms length_S
#print axioms length_Tt
#print axioms labels_order
end
end LQG.Geometry.BianchiHalfSpectrum
