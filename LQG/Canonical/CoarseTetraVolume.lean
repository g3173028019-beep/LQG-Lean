import LQG.Canonical.CoarseTetraProjection
import LQG.Canonical.VarHalfSpinWitness

/-! Fixed fusion-channel comparison of two actual nonlinearly-related
observables. It is not sound even on Gauss-invariant states to reconstruct
the fine volume by first compressing the signed triple and only then
taking its absolute square root. This contrasts projecting V itself,
as opposed to a replacement rule for its primitive flux operators. -/
namespace LQG.Canonical.CoarseTetra
noncomputable section
open Matrix LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open LQG.Geometry.HalfSpinActual LQG.Geometry.TetraGrasp LQG.Geometry.PauliGrasp
open LQG.Geometry.FourVolumeRegularizations LQG.Geometry.FluxTetrahedron
open LQG.Canonical.VarTetra LQG.Canonical.VarTetra.ALCones LQG.Canonical.VarTetra.Realized
def area3:Mat B:=actualQ n edge
theorem tetra_sign:sigma edge=4:=by
  have h0:=original (0:E); have h1:=original (1:E); have h2:=original (2:E); have h3:=original (3:E)
  norm_num [tri,chirality] at h0 h1 h2 h3
  norm_num [sigma,h0,h1,h2,h3]
theorem sign_on_gauss (w:B→ℂ) (hw:gauss (geomLegs n) w):
    area3*ᵥw=(4:ℂ) •(q*ᵥw):=by
  simpa [area3,tetra_sign,g012,q] using Gauss_signed_AL n edge w hw
theorem compressed_signed: sandwich area3*ᵥTt=0:=by
  rw [sandwich_action,channels.2,sign_on_gauss _ physical.2,mixing.2,turns,turns,channels.1,smul_zero,smul_zero]
theorem mode (s:ℝ) (hs:s^2=3):
    area3*ᵥeigenstate (s:ℂ)=(s:ℂ) •eigenstate (s:ℂ):=by
  rw [sign_on_gauss _ (eigenstate_gauss _),q,eigenstate_grasp s hs,smul_smul]
  congr 1;push_cast;ring
theorem expansion (s:ℝ):eigenstate (s:ℂ)+eigenstate ((-s:ℝ):ℂ)=(2*Complex.I:ℂ) •Tt:=by
  funext i;simp [eigenstate,oriented,Tt,pack,toState,sample,pair];ring
theorem tetra_volume (κ:ℝ):Vop κ n edge*ᵥTt=(volume κ:ℂ) •Tt:=by
  have h3:root3^2=3:=Real.sq_sqrt (by norm_num)
  have P:=V_eigen κ n edge (eigenstate (root3:ℂ)) root3 (mode _ h3)
  have M:=V_eigen κ n edge (eigenstate ((-root3:ℝ):ℂ)) (-root3) (mode _ (by simpa using h3))
  have heq:shape κ root3=volume κ:=by simp [shape,volume,abs_of_pos root3_positive]
  have hn:shape κ (-root3)=volume κ:=by simpa [shape,abs_neg] using heq
  rw [heq] at P;rw [hn] at M
  have h: (2*Complex.I:ℂ) •(Vop κ n edge*ᵥTt)=(2*Complex.I:ℂ) •((volume κ:ℂ) •Tt):=by
    calc
      _=Vop κ n edge*ᵥ(eigenstate (root3:ℂ)+eigenstate ((-root3:ℝ):ℂ)):=by rw [expansion,mulVec_smul]
      _=_:=by rw [mulVec_add,P,M,←smul_add,expansion,smul_comm]
  funext s
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) (congrFun h s)
theorem lost_volume {κ:ℝ} (hk:0<κ):
    sandwich (Vop κ n edge)*ᵥTt=(volume κ:ℂ) •Tt ∧
    sandwich (Vop κ n edge)*ᵥTt≠0 ∧ cfc (shape κ) (sandwich area3)*ᵥTt=0:=by
  have a:sandwich (Vop κ n edge)*ᵥTt=(volume κ:ℂ) •Tt:=by
    rw [sandwich_action,channels.2,tetra_volume,turns,channels.2]
  refine ⟨a,a ▸ smul_ne_zero (Complex.ofReal_ne_zero.mpr (volume_pos hk).ne') retained_nonzero,?_⟩
  have hh:=(sandwich_herm area3 (actual_herm n edge))
  rw [hh.cfc_eq]
  have hx:sandwich area3*ᵥTt=((0:ℝ):ℂ) •Tt:=by simpa using compressed_signed
  simpa [shape] using LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hh (shape κ) Tt 0 hx
#print axioms compressed_signed
#print axioms lost_volume
end
end LQG.Canonical.CoarseTetra
