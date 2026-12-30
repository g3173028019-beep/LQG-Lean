import LQG.Canonical.VarCommutator
import LQG.Geometry.ALVolumeSpectral

/-! The exact Tikhonov prescription of Varadarajan 2205.10779v2 footnote 4
and §3.4.3: for O=V^(2/3), it is (O+τ)^(-2) O, NOT O⁻¹ on its kernel.
The numerical density convention is kept as an explicit positive factor. -/
namespace LQG.Canonical.VarTetra.RSInverse
noncomputable section
open Filter Topology Matrix
open LQG.Geometry.ALVolumeSpectral
variable {I:Type} [Fintype I] [DecidableEq I]
def volumePower (s:ℝ):ℝ:=s^(2/3:ℝ)
def invCoeff (a s:ℝ):ℝ:=a*(volumePower s)⁻¹
def regCoeff (a t s:ℝ):ℝ:=a*volumePower s/(volumePower s+t)^2
theorem power_zero:volumePower 0=0:=Real.zero_rpow (by norm_num)
theorem power_pos {s:ℝ} (hs:0<s):0<volumePower s:=Real.rpow_pos_of_pos hs _
theorem scalar_limit (a:ℝ) {s:ℝ} (hs:0≤s):
    Tendsto (fun t=>regCoeff a t s) (𝓝[>] 0) (𝓝 (invCoeff a s)):=by
  rcases eq_or_lt_of_le hs with h|h
  · subst s;simpa [regCoeff,invCoeff,power_zero] using
      (tendsto_const_nhds (x:=0): Tendsto (fun _:ℝ=>(0:ℝ)) (𝓝[>] 0) (𝓝 0))
  · have hO:0<volumePower s:=power_pos h
    have hc:ContinuousAt (fun t=>regCoeff a t s) 0:=by unfold regCoeff;fun_prop (disch:=simp [hO.ne'])
    have at0: regCoeff a 0 s=invCoeff a s:=by unfold regCoeff invCoeff;simp only [add_zero];field_simp [hO.ne']
    rw [←at0];exact hc.tendsto.mono_left nhdsWithin_le_nhds

def inverse (a:ℝ) (V:Mat I) (hV:V.IsHermitian):Mat I:=hV.cfc (invCoeff a)
def regulated (a t:ℝ) (V:Mat I) (hV:V.IsHermitian):Mat I:=hV.cfc (regCoeff a t)
theorem eigen (a:ℝ) (V:Mat I) (hV:V.IsHermitian) (w:I→ℂ) {s:ℝ} (he:V*ᵥw=(s:ℂ) •w):
    inverse a V hV*ᵥw=(invCoeff a s:ℂ) •w:=function_on_eigen _ _ _ _ _ he
theorem analytic_inverse (a:ℝ) (V:Mat I) (hV:V.IsHermitian) (w:I→ℂ) {s:ℝ} (hs:0≤s)
    (he:V*ᵥw=(s:ℂ) •w):
    Tendsto (fun t=>regulated a t V hV*ᵥw) (𝓝[>] 0) (𝓝 (inverse a V hV*ᵥw)):=by
  rw [eigen _ _ _ _ he]
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (scalar_limit a hs)
  have h':Tendsto (fun t=>(regCoeff a t s:ℂ) •w) (𝓝[>] 0) (𝓝 ((invCoeff a s:ℂ) •w)):=h.smul_const _
  exact h'.congr (fun t=>(function_on_eigen V hV (regCoeff a t) w s he).symm)
theorem annihilates (a:ℝ) (V:Mat I) (hV:V.IsHermitian) (w:I→ℂ) (hw:V*ᵥw=0):
    inverse a V hV*ᵥw=0:=by
  have he:V*ᵥw=((0:ℝ):ℂ) •w:=by simpa using hw
  simpa [invCoeff,power_zero] using eigen a V hV w he
theorem volume_readout {a s:ℝ} (ha:0<a) (hs:0<s):
    answer (invCoeff a s)=3*a^2*s^(-(4/3):ℝ)/(64*Real.pi^2) ∧ 0<answer (invCoeff a s):=by
  have hp:0<volumePower s:=power_pos hs
  have law:(volumePower s)^2=s^(4/3:ℝ):=by
    unfold volumePower;rw [←Real.rpow_mul_natCast hs.le];norm_num
  constructor
  · unfold answer invCoeff
    rw [mul_pow,inv_pow,law,Real.rpow_neg hs.le];ring
  · unfold answer invCoeff;positivity
#print axioms analytic_inverse
#print axioms annihilates
#print axioms volume_readout
end
end LQG.Canonical.VarTetra.RSInverse
