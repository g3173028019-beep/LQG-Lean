import LQG.Canonical.ChangingSpinDaughterResolvent
import LQG.Canonical.ChangingSpinSpineComparison

namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open MeasureTheory
open scoped InnerProductSpace

theorem norm_before (g c r:ℝ) (hr:0<r) (n:ℕ):
    ‖before g c r hr n‖≤(n:ℝ)*‖sol g c r hr 0‖:=by
  cases n with
  | zero=>simp [before]
  | succ k=>simpa only [before,Nat.cast_succ] using norm_compare g c r hr k
/-- Positive coupling of a plus edge in norm; its actual amplitude is negative. -/
def U:ℝ:=|up|
theorem U_pos : 0<U:=by unfold U up;apply abs_pos.mpr;exact neg_ne_zero.mpr (by positivity)
def factor (g c r:ℝ) (n:ℕ):ℝ:=
  ((n:ℝ)+1)*(‖spectralZ c r-(d g:ℂ)‖+2*dn)
theorem daughter_norm (g c r:ℝ) (hr:0<r) (n:ℕ):
    U*‖operator g c r hr (ket (daughter n))‖≤1+factor g c r n*‖sol g c r hr 0‖:=by
  let v:=sol g c r hr;let u:=operator g c r hr (ket (daughter n));let z:=spectralZ c r-(d g:ℂ)
  have dn0:0≤dn:=by unfold dn;positivity
  have nd:‖(dn:ℂ)‖=dn:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg dn0]
  have nu:‖(up:ℂ)‖=U:=by rw [Complex.norm_real,Real.norm_eq_abs]
  have eq: (up:ℂ) •u=ket (spine n)+z •v n-(dn:ℂ) •v (n+1)-(dn:ℂ) •before g c r hr n:=
    daughter_resolvent g c r hr n
  have m:=norm_sub_le (ket (spine n)+z •v n-(dn:ℂ) •v (n+1)) ((dn:ℂ) •before g c r hr n)
  have k:=norm_sub_le (ket (spine n)+z •v n) ((dn:ℂ) •v (n+1))
  have l:=norm_add_le (ket (spine n)) (z •v n)
  rw [←eq,norm_smul,nu,norm_smul,nd] at m
  rw [norm_smul,nd] at k;rw [ket_norm,norm_smul] at l
  have vp:=mul_le_mul_of_nonneg_left (norm_compare g c r hr (n+1)) dn0
  have vn:=mul_le_mul_of_nonneg_left (norm_compare g c r hr n) (norm_nonneg z)
  have vb:=mul_le_mul_of_nonneg_left (norm_before g c r hr n) dn0
  push_cast at vp;change U*‖u‖≤1+(((n:ℝ)+1)*(‖z‖+2*dn))*‖v 0‖
  change dn*‖v (n+1)‖≤_ at vp;change ‖z‖*‖v n‖≤_ at vn
  dsimp only [v] at *;nlinarith only [m,k,l,vp,vn,vb]
/-- Upper bound in terms of the physical bare line shape. This retains the
term proportional to the regulator, which disappears only after inversion. -/
theorem daughter_response (g c r:ℝ) (hr:0<r) (n:ℕ) (μ ν:Measure ℝ)
    (h:WordLaw.StieltjesAt g (daughter n) μ) (j:Stieltjes g ν):
    U^2*(∫t,poisson c r t ∂μ)≤2*r+2*(factor g c r n)^2*(∫t,poisson c r t ∂ν):=by
  obtain ⟨u,hu,eu⟩:=h c r hr;obtain ⟨v,hv,ev⟩:=j c r hr
  have nz:(spectralZ c r).im≠0:=by simp [spectralZ,hr.ne']
  have hw:=unique g nz (operator_graph g c r hr (ket (daughter n))) hu
  have hv':=unique g nz (solves g c r hr 0) hv
  have A:=source_im g c r hu; have B:=source_im g c r hv
  rw [ket_eval] at A B
  rw [←eu,←ev,A,B]
  have norm:=daughter_norm g c r hr n
  rw [hw,hv'] at norm
  have S: (U*‖u‖)^2≤(1+factor g c r n*‖v‖)^2:=(sq_le_sq₀ (mul_nonneg U_pos.le (norm_nonneg _))
    (by unfold factor dn;positivity)).mpr norm
  have L:(U*‖u‖)^2≤2+2*(factor g c r n*‖v‖)^2:=by
    nlinarith only [S,sq_nonneg (1-factor g c r n*‖v‖)]
  nlinarith only [mul_le_mul_of_nonneg_left L hr.le]
#print axioms daughter_norm
#print axioms daughter_response
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
