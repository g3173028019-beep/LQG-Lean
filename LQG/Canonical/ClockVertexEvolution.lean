import LQG.Canonical.ClockNegativeReadout
/-! Exact lapse-time Schrödinger evolution of the parent under the local
positive-spectral-root prescription for the AALM zero/one-loop vertex.
Time absorbs the common physical-clock normalization of (III.105). -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def phase(e t:ℝ):ℂ:=(Real.cos (e*t):ℂ)-Complex.I*(Real.sin (e*t):ℂ)
theorem phase_tangent(e t:ℝ):HasDerivAt (phase e) (-Complex.I*(e:ℂ)*phase e t) t:=by
  have h:HasDerivAt (fun z:ℝ=>e*z) e t:=by simpa using (hasDerivAt_id t).const_mul e
  unfold phase
  apply (h.cos.ofReal_comp.sub (h.sin.ofReal_comp.const_mul Complex.I)).congr_deriv
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination -(e:ℂ)*(Real.sin (e*t):ℂ)*Complex.I_sq
theorem phase_re(e t:ℝ):(phase e t).re=Real.cos (e*t):=by
  simp only [phase,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im];ring
theorem phase_im(e t:ℝ):(phase e t).im= -Real.sin (e*t):=by
  simp only [phase,Complex.sub_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im];ring
theorem phase_unit(e t:ℝ):star (phase e t)*phase e t=1:=by
  suffices h:Complex.normSq (phase e t)=1 by simp [mul_comm,Complex.mul_conj,Complex.star_def,h]
  rw [Complex.normSq_apply,phase_re,phase_im]
  nlinarith only [Real.sin_sq_add_cos_sq (e*t)]
namespace Roots
variable {p:InputData} (r:p.Roots)
def wave(w:B→ℂ)(t:ℝ):B⊕Rows→ℂ:=
  ∑i:Fin 4,((r.prob i:ℂ)*phase (Real.sqrt (r.value i)) t) •p.eigenstate (r.value i) w
def amplitude(t:ℝ):ℂ:=∑i:Fin 4,(r.prob i:ℂ)*phase (Real.sqrt (r.value i)) t
theorem initial (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0):r.wave w 0=vacuum w:=by
  simpa [wave,phase] using (r.resolution w hw u hg).symm
theorem old_component (w:B→ℂ) (t:ℝ):
    (fun b:B=>r.wave w t (.inl b))=r.amplitude t •w:=by
  funext b; simp [wave,amplitude,eigenstate,packet,amplitudes,Finset.sum_apply,Finset.sum_mul]
theorem schrodinger (w:B→ℂ) (hw:gauss leg w) (t:ℝ):
    HasDerivAt (r.wave w) ((-Complex.I) •(p.obs Real.sqrt*ᵥr.wave w t)) t:=by
  have eig(i:Fin 4):p.obs Real.sqrt*ᵥp.eigenstate (r.value i) w=
      (Real.sqrt (r.value i):ℂ) •p.eigenstate (r.value i) w:=
    LQG.Geometry.ALVolumeSpectral.function_on_eigen _ (symmetric _ _ _ _ _ _) _ _ _
      (p.secular_state _ (r.off i) (r.root i) w hw)
  apply hasDerivAt_pi.mpr;intro j
  simp only [wave,Matrix.mulVec_sum,mulVec_smul,eig,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
  apply (HasDerivAt.fun_sum fun (i:Fin 4) (_:i∈(univ:Finset (Fin 4)))=>
    ((phase_tangent (Real.sqrt (r.value i)) t).const_mul (r.prob i:ℂ)).mul_const (p.eigenstate (r.value i) w j)).congr_deriv
  apply sum_congr rfl;intro i _;ring
#print axioms old_component
#print axioms schrodinger
end Roots
end
end LQG.Canonical.ChildOpen.InputData
