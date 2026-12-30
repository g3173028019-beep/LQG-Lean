import LQG.Phenomenology.QuantumDensityJostNormalization

/-! # Conserved flux of the actual outgoing lattice mode
For |q|=1, Im q>0, the limiting physical energy is real. The exact
Jacobi row consequently conserves (n+½) Im(conj(F_n) q F_{n+1}).
The F's are flux-normalized by the true asymptotic lattice modes,
not by a free Jacobi replacement at finite volume. -/
namespace LQG.Phenomenology.DensityFlux
open LQG.Phenomenology.DensityWeyl LQG.Phenomenology.DensityThreshold
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

theorem boundaryF_disk (n:ℕ){w:ℂ}(hw:‖w‖<1):boundaryF n w=expansion n 0 w:=by
  have hn:1-w≠0:=by intro he;rw [←sub_eq_zero.mp he,norm_one] at hw;exact (lt_irrefl _ hw)
  rw [boundaryF,boundary_in_disk n hw,mul_div_cancel_left₀ _ hn]

theorem boundaryF_row (n:ℕ){w:ℂ}(hw:‖w‖≤1)(h1:w≠1):
    ((n:ℂ)+1)*(1+w)*boundaryF (n+1) w=
      ((n:ℂ)+3/2)*w*boundaryF (n+2) w+((n:ℂ)+1/2)*boundaryF n w:=by
  obtain ⟨hr,hi⟩:=radial hw
  have ht:=hr.mono_right nhdsWithin_le_nhds
  have hf (k:ℕ):Tendsto (fun r:ℝ=>boundaryF k ((r:ℂ)*w)) (𝓝[<] 1) (𝓝 (boundaryF k w)):=
    (((boundary_continuous k _ hw).tendsto.comp hr).div ((tendsto_const_nhds (x:=(1:ℂ))).sub ht) (sub_ne_zero.mpr h1.symm))
  have hl:=(((ht.const_add 1).const_mul ((n:ℂ)+1)).mul (hf (n+1)))
  have hh:=((ht.const_mul ((n:ℂ)+3/2)).mul (hf (n+2))).add ((hf n).const_mul ((n:ℂ)+1/2))
  apply tendsto_nhds_unique_of_eventuallyEq hl hh
  filter_upwards [hi] with r h
  change ((n:ℂ)+1)*(1+((r:ℂ)*w))*boundaryF (n+1) _=_;simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,boundaryF_disk _ h]
  exact row n h

def flux (q:ℂ)(n:ℕ):ℝ:=((n:ℝ)+1/2)*(conj (boundaryF n (q^2))*q*boundaryF (n+1) (q^2)).im

theorem real_flux_step (a b c:ℝ)(q u v w:ℂ)(hqu:conj q*q=1)
    (hr:(a:ℂ)*q*w+(b:ℂ)*conj q*u=(c:ℂ)*(q+conj q)*v):
    a*(conj v*q*w).im=b*(conj u*q*v).im:=by
  have h:=congrArg (fun z:ℂ=>(conj v*z).im) hr
  simp only [Complex.mul_im,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] at h ⊢
  linarith only [h]

theorem flux_step (n:ℕ){q:ℂ}(hq:‖q‖=1)(hw:q^2≠1):flux q (n+1)=flux q n:=by
  have hqq:conj q*q=1:=by rw [Complex.conj_mul',hq];norm_num
  have hw':‖q^2‖≤1:=by rw [norm_pow,hq,one_pow]
  have h:=boundaryF_row n hw' hw
  let u:=boundaryF n (q^2);let v:=boundaryF (n+1) (q^2);let w:=boundaryF (n+2) (q^2)
  have hr:(((n:ℝ)+3/2:ℝ):ℂ)*q*w+(((n:ℝ)+1/2:ℝ):ℂ)*conj q*u=(((n:ℝ)+1:ℝ):ℂ)*(q+conj q)*v:=by
    push_cast;unfold u v w
    linear_combination -(conj q)*h-((n:ℂ)+3/2)*q*boundaryF (n+2) (q^2)*(hqq)+((n:ℂ)+1)*q*boundaryF (n+1) (q^2)*(hqq)
  have hh:=real_flux_step _ _ _ _ u v w hqq hr
  unfold flux;push_cast;rw [show (n:ℝ)+1+1/2=(n:ℝ)+3/2 by ring];exact hh

theorem flux_constant {q:ℂ}(hq:‖q‖=1)(hw:q^2≠1)(n:ℕ):flux q n=flux q 0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (flux_step n hq hw).trans ih

theorem norm_flux_limit {q:ℂ}(hq:‖q‖=1):
    Tendsto (flux q) atTop (𝓝 ((1/π)*(conj (amplitude (q^2))*q*amplitude (q^2)).im)):=by
  have hw:‖q^2‖≤1:=by rw [norm_pow,hq,one_pow]
  let F:=fun n:ℕ=>boundaryF n (q^2)/(wallis n:ℂ)
  let A:=amplitude (q^2)
  have hf:Tendsto F atTop (𝓝 A):=normalized_mode hw
  have hf':Tendsto (fun n=>F (n+1)) atTop (𝓝 A):=hf.comp (tendsto_add_atTop_nat 1)
  have h:=((U_limit.comp (tendsto_add_atTop_nat 1)).mul ((Complex.continuous_im.tendsto _).comp ((((Complex.continuous_conj.tendsto _).comp hf).mul_const q).mul hf')))
  apply h.congr';filter_upwards with n
  have hu:U (n+1)=((n:ℝ)+1/2)*wallis n*wallis (n+1):=by unfold U;push_cast;linear_combination (wallis (n+1))*c_factor n
  change U (n+1)*(conj (F n)*q*F (n+1)).im=flux q n;rw [hu];unfold F flux
  rw [map_div₀,Complex.conj_ofReal]
  have hr:(wallis n:ℂ)≠0:=by exact_mod_cast (wallis_bounds n).1.ne'
  have hs:(wallis (n+1):ℂ)≠0:=by exact_mod_cast (wallis_bounds (n+1)).1.ne'
  rw [show conj (boundaryF n (q^2))/(wallis n:ℂ)*q*(boundaryF (n+1) (q^2)/(wallis (n+1):ℂ))=
      (conj (boundaryF n (q^2))*q*boundaryF (n+1) (q^2))/↑(wallis n*wallis (n+1):ℝ) by push_cast;ring]
  rw [Complex.div_ofReal_im];field_simp [(wallis_bounds n).1.ne',(wallis_bounds (n+1)).1.ne']

end
end LQG.Phenomenology.DensityFlux
#print axioms LQG.Phenomenology.DensityFlux.flux_constant
#print axioms LQG.Phenomenology.DensityFlux.norm_flux_limit
