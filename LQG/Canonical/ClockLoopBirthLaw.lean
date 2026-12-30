import LQG.Canonical.ClockGraphBorn
/-! Exact one-special-loop Born probability, including interference
between all four spectral phases of the AALM scalar-clock vertex. -/
namespace LQG.Canonical.ChildOpen.InputData.Roots
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
variable {p:InputData} (r:p.Roots)
def energy(i:Fin 4):ℝ:=Real.sqrt (r.value i)
def gap(i j:Fin 4):ℝ:=(r.energy i-r.energy j)/2
def birth(t:ℝ):ℝ:=∑i:Fin 4,∑j:Fin 4,2*(r.prob i*r.prob j)*Real.sin (r.gap i j*t)^2
theorem return_re(t:ℝ):(r.amplitude t).re=∑i:Fin 4,r.prob i*Real.cos (r.energy i*t):=by
  simp only [amplitude,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,phase_re,energy]
theorem return_im(t:ℝ):(r.amplitude t).im= -(∑i:Fin 4,r.prob i*Real.sin (r.energy i*t)):=by
  simp only [amplitude,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,phase_im,mul_neg,sum_neg_distrib,energy]
theorem return_square(t:ℝ):Complex.normSq (r.amplitude t)=
    ∑i:Fin 4,∑j:Fin 4,r.prob i*r.prob j*Real.cos ((r.energy i-r.energy j)*t):=by
  rw [Complex.normSq_apply,r.return_re,r.return_im]
  have prod(i j:Fin 4):r.prob i*r.prob j*Real.cos ((r.energy i-r.energy j)*t)=
      (r.prob i*Real.cos (r.energy i*t))*(r.prob j*Real.cos (r.energy j*t))+
      (r.prob i*Real.sin (r.energy i*t))*(r.prob j*Real.sin (r.energy j*t)):=by
    rw [sub_mul,Real.cos_sub];ring
  simp_rw [prod,sum_add_distrib,←mul_sum];rw [←sum_mul,←sum_mul];ring
theorem birth_normalization (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0) (t:ℝ):
    r.birth t=1-Complex.normSq (r.amplitude t):=by
  have item(i j:Fin 4):2*(r.prob i*r.prob j)*Real.sin (r.gap i j*t)^2=
      (r.prob i*r.prob j)-r.prob i*r.prob j*Real.cos ((r.energy i-r.energy j)*t):=by
    rw [show (r.energy i-r.energy j)*t=2*(r.gap i j*t) by unfold gap;ring,Real.cos_two_mul_eq_one_sub];ring
  unfold birth; simp_rw [item,sum_sub_distrib];rw [←r.return_square]
  simp_rw [←mul_sum,r.total_mass w hw u hg,mul_one]
  rw [r.total_mass w hw u hg]
theorem actual_child_birth (w:B→ℂ) (hw:gauss leg w) (u:star w ⬝ᵥw=1) (hg:p.κ₁≠0) (t:ℝ):
    star (r.childPart w t) ⬝ᵥr.childPart w t=(r.birth t:ℂ):=by
  rw [r.child_norm w hw u hg,r.birth_normalization w hw u hg]
theorem strict_birth (hg:p.κ₁≠0) (d:0<r.gap 3 0) (t:ℝ) (ht:0<t) (bound:t<Real.pi/r.gap 3 0):
    0<r.birth t:=by
  have hp(i:Fin 4):0<r.prob i:=(p.fractional _ (r.off i) hg).1
  have nn(i j:Fin 4):0≤2*(r.prob i*r.prob j)*Real.sin (r.gap i j*t)^2:=by positivity [hp i,hp j]
  have sn:0<Real.sin (r.gap 3 0*t):=Real.sin_pos_of_pos_of_lt_pi (mul_pos d ht) (by
    have h: t*r.gap 3 0<Real.pi:=(lt_div_iff₀ d).mp bound
    simpa [mul_comm] using h)
  apply sum_pos' (fun i _=>sum_nonneg (fun j _=>nn i j))
  refine ⟨3,mem_univ _,sum_pos' (fun j _=>nn 3 j) ⟨0,mem_univ _,?_⟩⟩
  exact mul_pos (mul_pos (by norm_num) (mul_pos (hp 3) (hp 0))) (sq_pos_of_pos sn)
#print axioms return_square
#print axioms actual_child_birth
#print axioms strict_birth
end
end LQG.Canonical.ChildOpen.InputData.Roots
