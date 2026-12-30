import LQG.Canonical.SingleLoopFormDomain
/-! Zero-frequency solutions in the strictly positive-spin channel.
At the lower endpoint the odd branch vanishes. The even branch of
the original imaginary Euclidean matrix need not alternate (the
phase rotation changes that). Its critical square tail is at least
harmonic, hence it supplies no normalizable zero-mode. This is not
an inference merely from essential self-adjointness. -/
namespace LQG.Canonical.SingleLoop.FullForm
noncomputable section
theorem zero_transfer {x:ℕ→ℂ}(h:∀n,imagPart x n=0)(n:ℕ):
    (hop n:ℂ)*x n=(hop (n+1):ℂ)*x (n+2):=by
  have e:=h (n+1)
  rw [imag_succ] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
theorem ratio_exact(n:ℕ):((n:ℝ)+2)*hop (2*n)^2-((n:ℝ)+1)*hop (2*n+1)^2=1/16:=by
  unfold hop spin;push_cast;ring
theorem critical_mass {x:ℕ→ℂ}(h:∀n,imagPart x n=0)(n:ℕ):
    ‖x 0‖^2≤((n:ℝ)+1)*‖x (2*n)‖^2:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have e:=congrArg norm (zero_transfer h (2*n))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hop_pos _)] at e
    have e2:=congrArg (fun r:ℝ=>r^2) e
    simp only [mul_pow] at e2
    have v:((n:ℝ)+1)*‖x (2*n)‖^2≤((n:ℝ)+2)*‖x (2*n+2)‖^2:=by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (hop_pos (2*n+1)))).mp
      nlinarith only [congrArg (fun a:ℝ=>a*‖x (2*n)‖^2) (ratio_exact n),
        congrArg (fun a:ℝ=>((n:ℝ)+2)*a) e2,sq_nonneg ‖x (2*n)‖]
    rw [Nat.mul_succ,Nat.cast_succ];linarith only [ih,v]
theorem no_normal_zero {x:ℕ→ℂ}(hx:sqsum x)(h:∀n,imagPart x n=0):∀n,x n=0:=by
  have ez:x 0=0:=by
    by_contra nz
    have hv:0<‖x 0‖^2:=sq_pos_of_pos (norm_pos_iff.mpr nz)
    have hs:Summable (fun n:ℕ=>‖x (2*n)‖^2):=
      hx.comp_injective (show Function.Injective (fun n:ℕ=>2*n) by intro i j e;change 2*i=2*j at e;omega)
    have comp:Summable (fun n:ℕ=>‖x 0‖^2/((n:ℝ)+1)):=by
      apply Summable.of_nonneg_of_le (fun n=>by positivity) _ hs
      intro n;apply (div_le_iff₀ (by positivity)).mpr;simpa only [mul_comm] using critical_mass h n
    have harm:Summable (fun n:ℕ=>1/((n:ℝ)+1)):=by
      convert comp.mul_left (‖x 0‖^2)⁻¹ using 2 with n
      field_simp [hv.ne',show (n:ℝ)+1≠0 by positivity]
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f:=fun n:ℕ=>1/(n:ℝ)) 1).mp
    simpa only [Nat.cast_add,Nat.cast_one] using harm
  have odd:x 1=0:=by
    have e:=h 0;rw [imag0] at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (hop_pos 0).ne'))
  intro k;induction k using Nat.twoStepInduction with
  | zero=>exact ez
  | one=>exact odd
  | more n hn _=>
    have e:=zero_transfer h n;rw [hn,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast (hop_pos (n+1)).ne')
theorem no_zero_on_Haar (x:CharacterSpace.sector)(h:∀n,imagPart (wave x) n=0):x=0:=by
  have z:=no_normal_zero (wave_sq x) h
  apply CharacterSpace.basis.repr.injective;ext n
  have v:=congrArg norm (z n)
  simp only [wave,twist_norm,norm_zero,norm_eq_zero] at v
  simpa only [map_zero,lp.coeFn_zero,Pi.zero_apply] using v
#print axioms critical_mass
#print axioms no_normal_zero
#print axioms no_zero_on_Haar
end
end LQG.Canonical.SingleLoop.FullForm
