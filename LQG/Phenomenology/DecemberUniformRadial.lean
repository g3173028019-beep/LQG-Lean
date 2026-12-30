import LQG.Phenomenology.DecemberRadialModes

/-!
# The real direction-independent estimate for the mLQC-I Hamiltonian
Direct proof of Gan et al. arXiv:2604.08912v2 (44) for their γ=19/80,
all mean phases B and all trace-free perturbations, using the actual
Hamiltonian, actual scalar derivative, and 48 signed Fourier modes.
The norm χ is not assumed small. The two regimes close by a rational gap.
-/
namespace LQG.Phenomenology.December2026

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
noncomputable section

theorem tape_envelopes {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ k/4-c/2) (B a b d : ℝ) :
    total (rotTape k c B a b d) quad = rotatingEnvelope k c a b d ∧
    total (rotTape k c B a b d) linEnv = linearEnvelope k c a b d ∧
    total (fixedTape k c a b d) quad = fixedEnvelope k c a b d := by
  have hk8 : 0 ≤ k/8 := by linarith
  have hnk8 : -k/8 ≤ 0 := by linarith
  have h3k : -3*k/8 ≤ 0 := by linarith
  have hc' : -k/4+c/2 ≤ 0 := by linarith
  refine ⟨?_,?_,?_⟩ <;>
    simp only [total,rotTape,fixedTape,band,trpl,quad,linEnv,rotatingEnvelope,fixedEnvelope,
      linearEnvelope,symSix,cyc,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.sum_cons,List.sum_nil,abs_of_nonneg hk8,abs_of_nonneg hc,abs_of_nonpos hnk8,
      abs_of_nonpos h3k,abs_of_nonpos hc'] <;> ring

theorem base_radial_cancels (k c B a b d : ℝ) (ht : a+b+d=0) :
    total (rotTape k c B a b d) (jet 0) = 0 := by
  have he : d= -a-b := by linarith
  subst d
  simp [total,rotTape,band,trpl,jet]
  <;> ring

private theorem step_diff (a b d : ℝ) :
    (2*a-2*b)^2 ≤ 8*(a^2+b^2+d^2) ∧
    (2*a-b-d)^2 ≤ 8*(a^2+b^2+d^2) ∧
    (a-b)^2 ≤ 8*(a^2+b^2+d^2) := by
  refine ⟨?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg (a+b),sq_nonneg (a+2*b),sq_nonneg (a+2*d),sq_nonneg (b-d),
      sq_nonneg a, sq_nonneg b,sq_nonneg d]

theorem fixed_steps {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ k/4-c/2) (a b d : ℝ) :
    ∀ s∈fixedTape k c a b d, s.base=0 ∧ 0≤s.coeff ∧ s.step^2≤8*(a^2+b^2+d^2) := by
  have h1 := step_diff a b d; have h2 := step_diff b d a; have h3 := step_diff d a b
  have hk8 : 0 ≤ k/8 := by linarith
  intro s hs
  simp [fixedTape,band,trpl] at hs
  repeat' rcases hs with hs | hs
  all_goals try subst s
  all_goals refine ⟨rfl,by first | exact hk8 | exact hc,?_⟩; dsimp
  all_goals nlinarith [h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,h3.1,h3.2.1,h3.2.2]

/-- Sharp split is only a strategy; the final estimate is uniform. -/
theorem uniform_tapes (B a b d : ℝ) (ht : a+b+d=0) :
    let g : ℝ := 19/80
    total (fixedTape (K g) (C0 g) a b d) (jet 1) +
      total (rotTape (K g) (C0 g) B a b d) (jet 1) ≤
      Lr g*(a^2+b^2+d^2) := by
  let g : ℝ := 19/80
  let k := K g
  let c := C0 g
  let f := fixedTape k c a b d
  let r := rotTape k c B a b d
  let N := a^2+b^2+d^2
  change total f (jet 1)+total r (jet 1) ≤ Lr g*N
  have hk : 0≤k := by norm_num [k,g,K]
  have hc : 0≤k/4-c/2 := by norm_num [k,c,g,K,C0]
  obtain ⟨heqr,helin,heqf⟩ := tape_envelopes hk hc B a b d
  obtain ⟨her,hef⟩ := tracefree_envelopes k c a b d ht
  have hqr : total r quad = Lr g*N := heqr.trans her
  have hqf : total f quad = L0 g*N := heqf.trans hef
  have hsteps := fixed_steps hk hc a b d
  by_cases hsm : 8*N ≤ Real.pi^2
  · have hf : total f (jet 1) ≤ 0 := by
      apply fixed_small_bound
      intro x hx
      have hx' := hsteps x hx
      exact ⟨hx'.1,hx'.2.1,(sq_le_sq₀ (abs_nonneg _) Real.pi_pos.le).1
        (by rw [sq_abs]; exact hx'.2.2.trans hsm)⟩
    have hr := rotating_quad_bound r
    have hc0 : total r (jet 0)=0 := base_radial_cancels k c B a b d ht
    rw [hc0,sub_zero,hqr] at hr
    linarith
  · let χ := Real.sqrt N
    have hn : 0≤N := by dsimp [N];positivity
    have hχ : 0 ≤ χ := Real.sqrt_nonneg _
    have hχ2 : χ^2=N := Real.sq_sqrt hn
    have hcut : (1099/990:ℝ) ≤ χ := by
      by_contra hs
      have hf := (sq_le_sq₀ hχ (by norm_num : (0:ℝ)≤1099/990)).2 (le_of_lt (lt_of_not_ge hs))
      have hp := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3.14) Real.pi_pos.le).2 Real.pi_gt_d2.le
      nlinarith
    have hlin := rotating_linear_bound r
    have hle : total r linEnv=(7*k/8-c/2)*(|a|+|b|+|d|)+k/8*sixAbs a b d :=
      helin.trans (linearEnvelope_reduce k c a b d ht)
    rw [hle] at hlin
    obtain ⟨ha,hb⟩ := angular_bounds a b d χ ht hχ2.symm hχ
    have hcoef : 0 ≤ 7*k/8-c/2 := by norm_num [k,c,g,K,C0]
    have hg : total r (jet 1) ≤ GrUpper g*χ := by
      apply hlin.trans
      unfold GrUpper
      change _ ≤ (49/30*(7*k/8-c/2)+297/280*k)*χ
      nlinarith [mul_le_mul_of_nonneg_left ha hcoef,mul_le_mul_of_nonneg_left hb (show 0≤k/8 by linarith)]
    have hp : 0 ≤ GrUpper g := by norm_num [GrUpper,g,K,C0]
    have hround : GrUpper g*χ ≤ (990/1099)*GrUpper g*N := by
      rw [← hχ2]
      have h1 : 0≤(990/1099)*χ-1 := by linarith
      nlinarith [mul_nonneg hp (mul_nonneg hχ h1)]
    have hfix := fixed_global_bound f (fun x hx => ⟨(hsteps x hx).1,(hsteps x hx).2.1⟩)
    rw [hqf] at hfix
    have hm : (990/1099)*GrUpper g+(2/9)*L0 g ≤ Lr g := by
      have h := rational_large_anisotropy_margin
      dsimp [g];linarith
    nlinarith [hg.trans hround,mul_le_mul_of_nonneg_right hm hn]

/-- The derivative is of the physical expression −C₀F, and χ² is explicitly
the Euclidean squared norm of the displacement, not a fitted shear proxy. -/
theorem hamiltonian_uniform_radial (M : Model) (hγ : M.γ=19/80) (B a b d : ℝ)
    (ht : a+b+d=0) :
    deriv (fun t => -(C0 M.γ)*F M (B+t*a) (B+t*b) (B+t*d)) 1 ≤
      Lr M.γ*(a^2+b^2+d^2) := by
  let k:=K M.γ
  let c:=C0 M.γ
  let f:=fixedTape k c a b d
  let r:=rotTape k c B a b d
  have he : (fun t => -(C0 M.γ)*F M (B+t*a) (B+t*b) (B+t*d)) =
      fun t => total f (val t)+total r (val t) := by
    funext t
    rw [physical_W_table,←(tape_values k c B a b d t).1,←(tape_values k c B a b d t).2]
  have hd := ((tape_deriv f 1).add (tape_deriv r 1)).deriv
  change deriv (fun t => total f (val t)+total r (val t)) 1 = _ at hd
  rw [he,hd]
  simpa [f,r,k,c,hγ] using uniform_tapes B a b d ht

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.hamiltonian_uniform_radial
