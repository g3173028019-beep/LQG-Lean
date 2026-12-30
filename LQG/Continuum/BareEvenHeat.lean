import LQG.Continuum.SpinorialObstruction
/-! The undressed SO(3) sector is stable throughout the certified fugacity
interval, not just at a balanced root. Both center components yield the same
local generator on every even character. -/
noncomputable section
open Real Polynomial Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

theorem even_char_flip (r:ℕ) : (charPoly (2*r)).comp (-X)=charPoly (2*r) := by
  apply Polynomial.funext;intro x
  simp only [eval_comp,eval_neg,eval_X,charPoly,eval_mul,eval_C,Chebyshev.U_eval_neg,
    Int.cast_negOnePow_natCast,pow_mul]
  norm_num

theorem even_divisor (r:ℕ) :
    ∃ v:ℝ[X], 1-charPoly (2*r)=(1-X^2)*v ∧ 2*v.eval 1=(charPoly (2*r)).derivative.eval 1 ∧
       v.eval (-1)=v.eval 1 := by
  let p:=charPoly (2*r)
  have e:p.eval (-1)=p.eval 1 := by
    have h:=congrArg (fun z:ℝ[X]=>z.eval 1) (even_char_flip r)
    simpa only [eval_comp,eval_neg,eval_X] using h
  obtain ⟨v,hv,hvp⟩:=complement p e
  rw [show p.eval 1=1 from charPoly_eval_one _,map_one] at hv
  have hv2:=congrArg (fun z:ℝ[X]=>z.comp (-X)) hv
  have pe:p.comp (-X)=p := even_char_flip r
  simp only [sub_comp,one_comp,mul_comp,X_pow_comp,pe,even_two.neg_pow] at hv2
  have hh : (1-X^2:ℝ[X])≠0 := by
    intro h
    have he:=congrArg (fun z:ℝ[X]=>z.eval 0) h
    simpa using he
  have hc : v.comp (-X)=v := mul_left_cancel₀ hh (hv2.symm.trans hv)
  refine ⟨v,hv,hvp,?_⟩
  simpa only [eval_comp,eval_neg,eval_X] using congrArg (fun z:ℝ[X]=>z.eval 1) hc

theorem parity_mass_ne {t:ℝ} (ht:t∈band) (p:ℕ) :
    ∀ᶠ n:ℕ in atTop,classMean (t^3/4) (fun _=>1) (parityCut p n)≠0 := by
  have h:=parity_moment (g:=fun _=>1) ht p 0 continuous_const
  have e:powerTest 0 (fun _=>1)=fun _=>1 := funext fun _=>by simp [powerTest]
  simp only [e,radialCoeff,pow_zero,one_mul,mul_one] at h
  exact (h.eventually_ne (mul_pos (by positivity) (parity_positive ht p)).ne').mono fun n hm=>right_ne_zero_of_mul hm

theorem parity_even_generator {t:ℝ} (ht:t∈band) (p r:ℕ) :
    Tendsto (fun n:ℕ=>(parityCut p n:ℝ)*(1-eigen (t^3/4) (parityCut p n) (2*r))) atTop
      (𝓝 ((cas (2*r):ℝ)/2)) := by
  obtain ⟨v,hv,hvp,hve⟩:=even_divisor r
  have he:powerTest 1 v.eval=fun x=>1-(charPoly (2*r)).eval x := by
    funext x
    simpa [powerTest] using (congrArg (fun z:ℝ[X]=>z.eval x) hv).symm
  have h:=normalized_parity_moment ht p 1 v.continuous
  have c0:1+fluxSign p*eta t≠0:=(parity_positive ht p).ne'
  have c:radialCoeff 1*(v.eval 1+fluxSign p*eta t*v.eval (-1))/(1+fluxSign p*eta t)=(cas (2*r):ℝ)/2 := by
    rw [hve,show v.eval 1+fluxSign p*eta t*v.eval 1=(1+fluxSign p*eta t)*v.eval 1 by ring,
      ←mul_assoc,mul_right_comm (radialCoeff 1),mul_div_cancel_right₀ _ c0]
    norm_num [radialCoeff]
    linarith [charPoly_deriv (2*r)]
  rw [c,he] at h
  apply h.congr'
  filter_upwards [parity_mass_ne ht p] with n hn
  simp only [pow_one,eigen,expectation,class_complement _ _ _ (charPoly (2*r)).continuous,
    one_mul,sub_div,div_self hn]

/-- Reunite consecutive parity subsequences without assuming monotonicity. -/
theorem reunite {f:ℕ→ℝ} {L:ℝ} (h0:Tendsto (fun n=>f (parityCut 0 n)) atTop (𝓝 L))
    (h1:Tendsto (fun n=>f (parityCut 1 n)) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr;intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h0 ε hε
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp h1 ε hε
  refine ⟨2*max N M,?_⟩
  intro n hn
  have hN':N≤n/2:=by omega
  have hM':M≤n/2:=by omega
  by_cases he:n%2=0
  · have hh:parityCut 0 (n/2)=n:=by unfold parityCut;omega
    simpa only [hh] using hN (n/2) hN'
  · have hh:parityCut 1 (n/2)=n:=by unfold parityCut;omega
    simpa only [hh] using hM (n/2) hM'

theorem bare_even_heat_general {t:ℝ} (ht:t∈band) (r:ℕ) {s:ℝ} (hs:0 ≤ s)
    (a:SU2) (i j:Spin.I (2*r)) (p:ℂ→L[ℝ]ℝ) :
    Tendsto (fun m:ℕ=>repeatStep (t^3/4) m (fun u=>p (Spin.D (2*r) u i j)) ⌊s*(m:ℝ)⌋₊ a) atTop
      (𝓝 (exp (-2*s*(r:ℝ)*((r:ℝ)+1))*p (Spin.D (2*r) a i j))) := by
  have hgen := reunite (f:=fun m:ℕ=>(m:ℝ)*(1-eigen (t^3/4) m (2*r))) (parity_even_generator ht 0 r) (parity_even_generator ht 1 r)
  have hpar (z:ℕ):Tendsto (fun n:ℕ=>eigen (t^3/4) (parityCut z n) (2*r)) atTop (𝓝 1) := by
    have h:=bare_parity_test ht z (charPoly (2*r)).continuous
    have he:(charPoly (2*r)).eval (-1)=1:=by
      have hc:=congrArg (fun q:ℝ[X]=>q.eval 1) (even_char_flip r)
      simpa only [eval_comp,eval_neg,eval_X,charPoly_eval_one] using hc
    simpa only [he,charPoly_eval_one,mul_one,div_self (parity_positive ht z).ne',eigen] using h
  have h1:=reunite (f:=fun m:ℕ=>eigen (t^3/4) m (2*r)) (hpar 0) (hpar 1)
  have h:=(diffuse_power h1 hgen hs).mul_const (p (Spin.D (2*r) a i j))
  have hc : -s*((cas (2*r):ℝ)/2)= -2*s*(r:ℝ)*((r:ℝ)+1) := by unfold cas;push_cast;ring
  simpa only [iterated_group_eigen,hc] using h
#print axioms parity_even_generator
#print axioms bare_even_heat_general
end LQG.Continuum.MatrixClass
