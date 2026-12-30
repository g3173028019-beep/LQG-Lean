import LQG.Continuum.RadialLaw
/-! First generator measured from the actual normalized one-face physical
amplitude, not from its pointwise bare curvature: every center-even SU(2)
character has m(1−χ̂_k/d_k)→k(k+2)/2. The odd sector is not supplied by this
argument because a subleading −I weight may survive this rescaling. -/
noncomputable section
open Polynomial Real Filter
open scoped Topology Interval
namespace LQG.Continuum.Angular
open HanFace CenterResidue

theorem complement (p:ℝ[X]) (hh:p.eval (-1)=p.eval 1) :
    ∃ q:ℝ[X], C (p.eval 1)-p=(1-X^2)*q ∧ 2*q.eval 1=p.derivative.eval 1 := by
  let c:=p.eval 1
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.2 (show IsRoot (C c-p) 1 by simp [IsRoot,c])
  have hr : u.eval (-1)=0 := by
    have h:=congrArg (fun a:ℝ[X]=>a.eval (-1)) hu
    simp [hh,c] at h
    exact h.resolve_left (by norm_num)
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.2 (show IsRoot u (-1) from hr)
  have hprod:C c-p=(1-X^2)*(-v) := by rw [hu,hv];simp;ring
  refine ⟨-v,hprod,?_⟩
  have h:=congrArg (fun a:ℝ[X]=>a.derivative.eval 1) hprod
  simp [derivative_mul,derivative_pow] at h ⊢
  linarith

private theorem density_cont {g:ℝ→ℝ} (hg:Continuous g) (l:ℝ) (m:ℕ) :
    Continuous (density l false g m) := by unfold density height orient;simp;fun_prop

theorem class_complement (l c:ℝ) (m:ℕ) {g:ℝ→ℝ} (hg:Continuous g) :
    classMean l (fun x=>c-g x) m=c*classMean l (fun _=>1) m-classMean l g m := by
  have h (u:ℝ) : density l false (fun x=>c-g x) m u =
      c*density l false (fun _=>1) m u-density l false g m u := by unfold density;ring
  unfold classMean
  simp_rw [intervalIntegral.integral_congr (a:=0) (b:=Real.pi) (fun u _=>h u)]
  have h1 : Continuous (fun u:ℝ=>c*density l false (fun _=>1) m u) := continuous_const.mul (density_cont continuous_const l m)
  rw [intervalIntegral.integral_sub (f:=fun u:ℝ=>c*density l false (fun _=>1) m u) (g:=density l false g m) (h1.intervalIntegrable 0 Real.pi) ((density_cont hg l m).intervalIntegrable 0 Real.pi),intervalIntegral.integral_const_mul];ring

theorem mass_eventually_ne {t:ℝ} (ht:t∈band) (hz:eta t=0) :
    ∀ᶠ m:ℕ in atTop,classMean (t^3/4) (fun _=>1) m≠0 := by
  have h:=balanced_haar ht hz (g:=fun _=>1) continuous_const
  have hc:0<sqrt (2/Real.pi)*(fun _:ℝ=>1) 1 := by positivity
  filter_upwards [h.eventually_const_lt hc] with m hm
  exact right_ne_zero_of_mul hm.ne'

theorem polynomial_generator {t:ℝ} (ht:t∈band) (hz:eta t=0) (p:ℝ[X]) (he:p.eval (-1)=p.eval 1) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(p.eval 1-expectation (t^3/4) m (fun x=>p.eval x))) atTop
      (𝓝 ((3/2:ℝ)*p.derivative.eval 1)) := by
  obtain ⟨q,hq,hd⟩:=complement p he
  have hfunc : powerTest 1 (fun x=>q.eval x)=(fun x=>p.eval 1-p.eval x) := by
    funext x; have h:=congrArg (fun a:ℝ[X]=>a.eval x) hq
    simpa [powerTest] using h.symm
  have h:=balanced_radial_moments ht hz 1 q.continuous
  simp only [hfunc,pow_one] at h
  have hconst : radialCoeff 1*q.eval 1=(3/2:ℝ)*p.derivative.eval 1 := by norm_num [radialCoeff];linarith
  rw [hconst] at h
  apply h.congr'
  filter_upwards [mass_eventually_ne ht hz] with m hm
  unfold expectation;rw [class_complement _ _ _ p.continuous,sub_div,mul_div_cancel_right₀ _ hm]

def charPoly (k:ℕ) : ℝ[X] := C (((k:ℝ)+1)⁻¹)*Chebyshev.U ℝ k

theorem charPoly_eval_one (k:ℕ) : (charPoly k).eval 1=1 := by
  simp [charPoly,show (k:ℝ)+1≠0 by positivity]

theorem charPoly_deriv (k:ℕ) : 3*(charPoly k).derivative.eval 1=(cas k:ℝ) := by
  have h:=Chebyshev.iterate_derivative_U_eval_one_recurrence (R:=ℝ) (n:=(k:ℤ)) (k:=0)
  simp [cas,charPoly,derivative_mul] at h ⊢
  field_simp [show (k:ℝ)+1≠0 by positivity]
  linear_combination h

/-- Half-integer representations are intentionally not included. k=2r labels
every integer SU(2) spin r, i.e. precisely the SO(3) character algebra. -/
theorem integer_spin_generator {t:ℝ} (ht:t∈band) (hz:eta t=0) (r:ℕ) :
    Tendsto (fun m:ℕ=>(m:ℝ)*(1-expectation (t^3/4) m (fun x=>(charPoly (2*r)).eval x))) atTop
      (𝓝 ((cas (2*r):ℝ)/2)) := by
  have he : (charPoly (2*r)).eval (-1)=(charPoly (2*r)).eval 1 := by
    simp only [charPoly,eval_mul,eval_C,Chebyshev.U_eval_neg_one,Chebyshev.U_eval_one,
      Int.cast_negOnePow_natCast,Int.cast_natCast,pow_mul]
    norm_num
  have h:=polynomial_generator ht hz _ he
  have hE : (3/2:ℝ)*(charPoly (2*r)).derivative.eval 1=(cas (2*r):ℝ)/2 := by linarith [charPoly_deriv (2*r)]
  simpa only [charPoly_eval_one,hE] using h
#print axioms complement
#print axioms integer_spin_generator
end LQG.Continuum.Angular
