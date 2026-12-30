import LQG.Phenomenology.SolvableClockMeshEstimate

/-! # Positive clock-frequency threshold of the true volume return
A finite grid error telescopes uniformly in its upper endpoint. We may
therefore remove the grid cutoff before shrinking the period. This controls
the entire positive-frequency propagation, not a truncation to a few poles. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set Finset MeasureTheory
open scoped Topology BigOperators
noncomputable section

def grid (h:ℝ)(n:ℕ):ℝ:=(n:ℝ)*h
def sampled (h:ℝ)(n:ℕ):ℂ:=(h:ℂ)*line (grid h n+h/2)

theorem grid_succ (h:ℝ)(n:ℕ):grid h (n+1)=grid h n+h:=by unfold grid;push_cast;ring

theorem finite_error {h:ℝ}(hh:0<h)(hh1:h≤1)(N:ℕ):
    ‖(∑ n ∈ range N,sampled h n)-(primitive (grid h N)-primitive 0)‖≤
        16*h*(1-(1+grid h N)⁻¹):=by
  induction N with
  | zero => simp [grid]
  | succ n ih =>
    rw [sum_range_succ,grid_succ]
    have w:=mesh_cell_error (a:=grid h n) (by unfold grid;positivity) hh hh1
    rw [show (∑ j ∈ range n,sampled h j)+sampled h n-(primitive (grid h n+h)-primitive 0)=
             ((∑ j ∈ range n,sampled h j)-(primitive (grid h n)-primitive 0))+
              ((h:ℂ)*line (grid h n+h/2)-(primitive (grid h n+h)-primitive (grid h n))) by unfold sampled;abel]
    apply (norm_add_le ..).trans
    calc _ ≤ 16*h*(1-(1+grid h n)⁻¹)+16*h*((1+grid h n)⁻¹-(1+grid h n+h)⁻¹) := add_le_add ih w
         _ = _ := by rw [add_assoc 1 (grid h n) h];ring

theorem primitive_zero:primitive 0=I/3:=by
  simp [primitive,pole,pow_succ,Complex.I_mul_I]

theorem primitive_vanishes:Tendsto primitive atTop (𝓝 0):=by
  have hp:Tendsto (fun t:ℝ=>‖pole t‖) atTop atTop:=
    tendsto_atTop_mono (f:=id) (fun t=>by simpa [pole] using Complex.re_le_norm (pole t)) tendsto_id
  have hi:Tendsto (fun t:ℝ=>(pole t)⁻¹) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hp
  change Tendsto (fun t:ℝ=> -((pole t)⁻¹^3)/3) atTop (𝓝 0)
  simpa only [zero_pow (by decide : (3:ℕ)≠0),neg_zero,zero_div] using ((hi.pow 3).neg.div_const 3)

theorem uniform_tail {h:ℝ}(hh:0<h)(hh1:h≤1)(hs:Summable (sampled h)):
    ‖(∑'n:ℕ,sampled h n)+I/3‖≤16*h:=by
  have hg:Tendsto (grid h) atTop atTop:= tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have h0:Tendsto (fun n:ℕ=>primitive (grid h n)-primitive 0) atTop (𝓝 (-primitive 0)):=by
    simpa only [zero_sub, Function.comp_def] using (primitive_vanishes.comp hg).sub_const (primitive 0)
  have hhlim:=((hs.hasSum.tendsto_sum_nat).sub h0).norm
  simp only [sub_neg_eq_add,primitive_zero] at hhlim
  apply le_of_tendsto hhlim
  filter_upwards [] with n
  rw [←primitive_zero]
  exact (finite_error hh hh1 n).trans (by
    have hg0:0≤grid h n:=by unfold grid;positivity
    exact (mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (show 0≤(1+grid h n)⁻¹ by positivity)) (by positivity)).trans_eq (mul_one _))

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.uniform_tail
