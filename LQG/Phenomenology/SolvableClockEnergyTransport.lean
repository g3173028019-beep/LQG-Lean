import LQG.Phenomenology.SolvableClockDensityCommutator

/-! # The true evolved volume kernels intertwine both copies of the energy row
The energy of an initially sharp finite-volume state remains uniformly
graph-bounded in scalar time. We derive the finite source stencil
directly from the polynomial filters of its physical spectral integral. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.QuantumDensity
open Real Complex Set MeasureTheory Polynomial
open scoped ENNReal
noncomputable section

private theorem sch_scale (a:ℝ)(p:ℝ[X])(s:ℝ):schKernel (C a*p) s=(a:ℂ)*schKernel p s:=by
  unfold schKernel;rw [←integral_const_mul];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro k
  simp [lineU,modal,eval_mul,mul_assoc]

private theorem sch_sub (p q:ℝ[X])(s:ℝ):schKernel (p-q) s=schKernel p s-schKernel q s:=by
  unfold schKernel;rw [←integral_sub (unitary_int p s) (unitary_int q s)];apply integral_congr_ae;apply Filter.Eventually.of_forall;intro k
  simp [lineU,modal,eval_sub,sub_mul]

private theorem initial_row_poly:C (off 0)*statePoly 1=C (diag 0)-X:=by
  rw [statePoly,←mul_assoc,←map_mul,mul_inv_cancel₀ (off_pos 0).ne',map_one,one_mul]
private theorem interior_row_poly (n:ℕ):C (off (n+1))*statePoly (n+2)=
    (C (diag (n+1))-X)*statePoly (n+1)-C (off n)*statePoly n:=by
  rw [statePoly,←mul_assoc,←map_mul,mul_inv_cancel₀ (off_pos _).ne',map_one,one_mul]

theorem filter_row (p:ℝ[X])(s:ℝ)(n:ℕ):
    energyRow (fun m=>schKernel (p*statePoly m) s) n=schKernel (p*X*statePoly n) s:=by
  cases n with
  | zero=>
    rw [energyRow,←sch_scale,←sch_scale,←sch_sub];congr 1
    rw [show statePoly 0=1 by rfl];linear_combination -p*initial_row_poly
  | succ n=>
    rw [energyRow,←sch_scale,←sch_scale,←sch_scale,←sch_sub,←sch_sub];congr 1
    linear_combination -p*(interior_row_poly n)

theorem true_intertwining (i n:ℕ)(s:ℝ):
    energyRow (fun j=>transition i j s) n=energyRow (fun j=>transition j n s) i:=by
  have hx (a b:ℕ):transition a b s=schKernel (statePoly a*statePoly b) s:=(connect_wave _ s).symm
  simp_rw [hx];conv_rhs=>arg 1;intro j;rw [mul_comm]
  rw [filter_row,filter_row];congr 1;ring

/-- Standard physical spectral input: the isometric positive-frequency
clock on ℓ² with Craig's normalized matrix elements. No regularity
of the unbounded volume observable is bundled into this structure. -/
structure PhysicalClock where
  evolve : ℝ→Hilb→ₗᵢ[ℂ]Hilb
  matrix : ∀s i n,evolve s (eye i) n=transition i n s

theorem entry_le_one (V:PhysicalClock)(i n:ℕ)(s:ℝ):‖transition i n s‖≤1:=by
  rw [←V.matrix];apply (lp.norm_apply_le_norm (by norm_num) _ _).trans
  rw [(V.evolve s).norm_map,eye,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),norm_one]

def graphBudget:ℕ→ℝ
  | 0=>|diag 0|+|off 0|
  | n+1=>|diag (n+1)|+|off n|+|off (n+1)|

theorem graph_sup (V:PhysicalClock)(i n:ℕ)(s:ℝ):
    ‖energyRow (V.evolve s (eye i)) n‖≤graphBudget i:=by
  have hfun:(⇑(V.evolve s (eye i)):ℕ→ℂ)=(fun j=>transition i j s):=funext (V.matrix s i)
  rw [hfun,true_intertwining]
  have aux (b:ℝ)(j:ℕ):‖(b:ℂ)*transition j n s‖≤|b|:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];exact mul_le_of_le_one_right (abs_nonneg _) (entry_le_one V j n s)
  cases i with
  | zero=>
    rw [energyRow,graphBudget];exact (norm_sub_le _ _).trans (add_le_add (aux _ _) (aux _ _))
  | succ i=>
    rw [energyRow,graphBudget];exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (aux _ _) (aux _ _))) (aux _ _))

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.true_intertwining
#print axioms LQG.Phenomenology.ClockReturn.Dilution.graph_sup
