import LQG.Continuum.HanBoundaryModulusTransfer
/-! Sup over all contracted boundary insertions and thermal periods:
normalizing the honest signed traces does not reintroduce the negative
one-step branch on the controlled fixed spatial slices. -/
noncomputable section
open Finset Matrix Filter Unitary
open scoped Matrix.Norms.L2Operator Topology
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
theorem normalize_trace_bound (X Y:ℂ){s a ε:ℝ}(sp:0<s)(ap:0<a)(ep:0 ≤ ε)(small:ε ≤ 1/2)
 (num:‖X-Y‖ ≤ ε*a)(den:|s-a| ≤ ε*a)(obs:‖Y‖ ≤ a):
 ‖X/(s:ℂ)-Y/(a:ℂ)‖ ≤ 4*ε:=by
  have slo:a/2 ≤ s:=by nlinarith only [(abs_le.mp den).1,mul_le_mul_of_nonneg_right small ap.le]
  have sc:(s:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sp.ne'
  have ac:(a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ap.ne'
  let Z:=Y/(a:ℂ)
  have z:‖Z‖ ≤ 1:=by dsimp [Z];rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap];exact (div_le_one ap).mpr obs
  have eq:X/(s:ℂ)-Y/(a:ℂ)=((X-Y)+Z*((a:ℂ)-(s:ℂ)))/(s:ℂ):=by dsimp [Z];field_simp;ring
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,div_le_iff₀ sp]
  have zprod:‖Z*((a:ℂ)-(s:ℂ))‖ ≤ ε*a:=by
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) z).trans den
  exact (norm_add_le ..).trans (by nlinarith only [num,zprod,mul_le_mul_of_nonneg_left slo ep])
theorem modulus_probe_bound {J:Type*}[Fintype J][DecidableEq J]{H:Matrix J J ℂ}(h:H.IsHermitian)(B:Matrix J J ℂ)(bh:‖B‖ ≤ 1)(N:ℕ):
 ‖(B*(modulusTransfer h)^N).trace‖ ≤ ∑i,|h.eigenvalues i|^N:=by
  rw [modulusTransfer,inserted_trace]
  apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_abs]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (probe_weights_contract _ B bh i)
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem signed_gibbs_decoupling {t:ℝ}(ht:t∈band)(nt:eta t≠0)(D:Fin 3→S)(g:ℝ):
 ∃C q:ℝ,0 ≤ C ∧ 0<q ∧ q<1 ∧ ∀ᶠm:ℕ in atTop,∀ (hm : 1 ≤ m),permitted D t m →
 ∀(F:Features (seam D (3*m+1) (t^3/4) g false)),
 let h:=transfer_hermitian D (by omega:3 ≤ 3*m+1) (band_switch ht).1 g F
 let H:=transferMatrix D F;let P:=modulusTransfer h
 ∀(n:ℕ)(B:Matrix (Fin F.size) (Fin F.size) ℂ),‖B‖ ≤ 1 →
 ‖(B*H^(n+1)).trace/(H^(n+1)).trace-(B*P^(n+1)).trace/(P^(n+1)).trace‖ ≤ C*q^m:=by
  obtain ⟨C,q,c,qp,q1,cut⟩:=physical_all_clocks ht nt D g
  have cv:Tendsto (fun m:ℕ=>C*q^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).const_mul C
  refine ⟨4*C,q,by positivity,qp,q1,?_⟩
  filter_upwards [cut,cv.eventually_lt_const (by norm_num:(0:ℝ)<1/2)] with m E small
  intro hm ok F h H P n B bh
  let x:=h.eigenvalues;let a:=∑i,|x i|^(n+1);let s:=∑i,x i^(n+1)
  obtain ⟨ap,G,pg⟩:=E hm ok F n
  have sn:(H^(n+1)).trace=(s:ℂ):=hermitian_power_trace h _
  have an:(P^(n+1)).trace=(a:ℂ):=modulus_trace h _
  have sp:0<s:=by
    rwa [thermal_trace D (by omega) (band_switch ht).1 g F n,sn,Complex.ofReal_re] at pg
  have den:|s-a| ≤ C*q^m*a:=by
    dsimp [s,a];rw [←sum_sub_distrib];exact (abs_sum_le_sum_abs _ _).trans G
  rw [sn,an,show 4*C*q^m=4*(C*q^m) by ring]
  exact normalize_trace_bound _ _ sp ap (mul_nonneg c (pow_nonneg qp.le _)) small.le
    (inserted_modulus_gap h B bh _ G) den (modulus_probe_bound h B bh _)
#print axioms signed_gibbs_decoupling
end LQG.Continuum.HanBulk

