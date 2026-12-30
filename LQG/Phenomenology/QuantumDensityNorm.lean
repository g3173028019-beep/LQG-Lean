import LQG.Phenomenology.QuantumDensityOperator

/-! # The critical density is the sharp Hilbert operator norm
Turn the finite alternating plateaus into honest ℓ² vectors, identify
their Hilbert matrix elements, and obtain ‖B†B‖=1. Consequently the
physical density norm is exactly 3/(8πGγ²λ²). No inference is made
that this spectral endpoint is an ℓ² eigenvalue.
-/
namespace LQG.Phenomenology.QuantumDensity
open LQG.Phenomenology.FlatFLRW Real Finset Filter
open scoped BigOperators Topology InnerProductSpace ENNReal
noncomputable section

def cutVector (N:ℕ) (X:Tape):Hilb:=
  let u:ℕ→ℂ:=fun j=>if j<N then ((sqrt ((j+1:ℕ):ℝ):ℝ):ℂ)*X (j+1) else 0
  ⟨u,Memℓp.of_summable (by norm_num:0<(2:ℝ≥0∞).toReal) (hasSum_sum_of_ne_finset_zero
    (s:=range N) (fun j hj=>by simp [u,show ¬j<N from fun h=>hj (mem_range.mpr h)])).summable⟩

theorem cut_amp (N:ℕ) (X:Tape) (hx:∀n,N<n→X n=0):amp (cutVector N X)=scaled X:=by
  funext j
  cases j with
  | zero=>simp [amp,scaled]
  | succ j=>
    change (if j<N then _ else _)=(sqrt ((j+1:ℕ):ℝ):ℂ)*X (j+1)
    by_cases h:j<N
    · simp [h]
    · simp [h,hx (j+1) (by omega)]

theorem inverse_scaled {X:Tape} (h:X 0=0):fromScaled (scaled X)=X:=by
  funext j;by_cases hj:j=0
  · simp [hj,h,fromScaled,scaled]
  · have hp:0<(j:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hj
    have hn:(sqrt (j:ℝ):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr hp).ne'
    unfold fromScaled scaled;field_simp [hn]

theorem cut_mass (N:ℕ) (X:Tape) (hx:∀n,N<n→X n=0):‖cutVector N X‖^2=weight N X:=by
  rw [←amp_mass,cut_amp N X hx,mass,tsum_eq_sum (s:=range (N+1)) (fun j hj=>by
    have hp:N<j:=by have hh:=mt mem_range.mpr hj;omega
    simp [scaled,hx j hp,mag_zero])]
  unfold weight
  apply sum_congr rfl;intro j _
  rw [scaled,mag_scale,sq_sqrt (Nat.cast_nonneg _)]

theorem cut_expect (N:ℕ) (X:Tape) (h0:X 0=0) (hx:∀n,N<n→X n=0):
    (inner ℂ (cutVector N X) (dimensionlessDensity (cutVector N X))).re=edgeForm N X/4:=by
  rw [actual_expectation,cut_amp N X hx]
  have hh (j:ℕ):low (scaled X) j=edge j*mag (X (j+1)-X j):=by rw [low,inverse_scaled h0]
  simp_rw [hh]
  rw [tsum_eq_sum (s:=range (N+1)) (fun j hj=>by
    have H:N<j:=by have h:=mt mem_range.mpr hj;omega
    simp [hx _ (show N<j+1 by omega),hx _ H,mag_zero])]
  rfl

theorem expectation_le_opNorm (f:Hilb):
    (inner ℂ f (dimensionlessDensity f)).re≤‖dimensionlessDensity‖*‖f‖^2:=by
  have h₁:=re_inner_le_norm (𝕜:=ℂ) f (dimensionlessDensity f)
  change (inner ℂ f (dimensionlessDensity f)).re≤_ at h₁
  have h₂:=mul_le_mul_of_nonneg_left (dimensionlessDensity.le_opNorm f) (norm_nonneg f)
  nlinarith

theorem density_norm_exact : ‖dimensionlessDensity‖=1:=by
  apply le_antisymm bounded_density_op
  have hT:Tendsto (fun N:ℕ=>1-1/(2*(N:ℝ))) atTop (𝓝 1):=by
    have hh:=(tendsto_const_div_atTop_nhds_zero_nat (1/2:ℝ)).const_sub 1
    rw [sub_zero] at hh
    exact hh.congr (fun N=>by ring)
  apply le_of_tendsto hT
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  let X:=stagger (plateau N)
  have hX:∀n,N<n→X n=0:=by intro n hn;simp [X,stagger,plateau,not_le.mpr hn]
  have h0:X 0=0:=by simp [X,stagger,plateau]
  have h:=expectation_le_opNorm (cutVector N X)
  rw [cut_expect N X h0 hX,cut_mass N X hX] at h
  dsimp only [X] at h
  rw [stagger_pair,stagger_weight] at h
  have hG:=gradient_identity N (plateau N) (by simp [plateau]) (by simp [plateau])
  have hh:plusForm N (plateau N)=4*weight N (plateau N)-edgeForm N (plateau N):=by linarith [hG.1,hG.2]
  rw [hh,plateau_mass,plateau_energy hN] at h
  have hp:0<(N:ℝ):=by exact_mod_cast hN
  have hs:0<(N:ℝ)*(N+1)/2:=by positivity
  have H:((4*((N:ℝ)*(N+1)/2)-((N:ℝ)+1))/4)/((N:ℝ)*(N+1)/2)≤‖dimensionlessDensity‖:=(div_le_iff₀ hs).mpr h
  convert H using 1
  field_simp [hp.ne',show (N:ℝ)+1≠0 by positivity];ring

end
end LQG.Phenomenology.QuantumDensity

#print axioms LQG.Phenomenology.QuantumDensity.density_norm_exact
