import LQG.Continuum.MatrixFourier
/-! Microscopic group convolutions at diffusive times. The absolute
SO(3)-descending matrix spectrum and fundamental-relative spinorial
multipliers have independent, precise scopes. -/
noncomputable section
open Real Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

/-- Variable integer time follows from the m-step limit by continuity of
positive real powers; no continuity of m ↦ floor(sm) is assumed. -/
theorem diffuse_power {a:ℕ→ℝ} {d:ℝ} (h1:Tendsto a atTop (𝓝 1))
    (hd:Tendsto (fun m:ℕ=>(m:ℝ)*(1-a m)) atTop (𝓝 d)) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>a m^⌊s*(m:ℝ)⌋₊) atTop (𝓝 (exp (-s*d))) := by
  have hd' : Tendsto (fun m:ℕ=>(m:ℝ)*(a m-1)) atTop (𝓝 (-d)) := by
    apply hd.neg.congr;intro m;ring
  have hpow:Tendsto (fun m:ℕ=>a m^m) atTop (𝓝 (exp (-d))) := by
    simpa using Real.tendsto_one_add_pow_exp_of_tendsto (g:=fun m=>a m-1) hd'
  have hN:Tendsto (fun m:ℕ=>(⌊s*(m:ℝ)⌋₊:ℝ)/(m:ℝ)) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
  have h := hpow.rpow hN (Or.inl (exp_pos _).ne')
  rw [←Real.exp_mul,show -d*s = -s*d by ring] at h
  apply h.congr'
  filter_upwards [h1.eventually_const_lt (by norm_num:(0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with m hm hm1
  have hmx:(m:ℝ)≠0:=by exact_mod_cast (show m≠0 by omega)
  change (a m^m) ^ ((⌊s*(m:ℝ)⌋₊:ℝ)/(m:ℝ)) = _
  rw [←Real.rpow_natCast (a m) m,←Real.rpow_mul hm.le, mul_div_cancel₀ _ hmx,Real.rpow_natCast]

theorem integer_matrix_heat {t:ℝ} (ht:t∈band) (h0:eta t=0) (r:ℕ) {s:ℝ} (hs:0 ≤ s)
    (a:SU2) (i j:Spin.I (2*r)) (p:ℂ→L[ℝ]ℝ) :
    Tendsto (fun m:ℕ=>repeatStep (t^3/4) m (fun u=>p (Spin.D (2*r) u i j)) ⌊s*(m:ℝ)⌋₊ a)
      atTop (𝓝 (exp (-2*s*(r:ℝ)*((r:ℝ)+1))*p (Spin.D (2*r) a i j))) := by
  have h1:Tendsto (fun m:ℕ=>eigen (t^3/4) m (2*r)) atTop (𝓝 1) := by
    simpa only [eigen,charPoly_eval_one] using response_at_identity ht h0 (charPoly (2*r)).continuous
  have h:=(diffuse_power h1 (integer_spin_generator ht h0 r) hs).mul_const (p (Spin.D (2*r) a i j))
  have hc : -s*((cas (2*r):ℝ)/2) = -2*s*(r:ℝ)*((r:ℝ)+1) := by unfold cas;push_cast;ring
  simpa only [iterated_group_eigen,hc] using h

theorem half_relative_time {t:ℝ} (ht:t∈band) (h0:eta t=0) (r:ℕ) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>(eigen (t^3/4) m (2*r+1))^⌊s*(m:ℝ)⌋₊/
       (eigen (t^3/4) m 1)^⌊s*(m:ℝ)⌋₊) atTop (𝓝 (exp (-s*relativeGap r))) := by
  have h1 (k:ℕ) : Tendsto (fun m:ℕ=>eigen (t^3/4) m k) atTop (𝓝 1) := by
    simpa only [eigen,charPoly_eval_one] using response_at_identity ht h0 (charPoly k).continuous
  have he:Tendsto (fun m:ℕ=>eigen (t^3/4) m (2*r+1)/eigen (t^3/4) m 1) atTop (𝓝 1) := by
    simpa [Pi.div_def] using (h1 (2*r+1)).div (h1 1) one_ne_zero
  simpa only [div_pow] using diffuse_power he (half_ratio_generator ht h0 r) hs

#print axioms integer_matrix_heat
#print axioms half_relative_time
end LQG.Continuum.MatrixClass
