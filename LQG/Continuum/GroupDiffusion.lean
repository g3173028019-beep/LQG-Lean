import LQG.Continuum.PhysicalGlue
/-! A diffusive scaling check for actual repeated central Haar convolution.
As m→∞, ⌊s m⌋ gluings of *the same tuned physical microscopic face* recover
the SO(3) heat multiplier exp(−2s r(r+1)) on every integer-spin r. No
all-sheet continuum spacetime or four-dimensional YM universality follows. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.Angular
open HanFace CenterResidue

/-- Pass from the generator to finite diffusive time, respecting integer
subdivision count, eventual positivity, and the floor error. -/
private theorem powers_to_time {a:ℕ→ℝ} {L:ℝ} (h1:Tendsto a atTop (𝓝 1))
    (hd:Tendsto (fun m:ℕ=>(m:ℝ)*(a m-1)) atTop (𝓝 L)) {s:ℝ} (hs:0≤s) :
    Tendsto (fun m:ℕ=>a m ^ ⌊s*(m:ℝ)⌋₊) atTop (𝓝 (exp (s*L))) := by
  have hpow : Tendsto (fun m:ℕ=>a m^m) atTop (𝓝 (exp L)) := by
    simpa using Real.tendsto_one_add_pow_exp_of_tendsto (g:=fun m=>a m-1) hd
  have hlog : Tendsto (fun m:ℕ=>log (a m^m)) atTop (𝓝 L) := by
    simpa [Function.comp_def] using (continuousAt_log (exp_pos L).ne').tendsto.comp hpow
  have hN:Tendsto (fun m:ℕ=>(⌊s*(m:ℝ)⌋₊:ℝ)/(m:ℝ)) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
  have h:=continuous_exp.continuousAt.tendsto.comp (hN.mul hlog)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),h1.eventually_const_lt (by norm_num:(0:ℝ)<1)] with m hm hpos
  have hm0 : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  change exp ((⌊s*(m:ℝ)⌋₊:ℝ)/(m:ℝ)*log (a m^m))=a m^⌊s*(m:ℝ)⌋₊
  rw [log_pow,show (⌊s*(m:ℝ)⌋₊:ℝ)/(m:ℝ)*((m:ℝ)*log (a m))=(⌊s*(m:ℝ)⌋₊:ℝ)*log (a m) by field_simp,
    exp_natCast_mul,exp_log hpos]

theorem physical_diffusion {t:ℝ} (ht:t∈band) (hz:eta t=0) (r:ℕ) {s:ℝ} (hs:0≤s) (a:ℝ) :
    Tendsto (fun m:ℕ=>joined (t^3/4) m (Weyl.char (2*r)) ⌊s*(m:ℝ)⌋₊ a) atTop
      (𝓝 (exp (-2*s*(r:ℝ)*((r:ℝ)+1))*Weyl.char (2*r) a)) := by
  let e:=fun m:ℕ=>eigen (t^3/4) m (2*r)
  have h1:Tendsto e atTop (𝓝 1) := by
    simpa only [e,eigen,charPoly_eval_one] using response_at_identity ht hz (charPoly (2*r)).continuous
  have hd:Tendsto (fun m:ℕ=>(m:ℝ)*(e m-1)) atTop (𝓝 (-(cas (2*r):ℝ)/2)) := by
    have h:=(integer_spin_generator ht hz r).neg
    convert h using 1
    · funext m;change (m:ℝ)*(e m-1)= -((m:ℝ)*(1-e m));ring
    · ring_nf
  have hh:=(powers_to_time h1 hd hs).mul_const (Weyl.char (2*r) a)
  have hE : s*(-(cas (2*r):ℝ)/2)= -2*s*(r:ℝ)*((r:ℝ)+1) := by unfold cas;push_cast;ring
  simpa only [joined_character,hE,e] using hh

theorem physical_diffusion_exists :
    ∃ l:ℝ,(5373215/10000000:ℝ)<l ∧ l<(5373341/10000000:ℝ) ∧
      ∀ (r:ℕ) (s:ℝ),0≤s→∀a:ℝ,
        Tendsto (fun m:ℕ=>joined l m (Weyl.char (2*r)) ⌊s*(m:ℝ)⌋₊ a) atTop
          (𝓝 (exp (-2*s*(r:ℝ)*((r:ℝ)+1))*Weyl.char (2*r) a)) := by
  obtain ⟨t,ht,hz,hl,hu⟩:=balanced_exists
  exact ⟨t^3/4,hl,hu,fun r _ hs a=>physical_diffusion ht hz r hs a⟩
#print axioms physical_diffusion
#print axioms physical_diffusion_exists
end LQG.Continuum.Angular
