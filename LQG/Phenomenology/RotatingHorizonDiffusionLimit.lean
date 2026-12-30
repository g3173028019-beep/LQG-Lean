import LQG.Phenomenology.RotatingHorizonDiffusionPacket

/-! # Joint area, level and angular-momentum scaling
At n/(k+2)^2→τ>0 and (2J+1)/(k+2)→y, the normalized open
intertwiner count converges to the normal boundary derivative of
the Dirichlet heat kernel on a finite interval (explicit sine series).
For y approaching an endpoint the leading K² coefficient is zero;
do not replace it there by a nonzero entropy prefactor. -/
namespace LQG.Phenomenology.Horizon.Rotation
open LQG.Phenomenology.Horizon LQG.Phenomenology.Horizon.Diffusion
open Real Filter Set
open scoped Topology
noncomputable section

def heatLine (τ y:ℝ):ℝ:=4*∑'d:ℕ,alpha d*sin (y*alpha d)*exp (-τ*alpha d^2)

theorem marked_mode {ι:Type*}{l:Filter ι}{k n J:ι→ℕ}{y τ:ℝ}(hk:Tendsto k l atTop)
    (ht:Tendsto (fun i=>(n i:ℝ)/size (k i)^2) l (𝓝 τ))
    (hy:Tendsto (fun i=>((↑(2*J i):ℝ)+1)/size (k i)) l (𝓝 y))(d:ℕ):
    Tendsto (fun i=>rotatingMode (k i) (n i) (J i) d) l
      (𝓝 (alpha d*sin (y*alpha d)*exp (-τ*alpha d^2))):=by
  have hnum:Tendsto (fun i=>mode (k i) d (2*J i)) l (𝓝 (sin (y*alpha d))):=by
    apply ((Real.continuous_sin.tendsto _).comp (hy.mul_const (alpha d))).congr';filter_upwards [] with i
    change sin (((↑(2*J i):ℝ)+1)/size (k i)*alpha d)=sin (((↑(2*J i):ℝ)+1)*phase (k i) (d+1))
    rw [phase_rep]
    exact congrArg Real.sin (show ((↑(2*J i):ℝ)+1)/size (k i)*alpha d=((↑(2*J i):ℝ)+1)*(alpha d/size (k i)) by ring)
  have hden:Tendsto (fun i=>size (k i)*sin (phase (k i) (d+1))) l (𝓝 (alpha d)):=by
    simpa only [phase_rep] using size_sine hk (alpha_pos d)
  have hh:=(diffusive_mode hk ht d).mul (hnum.div hden (alpha_pos _).ne')
  rw [show alpha d^2*exp (-τ*alpha d^2)*(sin (y*alpha d)/alpha d)=
    alpha d*sin (y*alpha d)*exp (-τ*alpha d^2) by field_simp [(alpha_pos _).ne']] at hh
  exact hh

theorem simultaneous_rotation {ι:Type*}{l:Filter ι}{k n J:ι→ℕ}{y τ:ℝ}(hk:Tendsto k l atTop)(hτ:0<τ)
    (ht:Tendsto (fun i=>(n i:ℝ)/size (k i)^2) l (𝓝 τ))
    (hy:Tendsto (fun i=>((↑(2*J i):ℝ)+1)/size (k i)) l (𝓝 y))
    (hJ:∀ᶠi in l,2*J i≤k i):
    Tendsto (fun i=>size (k i)^2*((states (k i) (2*n i) (2*J i):ℝ)/4^(n i))) l (𝓝 (heatLine τ y)):=by
  have hw:=ht.eventually_const_lt (show τ/2<τ by linarith)
  have hs:=tendsto_tsum_of_dominated_convergence (tail_summable hτ) (marked_mode hk ht hy)
    (hw.mono (fun i h d=>weighted_majorant hτ h.le (J i) (d:=d)))
  apply (hs.const_mul 4).congr';filter_upwards [hw,hk.eventually_ge_atTop 1,hJ] with i hi hki hJi
  have hn:0<n i:=by by_contra! hz;rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_div] at hi;linarith
  exact (rotating_packet hki hJi (n i) hn).symm

theorem endpoint_heat (τ:ℝ):heatLine τ 0=0 ∧ heatLine τ 1=0:=by
  constructor
  · simp [heatLine]
  · have H (d:ℕ):sin (alpha d)=0:=by unfold alpha;rw [←Nat.cast_succ,Real.sin_nat_mul_pi]
    simp [heatLine,H]

end
end LQG.Phenomenology.Horizon.Rotation
#print axioms LQG.Phenomenology.Horizon.Rotation.simultaneous_rotation
