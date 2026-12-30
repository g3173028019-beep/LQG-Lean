import LQG.Phenomenology.SolvableClockFirstHarmonic

/-! # Imaginary-frequency pole profile of the true Jacobi volume generator
At the first complex pole k=i the polynomial continuation of the n-th
volume mode is √n, not the odd-harmonic-over-√n threshold. It is not a
normalizable eigenstate with negative pφ². -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityWeyl
open LQG.Phenomenology.DensityVolume Real Complex Filter Set Polynomial
open scoped Topology
noncomputable section

theorem imaginary_row:theta siteWeight=(-1:ℝ) • siteWeight:=by
  have up (n:ℕ):off n*siteWeight (n+1)=siteWeight n*(edge (n+1)*((n:ℝ)+2)):=by
    unfold off;rw [show edge (n+1)*siteWeight n*siteWeight (n+1)*siteWeight (n+1)=siteWeight n*(edge (n+1)*siteWeight (n+1)^2) by ring,real_weight_square];push_cast;ring
  have dn (n:ℕ):off n*siteWeight n=siteWeight (n+1)*(edge (n+1)*((n:ℝ)+1)):=by
    unfold off;rw [show edge (n+1)*siteWeight n*siteWeight (n+1)*siteWeight n=siteWeight (n+1)*(edge (n+1)*siteWeight n^2) by ring,real_weight_square]
  funext n;cases n with
  | zero=>change diag 0*siteWeight 0-off 0*siteWeight 1= -1*siteWeight 0;rw [up 0];norm_num [diag,edge];ring
  | succ n=>change diag (n+1)*siteWeight (n+1)-off (n+1)*siteWeight (n+2)-off n*siteWeight n= -1*siteWeight (n+1)
            rw [up,dn];unfold diag edge;push_cast;ring

theorem pole_value (n:ℕ):(statePoly n).eval (-1)=siteWeight n:=by
  have h:=mode_from_first (-1) siteWeight imaginary_row n
  simpa only [show siteWeight 0=1 by norm_num [siteWeight],mul_one] using h.symm

theorem pole_not_normalizable:¬Summable (fun n:ℕ=>(siteWeight n)^2):=by
  intro h
  have hb:=h.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  obtain ⟨n,hn⟩:=hb.exists
  rw [real_weight_square] at hn;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem volume_cosine_transfer (i j:ℕ):Tendsto (fun s=>Real.exp s*(transition i j s).re) atTop
    (𝓝 (-8*siteWeight i*siteWeight j)):=by
  have h:=finite_cosine_tail (statePoly i*statePoly j)
  rw [eval_mul,pole_value,pole_value,←mul_assoc] at h;exact h

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.volume_cosine_transfer
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.pole_not_normalizable
