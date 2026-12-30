import LQG.Phenomenology.SolvableClockAllStateDilution

/-! # Actual continuity of the physical scalar clock in Hilbert norm
Only the verified differentiated spectral transitions and Craig's
isometry are used. No differentiability or finite-energy domain is
imposed on a general input state, and strong continuity is not a
spare premise in the density-peak theorem. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.QuantumDensity
open Complex Real Set Filter Finset
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
noncomputable section

theorem continuous_transition (m j:ℕ):Continuous (transition m j):=by
  apply continuous_iff_continuousAt.mpr;intro s
  rw [show transition m j=schKernel (statePoly m*statePoly j) from funext fun t=>(connect_wave _ t).symm]
  exact (unitary_d _ s).continuousAt

theorem weak_ket_continuity (V:PhysicalClock)(y:Hilb)(m:ℕ):Continuous (fun s=>inner ℂ y (V.evolve s (eye m))):=by
  let F:=fun (n:ℕ)(s:ℝ)=>inner ℂ (finiteCut y n) (V.evolve s (eye m))
  have hn (s:ℝ):‖V.evolve s (eye m)‖=1:=by rw [(V.evolve s).norm_map,eye,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),norm_one]
  have he (j:ℕ)(g:Hilb):inner ℂ (eye j) g=g j:=by rw [eye,lp.inner_single_left,RCLike.inner_apply];simp
  have hc (n:ℕ):Continuous (F n):=by
    have H (s:ℝ):F n s=∑j∈range n,conj (y j)*transition m j s:=by
      unfold F finiteCut;rw [sum_inner];apply sum_congr rfl;intro j _
      rw [inner_smul_left,he,V.matrix]
    rw [funext H];exact continuous_finsetSum _ fun i _=>continuous_const.mul (continuous_transition _ _)
  apply TendstoUniformly.continuous (p:=(atTop:Filter ℕ)) _ (Frequently.of_forall hc)
  apply Metric.tendstoUniformly_iff.mpr;intro e he
  filter_upwards [Metric.tendsto_nhds.mp (cut_limit y) e he] with n H s
  rw [dist_comm,dist_eq_norm,←inner_sub_left]
  exact ((norm_inner_le_norm ..).trans_eq (by rw [hn,mul_one,dist_eq_norm])).trans_lt H

theorem ket_continuity (V:PhysicalClock)(m:ℕ):Continuous (fun s=>V.evolve s (eye m)):=by
  apply continuous_iff_continuousAt.mpr;intro t
  let y:=V.evolve t (eye m)
  have hn (s:ℝ):‖V.evolve s (eye m)‖=1:=by rw [(V.evolve s).norm_map,eye,lp.norm_single (by norm_num : 0<(2:ℝ≥0∞)),norm_one]
  have hy:‖y‖=1:=hn t
  have H:Continuous (fun s=>‖y‖^2-2*(inner ℂ y (V.evolve s (eye m))).re+1):=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp (weak_ket_continuity V y m)))).add continuous_const
  have hp (s:ℝ):‖y-V.evolve s (eye m)‖^2=‖y‖^2-2*(inner ℂ y (V.evolve s (eye m))).re+1:=by
    simpa only [hn s,one_pow,RCLike.re_to_complex] using (norm_sub_sq (𝕜:=ℂ) y (V.evolve s (eye m)))
  have hz:‖y‖^2-2*(inner ℂ y (V.evolve t (eye m))).re+1=0:=by
    rw [←hp];simp [y]
  have ht:=H.continuousAt (x:=t) |>.tendsto;rw [hz] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr;have hh:=ht.sqrt;rw [Real.sqrt_zero] at hh
  apply hh.congr;intro s;rw [←hp,Real.sqrt_sq (norm_nonneg _),dist_comm,dist_eq_norm]

theorem physical_strong_continuity (V:PhysicalClock)(f:Hilb):Continuous (fun s=>V.evolve s f):=by
  let F:=fun (n:ℕ)(s:ℝ)=>V.evolve s (finiteCut f n)
  have hc (n:ℕ):Continuous (F n):=by
    have H(s:ℝ):F n s=∑j∈range n,(f j) • V.evolve s (eye j):=by simp [F,finiteCut]
    rw [funext H];exact continuous_finsetSum _ fun j _=>(show Continuous (fun _:ℝ=>f j) from continuous_const).smul (ket_continuity V j)
  apply TendstoUniformly.continuous (p:=(atTop:Filter ℕ)) _ (Frequently.of_forall hc)
  apply Metric.tendstoUniformly_iff.mpr;intro e he
  filter_upwards [Metric.tendsto_nhds.mp (cut_limit f) e he] with n H s
  change dist (V.evolve s f) (V.evolve s (finiteCut f n))<e
  rw [(V.evolve s).isometry.dist_eq,dist_comm];exact H

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.physical_strong_continuity
