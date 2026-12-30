import LQG.Continuum.BareEvenHeat
/-! Exponential instability/damping under the actual N-fold bare face
convolution away from balance: parity-selected half-integer modes may grow
even though the radial curvature of the microscopic peak is positive.
We do not infer a singularity of the four-dimensional partition function. -/
noncomputable section
open Real Filter
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

private theorem small_powers {f:ℕ→ℝ} {a:ℝ} (hf:Tendsto f atTop (𝓝 a)) (ha:0<a) (ha':a<1)
    {N:ℕ→ℕ} (hN:Tendsto N atTop atTop) : Tendsto (fun n=>f n^N n) atTop (𝓝 0) := by
  let c:=(1+a)/2
  have hca:a<c:=by dsimp [c];linarith
  have hcp:0≤c:=by linarith
  have hc1:c<1:=by dsimp [c];linarith
  apply squeeze_zero'
  · exact (hf.eventually_const_lt ha).mono fun n hn=>pow_nonneg hn.le _
  · exact ((hf.eventually_const_lt ha).and (hf.eventually_lt_const hca)).mono fun n hn=>
      pow_le_pow_left₀ hn.1.le hn.2.le _
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one hcp hc1).comp hN

private theorem big_powers {f:ℕ→ℝ} {a:ℝ} (hf:Tendsto f atTop (𝓝 a)) (ha:1<a)
    {N:ℕ→ℕ} (hN:Tendsto N atTop atTop) : Tendsto (fun n=>f n^N n) atTop atTop := by
  let c:=(1+a)/2
  have hc1:1<c:=by dsimp [c];linarith
  have hca:c<a:=by dsimp [c];linarith
  have hl: Tendsto (fun n=>c^N n) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hc1).comp hN
  apply tendsto_atTop.2;intro b
  filter_upwards [hl.eventually_ge_atTop b,hf.eventually_const_lt hca] with n hn hc
  exact hn.trans (pow_le_pow_left₀ (by linarith) hc.le _)

theorem parity_norm_guard {t:ℝ} (ht:t∈band) (p:ℕ) : |fluxSign p*eta t|<1 := by
  simpa [fluxSign,abs_mul,abs_pow] using parity_weight_guard ht

theorem spinor_subcritical {t:ℝ} (ht:t∈band) (p r:ℕ) (hp:0<fluxSign p*eta t)
    {N:ℕ→ℕ} (hN:Tendsto N atTop atTop) :
    Tendsto (fun v:ℕ=>eigen (t^3/4) (parityCut p v) (2*r+1)^N v) atTop (𝓝 0) := by
  have h:=abs_lt.mp (parity_norm_guard ht p)
  apply small_powers (spinorial_cluster ht p r) _ _ hN
  · exact div_pos (by linarith [h.2]) (parity_positive ht p)
  · apply (div_lt_one (parity_positive ht p)).2;linarith

theorem spinor_supercritical {t:ℝ} (ht:t∈band) (p r:ℕ) (hp:fluxSign p*eta t<0)
    {N:ℕ→ℕ} (hN:Tendsto N atTop atTop) :
    Tendsto (fun v:ℕ=>eigen (t^3/4) (parityCut p v) (2*r+1)^N v) atTop atTop := by
  apply big_powers (spinorial_cluster ht p r) _ hN
  apply (one_lt_div (parity_positive ht p)).2;linarith

theorem negative_endpoint_split (r:ℕ) :
    Tendsto (fun v:ℕ=>eigen (lowerT^3/4) (parityCut 0 v) (2*r+1)^(parityCut 0 v)) atTop atTop ∧
    Tendsto (fun v:ℕ=>eigen (lowerT^3/4) (parityCut 1 v) (2*r+1)^(parityCut 1 v)) atTop (𝓝 0) := by
  have hab : lowerT≤upperT:=by norm_num [lowerT,upperT]
  have ht:lowerT∈band:=Set.left_mem_Icc.mpr hab
  refine ⟨spinor_supercritical ht 0 r ?_ (cut_cofinal 0),spinor_subcritical ht 1 r ?_ (cut_cofinal 1)⟩
  · simpa [fluxSign] using endpoint_imbalance.1
  · simpa [fluxSign] using endpoint_imbalance.1

theorem positive_endpoint_split (r:ℕ) :
    Tendsto (fun v:ℕ=>eigen (upperT^3/4) (parityCut 0 v) (2*r+1)^(parityCut 0 v)) atTop (𝓝 0) ∧
    Tendsto (fun v:ℕ=>eigen (upperT^3/4) (parityCut 1 v) (2*r+1)^(parityCut 1 v)) atTop atTop := by
  have hab : lowerT≤upperT:=by norm_num [lowerT,upperT]
  have ht:upperT∈band:=Set.right_mem_Icc.mpr hab
  refine ⟨spinor_subcritical ht 0 r ?_ (cut_cofinal 0),spinor_supercritical ht 1 r ?_ (cut_cofinal 1)⟩
  · simpa [fluxSign] using endpoint_imbalance.2
  · simpa [fluxSign] using endpoint_imbalance.2
#print axioms negative_endpoint_split
#print axioms positive_endpoint_split
end LQG.Continuum.MatrixClass
