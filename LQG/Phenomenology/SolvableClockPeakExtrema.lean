import LQG.Phenomenology.SolvableClockPulseBounds

/-! # No common value or positive floor for the quantum peak density
The lower endpoint uses a normalized, purely coherent physical clock
state, not an ensemble over different clock origins. The upper endpoint
uses the earlier constructed finite-volume, sharply prepared density
packets on precisely the same positive-frequency Hilbert space. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Real Complex Filter Set
open scoped Topology
noncomputable section

theorem arbitrarily_low_peak {V:PhysicalClock}(hg:ClockGroup V){ε:ℝ}(hε:0<ε):
    ∃f:Hilb,‖f‖=1 ∧ ∀s,clockDensity V f s<ε:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (8/ε)
  have hm:0<(M:ℝ):=(by positivity : 0<(8:ℝ)/ε).trans hM
  have hM':0<M:=by exact_mod_cast hm
  obtain ⟨R,hR,htail⟩:=pulse_fades V (one_div_pos.mpr hm)
  obtain ⟨T,hT,hgood⟩:=((eventually_ge_atTop (2*R)).and ((separated_norm hg M).eventually_const_lt (show (M:ℝ)/2<M by linarith))).exists
  let w:=separated V M T
  have hw:(M:ℝ)/2<‖w‖^2:=hgood
  have hn:0<‖w‖:=by nlinarith [norm_nonneg w]
  let f:Hilb:=((‖w‖⁻¹:ℝ):ℂ) • w
  have hf:‖f‖=1:=by rw [show f=((‖w‖⁻¹:ℝ):ℂ) •w from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  refine ⟨f,hf,?_⟩;intro s
  have hb:‖diffusionOp (V.evolve s w)‖≤2:=pulse_uniform hg hM' hR hT htail s
  have hd:clockDensity V f s=‖diffusionOp (V.evolve s w)‖^2/‖w‖^2:=by
    rw [clockDensity,mean_as_square,show f=((‖w‖⁻¹:ℝ):ℂ) •w from rfl,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)];ring
  rw [hd];apply (div_lt_iff₀ (sq_pos_of_pos hn)).mpr
  have ht:8<(M:ℝ)*ε:=(div_lt_iff₀ hε).mp hM
  have hw':(M:ℝ)/2*ε<‖w‖^2*ε:=mul_lt_mul_of_pos_right hw hε
  nlinarith [sq_le_sq₀ (norm_nonneg (diffusionOp (V.evolve s w))) (by norm_num : (0:ℝ)≤2) |>.mpr hb]

theorem arbitrarily_high_peak {V:PhysicalClock}(hg:ClockGroup V){a:ℝ}(ha:a<1):
    ∃f:Hilb,‖f‖=1 ∧ a<clockDensity V f 0:=by
  obtain ⟨z,hz,he⟩:=phase_of_density (a:=1) ⟨zero_le_one,le_rfl⟩
  have hs:Tendsto windowScale atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hn: Tendsto (fun L=>6*windowScale L) atTop (𝓝 0):=by simpa using hs.const_mul 6
  obtain ⟨L,hL⟩:=(hn.eventually_lt_const (sub_pos.mpr ha)).exists
  let f:=boxState 1 L z
  have hf:‖f‖=1:=box_unit hz _ _
  have hb:=box_residual hz (N:=1) (by decide) L
  rw [he] at hb
  have hm:=((mean_from_residual f hf 1).trans hb)
  refine ⟨f,hf,?_⟩;rw [clockDensity,clock_identity hg]
  linarith [(abs_le.mp hm).1]

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.arbitrarily_low_peak
#print axioms LQG.Phenomenology.ClockReturn.Dilution.arbitrarily_high_peak
