import LQG.Phenomenology.SolvableClockPeakExtrema
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Exact set of all global density maxima of normalized physical states
Pointwise sharpness of the instantaneous density bound is insufficient
for this result about an entire history. We combine the separated pure
states with a uniform stability bound on the peak functional; intermediate
heights are actual maxima of individual states, not ensemble averages. -/
namespace LQG.Phenomenology.ClockReturn.Dilution
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityVolume
open Real Complex Metric Set
open scoped Topology
noncomputable section

def peak (V:PhysicalClock)(f:Hilb):ℝ:=sSup (range (clockDensity V f))

theorem peak_attained (V:PhysicalClock){f:Hilb}(hf:‖f‖=1):
    ∃a,clockDensity V f a=peak V f ∧ ∀s,clockDensity V f s≤peak V f:=by
  obtain ⟨a,_,_,h⟩:=finite_subcritical_peak V f hf
  have H:IsGreatest (range (clockDensity V f)) (clockDensity V f a):=⟨⟨a,rfl⟩,fun y ⟨s,e⟩=>e ▸ h s⟩
  rw [peak,H.csSup_eq];exact ⟨a,rfl,h⟩

private theorem peak_difference (V:PhysicalClock){u v:Hilb}(hu:‖u‖=1)(hv:‖v‖=1):peak V u-peak V v≤2*‖u-v‖:=by
  obtain ⟨t,ht,_⟩:=peak_attained V hu
  obtain ⟨_,_,H⟩:=peak_attained V hv
  have h:=mean_difference (V.evolve t v) (V.evolve t u)
  rw [←map_sub,(V.evolve t).norm_map,(V.evolve t).norm_map,(V.evolve t).norm_map,hu,hv] at h
  change |clockDensity V u t-clockDensity V v t|≤_ at h
  linarith [(abs_le.mp h).2,H t]

theorem peak_stable (V:PhysicalClock):LipschitzOnWith 2 (peak V) (sphere 0 1):=by
  apply LipschitzOnWith.of_dist_le_mul;intro u hu v hv
  rw [mem_sphere,dist_zero_right] at hu hv
  rw [Real.dist_eq,dist_eq_norm];apply abs_le.mpr
  have hb:=peak_difference V hv hu;rw [norm_sub_rev v u] at hb
  exact ⟨by norm_num;linarith,by simpa using peak_difference V hu hv⟩

private theorem sphere_connected:IsPreconnected (sphere (0:Hilb) 1):=by
  have hpos:0<Module.rank ℂ Hilb:=rank_pos_iff_exists_ne_zero.mpr ⟨eye 0,by intro h;have hx:=initial_unit 0;rw [h,norm_zero] at hx;norm_num at hx⟩
  have hr:1<Module.rank ℝ Hilb:=by
    rw [rank_real_of_complex Hilb];apply (show 1<(2:Cardinal) by norm_num).trans_le
    calc (2:Cardinal)=2*1:=by simp
         _≤2*Module.rank ℂ Hilb:=mul_le_mul_of_nonneg_left (Cardinal.one_le_iff_pos.mpr hpos) zero_le
  exact (isConnected_sphere hr 0 (by norm_num : (0:ℝ)≤1)).isPreconnected

theorem exact_peak_range {V:PhysicalClock}(hg:ClockGroup V):peak V '' (sphere 0 1)=Ioo 0 1:=by
  ext z;constructor
  · rintro ⟨f,hf,rfl⟩;rw [mem_sphere,dist_zero_right] at hf
    obtain ⟨a,ha,_⟩:=peak_attained V hf;rw [←ha];exact strict_clock_density V f hf a
  · intro hz
    obtain ⟨f,hf,hL⟩:=arbitrarily_low_peak hg hz.1
    obtain ⟨u,hu,hH⟩:=arbitrarily_high_peak hg hz.2
    obtain ⟨a,ha,_⟩:=peak_attained V hf
    obtain ⟨_,_,hU⟩:=peak_attained V hu
    apply sphere_connected.intermediate_value (mem_sphere_zero_iff_norm.mpr hf) (mem_sphere_zero_iff_norm.mpr hu) (peak_stable V).continuousOn
    exact ⟨ha ▸ (hL a).le,hH.le.trans (hU 0)⟩

end
end LQG.Phenomenology.ClockReturn.Dilution
#print axioms LQG.Phenomenology.ClockReturn.Dilution.exact_peak_range
