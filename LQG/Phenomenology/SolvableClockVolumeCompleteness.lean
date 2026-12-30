import LQG.Phenomenology.SolvableClockFoldedTransform

/-! # Static completeness of the lattice spectrum and a clock without spectral axioms
The unitary obtained by transporting exp(isk) is now unconditional on this
concrete weighted folded Hilbert space. An unobserved spectral vector would
have zero cosine transform at all frequencies. Its actual even integrable
extension is then zero, and positivity of w(k) on k>0 recovers the vector.
This concerns the solvable ε=0 reduced model, not a choice of clock in full LQG. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.ClockReturn.Dilution
open Real Complex Filter Set MeasureTheory Submodule
open scoped Topology FourierTransform ENNReal InnerProductSpace
noncomputable section

theorem no_invisible_mode {g:Spe}(hg:g∈volumeSpanᗮ):g=0:=by
  have Z:=ordinary_fourier_separates (mirror_int g) (fun u=>by rw [mirror_fourier,perpendicular_cosine hg,mul_zero])
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (s:=Ioi (0:ℝ)) Z] with x hx hz
  have hx':0<x:=hx
  have hneg:-x∉Ioi (0:ℝ):=fun hn=>not_lt_of_ge (neg_nonpos.mpr hx'.le) (show 0< -x from hn)
  simp only [mirror,axisLift,indicator_of_mem hx,indicator_of_notMem hneg,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr (weight_pos hx).ne')

theorem concrete_complete:CompleteModes:=by
  have H:volumeSpanᗮ=⊥:=eq_bot_iff.mpr (fun g hg=>by rw [no_invisible_mode hg];exact zero_mem _)
  have eq_top:volumeSpan=⊤:=volumeSpan.orthogonal_eq_bot_iff.mp H
  exact le_of_eq eq_top.symm

def concreteClock:PhysicalClock:=physicalClock concrete_complete

theorem concrete_group:ClockGroup concreteClock:=physical_group concrete_complete

theorem concrete_density_peaks:peak concreteClock '' (Metric.sphere 0 1)=Ioo 0 1:=physical_peak_range concrete_complete

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.concrete_complete
#print axioms LQG.Phenomenology.ClockReturn.Spectral.concrete_density_peaks
