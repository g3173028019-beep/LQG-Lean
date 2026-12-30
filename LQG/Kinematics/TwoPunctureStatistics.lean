import LQG.Kinematics.TwoPunctureResponse
import LQG.Kinematics.MagneticPairDistribution
/-! The actual AL spectral measure of a two-puncture Wilson probe is the
difference law of two independent uniform magnetic measurements, for all
spins, amplitudes and internal axes. Independent signs of the values are
a Ward selection on any Gauss state; independence is special to this loop. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Spin SpinAxis Wilson Spatial
theorem two_puncture_law (z:ℝ) (j:ℕ) (d:Point→Direction) (a:Point→ℝ) :
    Born.measure wall d a (wave z j)=pairLaw j (a (p₀ z)) (a (p₂ z)) := by
  apply Measure.ext_of_charFun;funext t
  rw [Born.born_character,weighted,response_two,pair_char,char_uniform,char_uniform,
    ←curve_neg,magnetic_sum,magnetic_sum]
theorem measured_half_spin (z:ℝ) (d:Point→Direction) (a:Point→ℝ)
    (h:a (p₀ z)=1) (k:a (p₂ z)=1):
    let μ:=Born.measure wall d a (wave z 1)
    μ {(-1:ℝ)}=1/4 ∧ μ {(0:ℝ)}=1/2 ∧ μ {(1:ℝ)}=1/4:=by
  dsimp only;rw [two_puncture_law,h,k];exact half_spin_probabilities
#print axioms two_puncture_law
#print axioms measured_half_spin
end LQG.Kinematics.Graph.PL.Surface.Probe
