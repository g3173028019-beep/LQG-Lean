import LQG.Phenomenology.ThiemannDirectionalRates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A conserved phase-anisotropy charge for the effective Bianchi model
On a positive triad chart u_i=log p_i, z_i=p_i c_i, with constant
{z_i,u_j}=8πGγ δ_ij. Write V=exp(Σu_i/2), h_i=λz_i/V. A source depending
on the triads only through V is isotropic in stress. The full Thiemann
Hamiltonian depends on u only through their sum; it does not, in general,
depend symmetrically on the three momenta at a fixed phase-space point.
The consequence is conservation of z_i−z_j for *actual Hamiltonian
derivatives*, not conservation of particle-like shear or a choice of a
de Sitter endpoint. Phase-gap dilution when V diverges is conditional.
-/
namespace LQG.Phenomenology.Thiemann

open LQG.Phenomenology.FlatFLRW
open scoped BigOperators Topology
open Filter
noncomputable section

/-- One canonical pair, other legs Poisson commute. -/
theorem poisson_log_chart (M : Model) (p c : ℝ) (hp : 0 < p) :
    8*Real.pi*M.G*M.γ *
      (deriv (fun d : ℝ => p*d) c * deriv Real.log p -
       deriv (fun q : ℝ => q*c) p * deriv (fun _ : ℝ => Real.log p) c) =
      8*Real.pi*M.G*M.γ := by
  have h1 := ((hasDerivAt_id c).const_mul p).deriv
  change deriv (fun d : ℝ => p*d) c = _ at h1
  rw [h1, (Real.hasDerivAt_log hp.ne').deriv, (hasDerivAt_const c (Real.log p)).deriv]
  field_simp [hp.ne']
  ring

def chartVolume (u : Fin 3 → ℝ) : ℝ := Real.exp ((∑ i, u i)/2)
def holonomyPhase (M : Model) (u z : Fin 3 → ℝ) (i : Fin 3) : ℝ := M.lam*z i/chartVolume u

def chartHamiltonian (M : Model) (energy : ℝ → ℝ) (u z : Fin 3 → ℝ) : ℝ :=
  anisotropicConstraint M (holonomyPhase M u z 0) (holonomyPhase M u z 1)
    (holonomyPhase M u z 2) (chartVolume u) (energy (chartVolume u))

def translateLeg (u : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) (j : Fin 3) : ℝ :=
  u j + if j=i then s else 0

theorem translated_volume (u : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    chartVolume (translateLeg u i s) = Real.exp (((∑ j, u j)+s)/2) := by
  simp [chartVolume,translateLeg,Finset.sum_add_distrib]

/-- Canonical momentum drift uses the derivative of H along an actual single
u-coordinate line with all z and other u coordinates held fixed. -/
def chargeRate (M : Model) (energy : ℝ → ℝ) (u z : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (8*Real.pi*M.G*M.γ) * deriv (fun s => chartHamiltonian M energy (translateLeg u i s) z) 0

theorem equal_charge_rates (M : Model) (energy : ℝ → ℝ) (u z : Fin 3 → ℝ) (i j : Fin 3) :
    chargeRate M energy u z i = chargeRate M energy u z j := by
  have he : (fun s => chartHamiltonian M energy (translateLeg u i s) z) =
      fun s => chartHamiltonian M energy (translateLeg u j s) z := by
    funext s
    simp only [chartHamiltonian,holonomyPhase,translated_volume]
  unfold chargeRate
  rw [he]

/-- Entire solutions are used only to express a global-in-time conserved
quantity; the differential implication is pointwise and needs no completeness. -/
theorem conserved_charge (M : Model) (energy : ℝ → ℝ) (u z : ℝ → Fin 3 → ℝ)
    (hz : ∀ i t, HasDerivAt (fun s => z s i) (chargeRate M energy (u t) (z t) i) t)
    (i j : Fin 3) (s t : ℝ) : z t i-z t j=z s i-z s j := by
  have hder (v : ℝ) : HasDerivAt (fun w => z w i - z w j) 0 v := by
    apply ((hz i v).sub (hz j v)).congr_deriv
    rw [equal_charge_rates M energy (u v) (z v) i j, sub_self]
  exact is_const_of_deriv_eq_zero (fun v => (hder v).differentiableAt)
    (fun v => (hder v).deriv) t s

theorem phase_gap_identity (M : Model) (energy : ℝ → ℝ) (u z : ℝ → Fin 3 → ℝ)
    (hz : ∀ i t, HasDerivAt (fun s => z s i) (chargeRate M energy (u t) (z t) i) t)
    (i j : Fin 3) (s t : ℝ) :
    holonomyPhase M (u t) (z t) i - holonomyPhase M (u t) (z t) j =
      M.lam*(z s i-z s j)/chartVolume (u t) := by
  unfold holonomyPhase
  rw [← conserved_charge M energy u z hz i j s t]
  ring

theorem phase_gap_redshifts (M : Model) (energy : ℝ → ℝ) (u z : ℝ → Fin 3 → ℝ)
    (hz : ∀ i t, HasDerivAt (fun s => z s i) (chargeRate M energy (u t) (z t) i) t)
    (hV : Tendsto (fun t => chartVolume (u t)) atTop atTop) (i j : Fin 3) :
    Tendsto (fun t => holonomyPhase M (u t) (z t) i - holonomyPhase M (u t) (z t) j)
      atTop (𝓝 0) := by
  have he := fun t => phase_gap_identity M energy u z hz i j 0 t
  simp_rw [he]
  exact hV.const_div_atTop _

end
end LQG.Phenomenology.Thiemann

#print axioms LQG.Phenomenology.Thiemann.phase_gap_redshifts
