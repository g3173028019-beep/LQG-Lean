import LQG.SpinFoam.AlignedCartanRadial
import LQG.SpinFoam.WedgeLaplaceIntegral

/-! A genuinely integrated large-spin result in Lorentzian EPRL, for any
fixed real rapidity and Immirzi parameter and a highest-weight ray along
the relative boost. The cancellation of the rapid regime phase is explicit.
No large-spin approximation for the four remaining group integrals. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def transmission (γ r:ℝ):ℂ := (Real.pi:ℂ)/(↑(Real.cosh r)+(γ:ℂ)*↑(Real.sinh r)*I)

theorem transmission_eq (γ r:ℝ) :
    (Real.exp (-r):ℂ)*(Real.pi:ℂ)*(-(slope (radialParam r) γ)⁻¹)=transmission γ r := by
  have H:Real.exp r*radialParam r=Real.exp (-r) := by rw [radialParam,←Real.exp_add];ring_nf
  have H': (Real.exp r:ℂ)*(radialParam r:ℂ)=(Real.exp (-r):ℂ):=by exact_mod_cast H
  have den : ↑(Real.cosh r)+(γ:ℂ)*↑(Real.sinh r)*I = -(↑(Real.exp r)*slope (radialParam r) γ) := by
    simp only [Real.cosh_eq,Real.sinh_eq,ofReal_add,ofReal_sub,ofReal_div,ofReal_ofNat,slope,ofReal_neg,ofReal_one,ofReal_mul]
    linear_combination (1/2 - γ*I/2)*H'.symm
  simp only [transmission,den,div_eq_mul_inv,inv_neg,_root_.mul_inv_rev,Real.exp_neg,ofReal_inv];ring

theorem axis_asymptotic (γ r:ℝ) : Tendsto
    (fun n:ℕ=> (n:ℂ)*(oscillation γ r n)⁻¹*axisProp γ r n) atTop (𝓝 (transmission γ r)) := by
  have h:= (halfLine_asymptotic (show 0<radialParam r from Real.exp_pos _) γ).const_mul
    ((Real.exp (-r):ℂ)*(Real.pi:ℂ))
  rw [transmission_eq] at h
  apply h.congr'
  exact Eventually.of_forall (fun n=>by dsimp only;rw [exact_halfLine];field_simp [oscillation,Complex.exp_ne_zero] <;> ring)

/-- One face including the native (2j+1)c_γ measure prefactor. -/
def fullAxis (γ r:ℝ) (n:ℕ):ℂ:=coherentPhase γ*((n:ℂ)+1)*axisProp γ r n

theorem weighted_axis_asymptotic (γ r:ℝ) : Tendsto
    (fun n:ℕ=>(oscillation γ r n)⁻¹*fullAxis γ r n) atTop
      (𝓝 (coherentPhase γ*transmission γ r)) := by
  have h1:Tendsto (fun n:ℕ=>(1:ℂ)+1/n) atTop (𝓝 1):=by simpa using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)).const_add (1:ℂ)
  have H:=((h1.mul (axis_asymptotic γ r)).const_mul (coherentPhase γ))
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  unfold fullAxis;field_simp <;> ring

#print axioms transmission_eq
#print axioms axis_asymptotic
#print axioms weighted_axis_asymptotic
end
end LQG.SpinFoam.Laplace
