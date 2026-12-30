import LQG.SpinFoam.BoostOrientation
import LQG.SpinFoam.BoostRadialReturn
import LQG.SpinFoam.PhysicalFaceReturn

/-! The radial return is the full SL₂(ℂ) Haar integral of a measurable
positive physical observable, not merely a radial trajectory: genuine
coherent boundary integrations, both SU₂ factors in Cartan decomposition
and the 4π³ hyperbolic Jacobian are retained. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Filter Finset Real LightlikePort Edge Laplace
open scoped Topology ENNReal
noncomputable section

def dressedReturn(γ:ℝ)(n:ℕ)(G:Frame):ℝ:=((n:ℝ)+1)^2*∫g,polarizationPower γ n 1 G g ∂rotationMeasure
theorem intrinsic_response(γ:ℝ)(n:ℕ)(G:Frame):dressedReturn γ n G=magneticMass γ (arcosh (coshDist G)) n:=by
  obtain ⟨u,v,s,hg⟩:=exists_cartan G
  have h:(1:Frame)⁻¹*G=embed u*cartanFrame (2*(s/2))*embed v:=by
    rw [inv_one,one_mul,show 2*(s/2)=s by ring,←cartan_bridge];exact hg
  rw [dressedReturn,angular_return γ n 1 G u v (s/2) h]
  have eq:arcosh (coshDist G)=|s|:=by rw [hg,coshDist_cartan,←cosh_abs,arcosh_cosh (abs_nonneg _)]
  rw [eq,mass_abs];rfl

theorem physical_haar_return (γ:ℝ)(n:ℕ):
  (∫⁻G:Frame,ENNReal.ofReal (dressedReturn γ n G) ∂haarC)=
    ENNReal.ofReal (4*Real.pi^3)*∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ n R):=by
  let F(t:ℝ):=ENNReal.ofReal (magneticMass γ (arcosh t) n)
  have am:Measurable arcosh:=by unfold arcosh;fun_prop
  have mf:Measurable F:=by
    apply ENNReal.measurable_ofReal.comp
    have ms:Measurable (fun R:ℝ=>magneticMass γ R n):=Finset.measurable_fun_sum _ (fun k _=>(transfer_rapidity_meas γ n k).norm.pow_const 2)
    exact ms.comp am
  simp_rw [intrinsic_response]
  change (∫⁻G:Frame,F (coshDist G) ∂haarC)=_
  rw [lintegral_coshDist_sinh mf];congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi;intro R hr
  simp only [F,Real.arcosh_cosh (le_of_lt hr),radialReturn,ENNReal.ofReal_mul (sq_nonneg _),magneticMass]

theorem global_haar_high_spin (γ:ℝ):Tendsto (fun n:ℕ=>∫⁻G:Frame,ENNReal.ofReal (dressedReturn γ n G) ∂haarC)
    atTop (𝓝 ⊤):=by
  let c:=ENNReal.ofReal (4*Real.pi^3)
  have hc:c≠0:=ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have T:=(ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r:=4*Real.pi^3))).continuousAt.tendsto.comp (unrestricted_return_escapes γ)
  change Tendsto (fun n:ℕ=>c*∫⁻R in Ioi (0:ℝ),ENNReal.ofReal (radialReturn γ n R)) atTop (𝓝 (c*⊤)) at T
  rw [ENNReal.mul_top hc] at T;simpa only [physical_haar_return] using T
#print axioms physical_haar_return
#print axioms global_haar_high_spin
end
end LQG.SpinFoam.Magnetic
