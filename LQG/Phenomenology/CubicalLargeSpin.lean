import LQG.Phenomenology.CubicalGaussFidelity
import LQG.Phenomenology.CubicalTransverseMaster

/-! # Weak diagonal flux suppression is not approximate strong Gauss invariance
Even as the transverse master divided by the Casimir tends to zero, an
unaveraged product of extremal modes has *vanishing normalized weight*
in the exact gauge-invariant subspace whenever any edge spin diverges.
When all the spin axes coincide the surviving fraction can be computed
exactly for every finite collection, not merely bounded.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Real Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {E:Type*} [Fintype E]

theorem survival_ratio (n:E→ℕ) (F:E→SU2):
    ‖(bouquet E).gaussSpace.starProjection (embed (magneticProduct n F))‖^2/
      ‖embed (magneticProduct n F)‖^2=keptFraction n F:=by
  rw [projection_mass,raw_mass];field_simp [(haarMass_pos n).ne']

theorem lost_fraction (n:E→ℕ) (F:E→SU2):
    ‖(bouquet E).gaussSpaceᗮ.starProjection (embed (magneticProduct n F))‖^2/
      ‖embed (magneticProduct n F)‖^2=1-keptFraction n F:=by
  let x:=embed (magneticProduct n F);let S:=(bouquet E).gaussSpace
  have h:=S.norm_sq_eq_add_norm_sq_starProjection x
  change ‖Sᗮ.starProjection x‖^2/‖x‖^2=_
  have hM:‖x‖^2=haarMass n:=raw_mass n F
  have hS:‖S.starProjection x‖^2=haarMass n*keptFraction n F:=projection_mass n F
  rw [hM,hS] at h
  rw [hM];apply (div_eq_iff (haarMass_pos n).ne').mpr;linarith

theorem strong_gauge_fraction_vanishes (n:ℕ→E→ℕ) (F:ℕ→E→SU2) (i:E)
    (hi:Tendsto (fun t=>n t i) atTop atTop):
    Tendsto (fun t=>keptFraction (n t) (F t)) atTop (𝓝 0) ∧
    Tendsto (fun t=>‖(bouquet E).gaussSpaceᗮ.starProjection (embed (magneticProduct (n t) (F t)))‖^2/
      ‖embed (magneticProduct (n t) (F t))‖^2) atTop (𝓝 1):=by
  have h:Tendsto (fun t=>(n t i:ℝ)+1) atTop atTop:=(tendsto_natCast_atTop_atTop.comp hi).atTop_add tendsto_const_nhds
  have hkept:=squeeze_zero (fun t=>(fraction_bound (n t) (F t) i).1)
    (fun t=>(fraction_bound (n t) (F t) i).2) h.inv_tendsto_atTop
  refine ⟨hkept,?_⟩
  simp_rw [lost_fraction];simpa only [sub_zero] using hkept.const_sub (1:ℝ)

theorem common_frame_exact (n:E→ℕ) (F:SU2):
    keptFraction n (fun _=>F)=((∑e,n e:ℕ)+1:ℝ)⁻¹:=by
  have he (g:SU2):returnProduct n (fun _=>F) g=overlap (∑e,n e) (F⁻¹*g*F):=by
    unfold returnProduct overlap;simp_rw [LQG.SpinFoam.Edge.highest,norm_pow,←pow_mul]
    rw [Finset.prod_pow_eq_pow_sum,←Finset.sum_mul]
  unfold keptFraction;simp_rw [he]
  exact (conjugation_integral F _).trans (mean_overlap _)

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.strong_gauge_fraction_vanishes
#print axioms LQG.Phenomenology.CubicalReduction.common_frame_exact
