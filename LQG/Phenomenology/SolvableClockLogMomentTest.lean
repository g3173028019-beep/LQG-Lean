import LQG.Phenomenology.SolvableClockSpatialSurvival
import Mathlib.Analysis.SumIntegralComparisons

/-! # The logarithmic volume moment test on the physical lattice
The high-volume mesh, not the finite-time effective trajectory, decides
whether logarithmic volume powers are integrable. This file establishes
the lattice comparison series all the way to its endpoint. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def clockCoord (t:ℝ):ℝ:=log (4*(t+1))
def logWeight(p t:ℝ):ℝ:=(t+1)⁻¹*(clockCoord t)^p

theorem coord_pos {t:ℝ}(ht:0≤t):0<clockCoord t:=log_pos (by linarith)
theorem coord_inc:StrictMonoOn clockCoord (Ici 0):=by
  intro x hx y hy hab;apply log_lt_log (by change 0<4*(x+1);linarith [show 0≤x from hx]);linarith

theorem coord_image:clockCoord '' Ioi 0=Ioi (log 4):=by
  ext v;constructor
  · rintro ⟨t,ht,rfl⟩;apply log_lt_log (by norm_num);linarith [show 0<t from ht]
  · intro h
    have h':4<exp v:= (log_lt_iff_lt_exp (by norm_num)).mp h
    refine ⟨exp v/4-1,(by change 0<exp v/4-1;linarith),?_⟩
    rw [clockCoord,show 4*(exp v/4-1+1)=exp v by ring,log_exp]

theorem coord_integrable (p:ℝ):IntegrableOn (logWeight p) (Ioi 0) ↔ p < -1:=by
  have D(t:ℝ)(ht:t∈Ioi 0):HasDerivAt clockCoord (t+1)⁻¹ t:=by
    have h:0<t:=ht
    have F:=(((hasDerivAt_id t).add_const 1).const_mul 4).log (by dsimp;linarith : 4*(t+1)≠0)
    apply F.congr_deriv;simp only [id_eq];field_simp
  have H:=integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn (s:=Ioi 0) measurableSet_Ioi
      (fun t ht=>(D t ht).hasDerivWithinAt) (coord_inc.monotoneOn.mono Ioi_subset_Ici_self) (fun y:ℝ=>y^p)
  rw [coord_image,integrableOn_Ioi_rpow_iff (log_pos (by norm_num : (1:ℝ)<4))] at H
  exact H.symm

theorem decreasing_weight {p:ℝ}(hp:p≤0):AntitoneOn (logWeight p) (Ici 0):=by
  intro x hx y hy h
  have h0:0≤x:=hx;have h1:0≤y:=hy
  apply mul_le_mul ((inv_le_inv₀ (by linarith :0<y+1) (by linarith :0<x+1)).mpr (by linarith))
       (rpow_le_rpow_of_nonpos (coord_pos h0) (coord_inc.monotoneOn hx hy h) hp)
       (rpow_nonneg (coord_pos h1).le _) (by positivity)

theorem log_weight_pos(p:ℝ){t:ℝ}(h:0≤t):0<logWeight p t:=by unfold logWeight;positivity [coord_pos h]

theorem discrete_log_test (p:ℝ):Summable (fun n:ℕ=>logWeight p n) ↔ p < -1:=by
  by_cases hp:p≤0
  · constructor
    · intro h
      exact (coord_integrable p).mp ((decreasing_weight hp).integrableOn_Ioi_zero_of_summable h (fun _ ht=>(log_weight_pos _ ht.le).le))
    · intro h
      exact (decreasing_weight hp).summable_of_integrableOn_Ioi_zero ((coord_integrable p).mpr h) (fun _ ht=>(log_weight_pos _ ht.le).le)
  · rw [iff_false_intro (show ¬p < -1 by linarith),iff_false];intro H
    have hi:Summable (fun n:ℕ=>logWeight 0 n):=by
      apply H.of_norm_bounded_eventually_nat
      filter_upwards [center_infty.eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs,abs_of_pos (log_weight_pos _ (Nat.cast_nonneg n))]
      apply mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by linarith : (0:ℝ)≤p)) (by positivity)
    have hI:IntegrableOn (logWeight 0) (Ioi 0):=(decreasing_weight (le_rfl : (0:ℝ)≤0)).integrableOn_Ioi_zero_of_summable hi (fun _ ht=>(log_weight_pos _ ht.le).le)
    linarith [(coord_integrable 0).mp hI]

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.discrete_log_test
