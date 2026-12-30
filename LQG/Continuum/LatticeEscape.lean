import LQG.Continuum.MeasuredFaceEscape
import LQG.Continuum.HaarCompactNull
/-! A normalized finite 4-dimensional Han amplitude vanishes pointwise off
a Haar-null locus, even though all other faces and the high spins remain. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem select_factor {I:Type*}[Fintype I](a:I→ℝ)(H:∀i,0≤a i ∧ a i≤1)(j:I):
 (∏i,a i)≤a j:=by
  classical
  rw [←Finset.prod_erase_mul univ a (mem_univ j)]
  exact (mul_le_mul_of_nonneg_right (prod_le_one₀ (fun i _=>(H i).1) (fun i _=>(H i).2)) (H j).1).trans_eq (one_mul _)
theorem chosen_face (δ:Axis→V)(l g:ℝ)(A:ℕ)(h:3≤A)(hl:0<l)(x:Field V):
 ‖amplitude δ A l g x‖ ≤ ‖faceIntegral A l g (loopFrames δ 0 0 x)‖:=by
  let a(v:V)(d:Plane):=‖faceIntegral A l g (loopFrames δ v d x)‖
  have B(v:V)(d:Plane):0≤a v d ∧ a v d≤1:=⟨norm_nonneg _,(face_majorized _ h _ _ hl _).trans (major_range _).2⟩
  rw [amplitude,norm_prod];simp_rw [norm_prod]
  exact (select_factor (fun v=>∏d,a v d) (fun v=>⟨prod_nonneg (fun i _=>(B v i).1),prod_le_one₀ (fun i _=>(B v i).1) (fun i _=>(B v i).2)⟩) (0:V)).trans (select_factor _ (B 0) (0:Plane))
theorem field_decay {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(x:Field V){m:ℕ}(hm:1 ≤ m):
 ‖amplitude δ (3*m+1) (t^3/4) g x‖ ≤ Angular.momentBound * (dampingWord (rDist (cornerFn δ 0 0 0 x)))^m:=by
  apply (chosen_face δ _ _ _ (by omega) (band_switch ht).1 x).trans
  have loop:loopFrames δ 0 0 x=cornerFn δ 0 0 0 x::(List.ofFn fun k:Fin 3=>cornerFn δ 0 0 k.succ x):=by
    simp only [loopFrames,List.map_ofFn,Function.comp_apply]
    rw [List.ofFn_succ];rfl
  rw [loop];exact actual_face_decay ht hm _ _ _
theorem field_zero {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ):
 ∀ᵐ x:Field V ∂siteMeasure V,Tendsto (fun m:ℕ=>‖amplitude δ (3*m+1) (t^3/4) g x‖) atTop (𝓝 0):=by
  filter_upwards [a_selected_corner δ] with x hx
  let R:=rDist (cornerFn δ 0 0 0 x)
  have H:0≤dampingWord R:=(cap_range _).1.le.trans (le_max_left ..)
  have L:=tendsto_pow_atTop_nhds_zero_of_lt_one H (damping_lt_one (ne_of_gt hx))
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    (show ∀ᶠ m:ℕ in atTop,‖amplitude δ (3*m+1) (t^3/4) g x‖≤Angular.momentBound*(dampingWord R)^m from (eventually_ge_atTop 1).mono fun m hm=>field_decay ht δ g x hm)
  simpa only [mul_zero] using L.const_mul Angular.momentBound
#print axioms field_zero
end LQG.Continuum.CubeStar
