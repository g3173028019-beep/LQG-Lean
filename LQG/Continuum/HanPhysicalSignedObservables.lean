import LQG.Continuum.HanSignedVacuumSelection
import LQG.Continuum.HanExactSignedVariation
/-! Return the concentration to the *original signed*, separately normalized
noncompact path integral. Uniform control is independent of the chosen
measurable bounded observable (including indicators and varying probes). -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
def signedRow (δ:Axis→V)(t g:ℝ)(m:ℕ)(X:CubeStar.Field V):ℝ:=(fullModel δ (3*m+1) (t^3/4) g X).re
def signedMass (δ:Axis→V)(t g:ℝ)(m:ℕ):ℝ:=∫x,signedRow δ t g m x ∂siteMeasure V
def pathDistance (δ:Axis→V)(t g:ℝ)(m:ℕ):ℝ:=
 ∫x,abs (signedRow δ t g m x/signedMass δ t g m-|signedRow δ t g m x|/(absMass δ t g m).toReal) ∂siteMeasure V
theorem row_absolute {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):
 (∫x,|signedRow δ t g m x| ∂siteMeasure V)=(absMass δ t g m).toReal:=by
  let F:=fullModel δ (3*m+1) (t^3/4) g
  have e:(fun x=>|signedRow δ t g m x|)=fun x=>‖F x‖:=by
    funext x;change |(F x).re|=‖F x‖
    rw [←show ((F x).re:ℂ)=F x from full_reality ..];simp
  rw [e];exact integral_norm_eq_lintegral_eNorm (full_L1 δ (by omega) (band_switch ht).1 g).aestronglyMeasurable
theorem exact_path_distance {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)(hp:0<signedMass δ t g m):
 pathDistance δ t g m=(1-(meanSign δ t g m)^2)/(meanSign δ t g m):=by
  have I:Integrable (signedRow δ t g m) (siteMeasure V):=(full_L1 δ (by omega) (band_switch ht).1 g).re
  have J:=row_absolute ht δ g hm
  have pos:0<∫x,|signedRow δ t g m x| ∂siteMeasure V:=J ▸ absMass_real_pos ht δ g hm
  have H:=true_density_distance I pos hp
  dsimp only at H;rw [J] at H;exact H
theorem observable_control {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)
 {O:CubeStar.Field V→ℝ}(M:Measurable O)(B:∀x,|O x|≤1):
 abs ((∫x,O x*(signedRow δ t g m x/signedMass δ t g m) ∂siteMeasure V)-
 (∫x,O x*(|signedRow δ t g m x|/(absMass δ t g m).toReal) ∂siteMeasure V))≤pathDistance δ t g m:=by
  have I:Integrable (signedRow δ t g m) (siteMeasure V):=(full_L1 δ (by omega) (band_switch ht).1 g).re
  exact bounded_probe_distance (I.div_const _) (I.abs.div_const _) M B
theorem even_density_convergence {l:ℕ}(he:2∣l+1){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 Tendsto (fun m=>pathDistance (step (l+1)) t g m) atTop (𝓝 0):=by
  obtain ⟨H,P⟩:=signed_vacuum_eventually_positive he ht nt g
  have f:=((H.pow 2).const_sub 1).div H (by norm_num:(1:ℝ)≠0)
  apply (show Tendsto (fun m=>(1-(meanSign (step (l+1)) t g m)^2)/meanSign (step (l+1)) t g m) atTop (𝓝 0) by simpa [Pi.div_def] using f).congr'
  filter_upwards [P,eventually_ge_atTop (1:ℕ)] with m z hm
  exact (exact_path_distance ht _ g hm z).symm
#print axioms exact_path_distance
#print axioms observable_control
#print axioms even_density_convergence
end LQG.Continuum.Pocket
