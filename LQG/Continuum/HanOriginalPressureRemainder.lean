import LQG.Continuum.HanPhysicalEvenThermodynamics
import LQG.Continuum.HanOriginalSignedBulk
/-! The thermodynamic bulk pressure fixes a normalization, not just a
leading exponential. The actual bulk-subtracted finite-box observable
of (29) is ≥1 on every even four-torus for all sufficiently large caps.
A finite universal continuum limit and real analyticity do not follow. -/
noncomputable section
open Filter Real MeasureTheory Set Finset
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect
def physicalPressure (m:ℕ)(t g:ℝ)(c:ℝ≥0):ℝ:=evenPressure m t g+log (siteFactor c (t^3/4) (3*m+1))
theorem physical_density_limit {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀(a b c d:ℕ→ℕ),Tendsto a atTop atTop→Tendsto b atTop atTop→Tendsto c atTop atTop→Tendsto d atTop atTop→
 Tendsto (fun n=>log (rawBox (generators (a n) (b n) (c n) (d n)) (3*m+1) (t^3/4) g h)/(vbox (a n) (b n) (c n) (d n):ℝ))
 atTop (𝓝 (physicalPressure m t g h)):=by
  filter_upwards [signed_pressure_exists ht nt g,uniform_even_signed_bulk ht nt g (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m P H hm
  intro a b c d A B C D
  let K:=siteFactor h (t^3/4) (3*m+1)
  have pos:0<K:=mul_pos (pow_pos (show 0<(h:ℝ) from hp) _) (pow_pos (HanFace.positive_partition (band_switch ht).1 (by omega:3 ≤ 3*m+1)) _)
  apply ((P.2 a b c d A B C D).add_const (log K)).congr
  intro n
  let V:=vbox (a n) (b n) (c n) (d n)
  let W:=rectangle (a n) (b n) (c n) (d n) m t g
  have wp:0<W:=(H ..).1
  rw [raw_box _ (by omega:3 ≤ 3*m+1) (band_switch ht).1,four_card,←frame_box_polar _ hm (band_switch ht).1]
  change log W/(V:ℝ)+log K=log (K^V*W)/(V:ℝ)
  exact (add_comm ..).trans (shift_pressure_density V (box_cells_pos ..) pos wp).symm
theorem compensated_even_floor {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀a b c d:ℕ,1 ≤ compensated (physicalPressure m t g h) (vbox a b c d)
 (rawBox (generators a b c d) (3*m+1) (t^3/4) g h):=by
  filter_upwards [signed_pressure_exists ht nt g,uniform_even_signed_bulk ht nt g (ε:=1) one_pos,eventually_ge_atTop (1:ℕ)] with m P H hm
  intro a b c d
  let v:=vbox a b c d;let W:=rectangle a b c d m t g
  have wp:0<W:=(H ..).1
  have v0:0<(v:ℝ):=by exact_mod_cast box_cells_pos a b c d
  have loglo:evenPressure m t g*(v:ℝ) ≤ log W:=(le_div_iff₀ v0).mp (P.1 a b c d)
  rw [physicalPressure,←four_card,original_compensated_box _ (by omega:3 ≤ 3*m+1) (band_switch ht).1 g hp,four_card,←frame_box_polar _ hm (band_switch ht).1]
  change 1 ≤ exp (-evenPressure m t g*(v:ℝ))*W
  conv_rhs=>arg 2;rw [←exp_log wp]
  rw [←exp_add];apply one_le_exp_iff.mpr;linarith only [loglo]
#print axioms physical_density_limit
#print axioms compensated_even_floor
end LQG.Continuum.HanBulk

