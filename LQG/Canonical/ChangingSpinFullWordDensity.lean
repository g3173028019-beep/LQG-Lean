import LQG.Canonical.ChangingSpinFullWordLimit
import LQG.Canonical.ChangingSpinWordMeasure
/-! Selected, genuinely dressed graph-ket spectral law. In the energy
window centered at (16 d_{1/2}−d_1)/15 there is no eigenvalue atom and no
singular-continuous weight for the specific two-creation history + then −.
No assertion is made here about that history outside the window. -/
namespace LQG.Canonical.ChangingSpinTree.WordCavity
noncomputable section
open MeasureTheory Filter Set PoissonOrder HilbertCavity
open scoped Topology
def radiusFactor(g r:ℝ):ℝ:=r+|HilbertWall.center g-diagS g 1|+(1/12)/dn
def densityBound(g r:ℝ):ℝ:=
  let S:=(16*dn-15*r)⁻¹;let h:=radiusFactor g r
  S+(225/4)*(S*S)*(h*h*dn⁻¹+h)

theorem dressed_bound (g x y r:ℝ)(hy:0<y)(spos:0<16*dn-15*r)
    (rad:‖spectralZ x y-(HilbertWall.center g:ℂ)‖≤r)(u:H)
    (hu:(u,spectralZ x y •u+ket state)∈ChangingSpinTree.G g):
    ‖u state‖≤densityBound g r:=by
  let m:=HilbertWall.bare g x y hy;let v:=HilbertWall.mOne g x y hy
  let S:=(16*dn-15*r)⁻¹;let W:=r+|HilbertWall.center g-diagS g 1|
  let w:=spectralZ x y-(diagS g 1:ℂ)
  have dnp:0<dn:=by unfold dn;positivity
  have hm:‖m‖≤dn⁻¹:=by
    have hh:=disk g (by simp [spectralZ,hy.ne']) (SpineGreen.operator_graph g x y hy (ket []))
    change ‖-(SpineGreen.operator g x y hy (ket []) [])‖≤dn⁻¹
    rw [norm_neg,←one_div]
    apply (le_div_iff₀ dnp).mpr;simpa [mul_comm] using hh.le
  have hv:‖v‖≤S:=by
    rw [show S=1/(16*dn-15*r) by simp [S]];apply (le_div_iff₀ spos).mpr
    simpa only [mul_comm] using HilbertWall.mOne_bound g x y r hy rad
  have hw:‖w‖≤W:=calc
    _=‖(spectralZ x y-(HilbertWall.center g:ℂ))+((HilbertWall.center g-diagS g 1:ℝ):ℂ)‖:=by dsimp [w];push_cast;ring_nf
    _≤‖spectralZ x y-(HilbertWall.center g:ℂ)‖+‖((HilbertWall.center g-diagS g 1:ℝ):ℂ)‖:=norm_add_le _ _
    _≤W:=by simpa [W,Real.norm_eq_abs] using add_le_add_right rad |HilbertWall.center g-diagS g 1|
  have z:=FullWallWord.band_majorant magn v m w (1/12:ℂ) (225/4:ℂ) (-u state) dn⁻¹ S W hv hm hw
    (actual_dressed g x y hy u hu)
  dsimp only [magn] at z;rw [norm_neg] at z
  have n12:‖(1/12:ℂ)‖=(1/12:ℝ):=by norm_num
  have n225:‖(225/4:ℂ)‖=(225/4:ℝ):=by norm_num
  rw [n12,n225] at z
  simpa only [densityBound,S,W,radiusFactor,div_eq_mul_inv] using z

theorem density_nonneg (g r:ℝ)(rr:0≤r)(spos:0<16*dn-15*r):0≤densityBound g r:=by
  have dnp:0<dn:=by unfold dn;positivity
  unfold densityBound radiusFactor;positivity

theorem subset_dominated(g r:ℝ)(rr:0<r)(spos:0<16*dn-15*r)(μ:Measure ℝ)
    [IsFiniteMeasure μ](law:WordLaw.StieltjesAt g state μ)(s:Set ℝ)
    (inside:∀x∈s,|x-HilbertWall.center g|<r):
    μ s≤(ENNReal.ofReal (densityBound g r) • (volume:Measure ℝ)) s:=by
  apply subset_dom μ (density_nonneg g r rr.le spos) s
  intro x hx
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr (inside x hx))] with y hy
  have est:‖spectralZ x y-(HilbertWall.center g:ℂ)‖≤|x-HilbertWall.center g|+y:=by
    rw [show spectralZ x y-(HilbertWall.center g:ℂ)=((x-HilbertWall.center g:ℝ):ℂ)+(y:ℂ)*Complex.I by
      simp [spectralZ];ring]
    simpa [norm_mul,Real.norm_eq_abs,abs_of_pos hy.1] using
      norm_add_le (((x-HilbertWall.center g:ℝ):ℂ)) ((y:ℂ)*Complex.I)
  obtain ⟨u,hu,po⟩:=law x y hy.1
  have bd:=dressed_bound g x y r hy.1 spos (est.trans (by linarith only [hy.2])) u hu
  change (∫t,poisson x y t ∂μ)≤_
  rw [←po];exact (Complex.im_le_norm _).trans bd

theorem measured_state (g r:ℝ)(rr:0<r)(spos:0<16*dn-15*r):
    ∃μ:ProbabilityMeasure ℝ, WordLaw.StieltjesAt g state μ ∧
      ∀s:Set ℝ,(∀x∈s,|x-HilbertWall.center g|<r)→
        (μ:Measure ℝ) s≤(ENNReal.ofReal (densityBound g r) • (volume:Measure ℝ)) s:=by
  obtain ⟨μ,law⟩:=WordLaw.exists_law g state
  exact ⟨μ,law,subset_dominated g r rr spos μ law⟩
#print axioms dressed_bound
#print axioms subset_dominated
#print axioms measured_state
end
end LQG.Canonical.ChangingSpinTree.WordCavity
