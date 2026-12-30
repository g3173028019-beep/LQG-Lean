import LQG.Continuum.HanAlignedSignVacua
import LQG.Continuum.HanSignedVacuum
/-! The finite signed probability and the total variation weight are
not interchangeable in general. Here their precise difference is twice
the measured negative mass; a uniform exponentially small exceptional
set controls that difference at matched area parity away from η=0. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
def meanSign (δ:Axis→V)(t g:ℝ)(m:ℕ):ℝ:=
 (∫X,(fullModel δ (3*m+1) (t^3/4) g X).re ∂siteMeasure V)/(absMass δ t g m).toReal
def minusRegion (δ:Axis→V)(t g:ℝ)(m:ℕ):Set (CubeStar.Field V):=
 {X|(fullModel δ (3*m+1) (t^3/4) g X).re<0}
theorem absMass_real_pos {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):0<(absMass δ t g m).toReal:=by
  have h:0<absMass δ t g m:=by
    rw [absMass,microscopic_polar δ (3*m+1) (t^3/4) g (f:=fun z:ℂ=>‖z‖ₑ) measurable_enorm]
    exact actual_absolute_pos δ (by omega) (band_switch ht).1 g
  exact ENNReal.toReal_pos h.ne' (mass_finite ht δ g hm).ne
theorem signed_deficit {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m):
 1-meanSign δ t g m=2*absProbability δ t g m (minusRegion δ t g m):=by
  let F:=fullModel δ (3*m+1) (t^3/4) g
  let μ:=siteMeasure V
  let N:=minusRegion δ t g m
  have I:Integrable F μ:=full_L1 δ (by omega) (band_switch ht).1 g
  have c:Continuous F:=full_cont .. 
  have n:MeasurableSet N:=(isOpen_lt (Complex.continuous_re.comp c) continuous_const).measurableSet
  have fn(x):‖F x‖=|(F x).re|:=by
    rw [←show ((F x).re:ℂ)=F x from full_reality ..];simp
  have E:(fun x=>‖F x‖-(F x).re)=(fun x=>2*(N.indicator (fun x=>‖F x‖) x)):=by
    funext x;by_cases h:x∈N
    · rw [Set.indicator_of_mem h,fn,abs_of_neg (show (F x).re<0 from h)];ring
    · rw [Set.indicator_of_notMem h,fn,abs_of_nonneg (le_of_not_gt h)];ring
  have L:(∫x,‖F x‖ ∂μ)-(∫x,(F x).re ∂μ)=2*(∫x in N,‖F x‖ ∂μ):=by
    have ir:Integrable (fun x=>(F x).re) μ:=I.re
    rw [←integral_sub I.norm ir,E,integral_const_mul,integral_indicator n]
  have d:(absMass δ t g m).toReal=∫x,‖F x‖ ∂μ:=(integral_norm_eq_lintegral_eNorm I.aestronglyMeasurable).symm
  have q:(tailMass δ t g m N).toReal=∫x in N,‖F x‖ ∂μ:=(integral_norm_eq_lintegral_eNorm c.aestronglyMeasurable).symm
  have nz:(∫x,‖F x‖ ∂μ)≠0:=d ▸ (absMass_real_pos ht δ g hm).ne'
  change 1-(∫x,(F x).re ∂μ)/(absMass δ t g m).toReal=2*((tailMass δ t g m N).toReal/(absMass δ t g m).toReal)
  rw [d,q];field_simp;linarith
theorem aligned_exponential_sign {t:ℝ}(ht:t∈band)(nt:eta t≠0)(δ:Axis→V)(g:ℝ):
 ∃B r:ℝ,0≤ B ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,aligned t m→0≤1-meanSign δ t g m ∧ 1-meanSign δ t g m≤ B*r^m:=by
  obtain ⟨U,op,inc,pos⟩:=positive_center_neighbourhood ht nt δ g
  have dis:Disjoint Uᶜ (compactCenters δ):=Set.disjoint_left.mpr (fun _ a b=>a (inc b))
  obtain ⟨B,r,b,rp,r1,H⟩:=outside_centers ht δ g op.isClosed_compl dis
  refine ⟨2*B,r,by positivity,rp,r1,?_⟩
  filter_upwards [pos,eventually_ge_atTop (1:ℕ)] with m sign hm
  intro al;rw [signed_deficit ht δ g hm]
  have miss:minusRegion δ t g m⊆Uᶜ:=fun x hx hu=>hx.not_ge (sign al x hu).le
  have lo:0≤ absProbability δ t g m (minusRegion δ t g m):=div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hi:=(subset_probability ht δ g hm miss).trans (H m hm)
  constructor <;> linarith
#print axioms signed_deficit
#print axioms aligned_exponential_sign
end LQG.Continuum.Pocket
