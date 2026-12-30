import LQG.Continuum.HanEvenSignPatch
import LQG.Continuum.HanSignedProbabilityLoss
/-! Exponential removal of the original sign problem on every fixed
even-sided four-dimensional torus, without fixing either area parity,
after integrating the seven noncompact frames of every site. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue
theorem even_exponential_sign {l:ℕ}(he:2∣l+1){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 ∃B r:ℝ,0≤ B ∧ 0<r ∧ r<1 ∧ ∀ᶠm:ℕ in atTop,0≤1-meanSign (step (l+1)) t g m ∧ 1-meanSign (step (l+1)) t g m≤B*r^m:=by
  let δ:Axis→NBox l:=CubeStar.step (l+1)
  obtain ⟨U,op,inc,pos⟩:=even_physical_open he ht nt g
  have dis:Disjoint Uᶜ (compactCenters δ):=Set.disjoint_left.mpr (fun _ a b=>a (inc b))
  obtain ⟨B,r,b,rp,r1,H⟩:=outside_centers ht δ g op.isClosed_compl dis
  refine ⟨2*B,r,by positivity,rp,r1,?_⟩
  filter_upwards [pos,eventually_ge_atTop (1:ℕ)] with m good hm;rw [signed_deficit ht δ g hm]
  have miss:minusRegion δ t g m⊆Uᶜ:=fun x hx hu=>hx.not_ge (good x hu).le
  have lo:0≤ absProbability δ t g m (minusRegion δ t g m):=div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hi:=(subset_probability ht δ g hm miss).trans (H m hm)
  constructor <;>linarith
theorem signed_vacuum_eventually_positive {l:ℕ}(he:2∣l+1){t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ):
 Tendsto (fun m=>meanSign (step (l+1)) t g m) atTop (𝓝 1) ∧
 ∀ᶠm:ℕ in atTop,0<∫X,(fullModel (step (l+1)) (3*m+1) (t^3/4) g X).re ∂siteMeasure (NBox l):=by
  obtain ⟨B,r,_,rp,r1,H⟩:=even_exponential_sign he ht nt g
  have q:Tendsto (fun m:ℕ=>B*r^m) atTop (𝓝 0):=by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rp.le r1).const_mul B
  have C:=squeeze_zero' (H.mono fun _ h=>h.1) (H.mono fun _ h=>h.2) q
  have S:Tendsto (fun m=>meanSign (step (l+1)) t g m) atTop (𝓝 1):=by simpa using C.const_sub 1
  refine ⟨S,?_⟩
  filter_upwards [S.eventually_const_lt (by norm_num:(0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with m p hm
  exact (div_pos_iff_of_pos_right (absMass_real_pos ht _ g hm)).mp p
#print axioms even_exponential_sign
#print axioms signed_vacuum_eventually_positive
end LQG.Continuum.Pocket
