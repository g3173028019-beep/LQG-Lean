import LQG.Continuum.TorusFlux
import LQG.Continuum.ParityHaar
/-! Four-dimensional, unintegrated bare Han weights on the explicit
non-exact center sheet. No dressing or statistical independence of links.
This is a configuration-to-configuration weight ratio, not a ratio of
partition functions or a confinement/Wilson-loop expectation theorem.
Han 2612.40411v1 §IV Eqs. (6), (10), (11). -/
noncomputable section
open Real Filter
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue HanFace

def localWeight {l:ℕ} (F:SU2→ℝ) (x:Lattice l) :=
  F (plaquette x 0 1)*F (plaquette x 0 2)*F (plaquette x 0 3)*
  F (plaquette x 1 2)*F (plaquette x 1 3)*F (plaquette x 2 3)

def weight (l:ℕ) (F:SU2→ℝ) :=
  ∏ z:Cycle l,∏ w:Cycle l,∏ x:Cycle l,∏ y:Cycle l,localWeight F (site x y z w)

def area (l:ℕ):ℕ := (l+1)^2

theorem site_weight {l:ℕ} {F:SU2→ℝ} (h:F 1=1) (x y z w:Cycle l) :
    localWeight F (site x y z w) = if x=0 ∧ y=0 then F Lightlike.SU2.negOne else 1 :=by
  unfold localWeight
  rw [other_plane _ (by decide : (0:Dir)<2) (by decide),
      other_plane _ (by decide : (0:Dir)<3) (by decide),
      other_plane _ (by decide : (1:Dir)<2) (by decide),
      other_plane _ (by decide : (1:Dir)<3) (by decide),
      other_plane _ (by decide : (2:Dir)<3) (by decide),seam_plaquette]
  by_cases hx:x=0 <;> by_cases hy:y=0 <;> simp [site,h,hx,hy]

theorem sheet_weight (l:ℕ) {F:SU2→ℝ} (h:F 1=1) :
    weight l F=(F Lightlike.SU2.negOne)^area l :=by
  classical
  have hh (z w:Cycle l): (∏ x:Cycle l,∏ y:Cycle l,localWeight F (site x y z w))=F Lightlike.SU2.negOne:=by
    simp_rw [site_weight h]
    simp [ite_and]
  unfold weight
  simp only [hh,Finset.prod_const,Finset.card_univ,ZMod.card,area,←pow_mul,pow_two]

def physical (t:ℝ) (m:ℕ) (g:SU2):ℝ := height (t^3/4) m (su2HalfTr g)
theorem normalized {t:ℝ} (ht:t∈band) {m:ℕ} (hm:1 ≤ m) : physical t m 1=1 :=by
  have hp:=positive_partition (band_switch ht).1 (A:=3*m+1) (by omega)
  simpa [physical,su2HalfTr,height,hp.ne']
theorem negative_value (t:ℝ) (m:ℕ) :
    physical t m Lightlike.SU2.negOne=height (t^3/4) m (-1) :=by
  simp [physical,su2HalfTr,Lightlike.SU2.negOne_coe]
theorem demod_modulus (t:ℝ) (m:ℕ) :
    |physical t m Lightlike.SU2.negOne|=|demod (t^3/4) m| :=by
  simp [negative_value,demod,height,abs_mul,abs_pow,abs_div]

theorem fixed_sheet_limit {t:ℝ} (ht:t∈band) (l:ℕ) :
    Tendsto (fun m:ℕ=>|weight l (physical t m)|) atTop (𝓝 (|eta t|^area l)) :=by
  apply ((physical_center_limit ht).abs.pow (area l)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [sheet_weight l (normalized ht hm),abs_pow,demod_modulus]

/-- The difference is an excess **action density of this one configuration**.
Without the nonzero hypothesis one cannot take an ordinary real logarithm. -/
theorem positive_cost {t:ℝ} (ht:t∈band) (h:eta t≠0) (l:ℕ) :
    0 < -log |eta t| ∧ Tendsto (fun m:ℕ=> -log |weight l (physical t m)|/(area l:ℝ))
      atTop (𝓝 (-log |eta t|)) :=by
  have hp:0 < |eta t| :=abs_pos.mpr h
  have hl:=((continuousAt_log (pow_pos hp (area l)).ne').tendsto.comp (fixed_sheet_limit ht l)).neg
  have ha:(area l:ℝ)≠0:=by unfold area;positivity
  refine ⟨neg_pos.mpr (log_neg hp (parity_weight_guard ht)),?_⟩
  have he:-((area l:ℝ)*log |eta t|)/(area l:ℝ) = -log |eta t| :=by field_simp [ha]
  simpa only [log_pow,he,Function.comp_def] using hl.div_const (area l:ℝ)

theorem balanced_bound {t:ℝ} (ht:t∈band) (h:eta t=0) :
    ∃ M:ℕ,∀ m≥M,∀ l:ℕ,|weight l (physical t m)|≤(20*envelope*rate^m)^area l :=by
  obtain ⟨M,hM⟩:=physical_exponential
  refine ⟨max M 1,?_⟩;intro m hm l
  rw [sheet_weight l (normalized ht (by omega)),abs_pow,demod_modulus]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa [h] using hM m (by omega) t ht

theorem growing_sheet_suppressed {t:ℝ} (ht:t∈band) :
    Tendsto (fun l:ℕ=>|eta t|^area l) atTop (𝓝 0) :=by
  apply (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (parity_weight_guard ht)).comp
  apply tendsto_atTop.2;intro a
  filter_upwards [eventually_ge_atTop a] with l hl
  unfold area;calc a ≤ l:=hl
                   _ ≤ (l+1)^2:=by nlinarith
#print axioms sheet_weight
#print axioms fixed_sheet_limit
#print axioms positive_cost
#print axioms balanced_bound
#print axioms growing_sheet_suppressed
end LQG.Continuum.Sheet
