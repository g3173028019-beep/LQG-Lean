import LQG.Phenomenology.SolvableClockLogMesh

/-! # A coarse large-volume threshold can discriminate the unfiltered physical tail
At a fixed scalar time, a detector that only asks whether the folded volume
label is N or larger sees probability asymptotic to 64 s²/(5π² log(4N)^5).
Only summation over actual lattice cells is used; no density of states fit. -/
namespace LQG.Phenomenology.ClockReturn.Front
open LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site Real Filter Set Finset
open scoped Topology
noncomputable section

def volumeProb(s:ℝ)(n:ℕ):ℝ:=‖transition 0 n s‖^2
def highVolume(s:ℝ)(n:ℕ):ℝ:=∑'k:ℕ,volumeProb s (k+n)
def tailCoeff(s:ℝ):ℝ:=64*s^2/(5*π^2)

theorem cell_prob (s:ℝ):Tendsto (fun n=>volumeProb s n/cell n) atTop (𝓝 (tailCoeff s)):=by
  have H:=(bare_volume_born_tail s).div mesh_mass (by norm_num)
  rw [show 64*s^2/π^2/5=tailCoeff s by unfold tailCoeff;ring] at H
  apply H.congr;intro n
  change count n*centerTime n^6*volumeProb s n/(count n*centerTime n^6*cell n)=_
  field_simp [(count_pos n).ne',(center_positive n).ne',(cell_positive n).ne']

theorem cell_sum(n:ℕ):HasSum (fun k=>cell (k+n)) (logSurvival n):=by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k=>(cell_positive (k+n)).le) _).mpr
  have H:=(tendsto_const_nhds (x:=logSurvival n)).sub (log_survival_zero.comp (tendsto_add_atTop_nat n))
  rw [sub_zero] at H;apply H.congr;intro m
  change logSurvival n-logSurvival (m+n)=∑k∈range m,cell (k+n)
  induction m with
  | zero=>simp
  | succ m ih=>
      rw [sum_range_succ,←ih,cell,show m.succ+n=m+n+1 by omega];ring

theorem threshold_probability (s:ℝ):Tendsto (fun n=>centerTime n^5*highVolume s n) atTop (𝓝 (tailCoeff s)):=by
  apply Metric.tendsto_atTop.mpr;intro ε he
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (cell_prob s) (ε/2) (by linarith)
  refine ⟨N,?_⟩;intro n hn
  have H(k:ℕ):(tailCoeff s-ε/2)*cell (k+n)≤volumeProb s (k+n) ∧ volumeProb s (k+n)≤(tailCoeff s+ε/2)*cell (k+n):=by
    have h:=hN (k+n) (by omega)
    rw [Real.dist_eq,abs_lt] at h
    have C:=cell_positive (k+n)
    constructor
    · apply (le_div_iff₀ C).mp;linarith [h.1]
    · apply (div_le_iff₀ C).mp;linarith [h.2]
  have hu:HasSum (fun k=>(tailCoeff s+ε/2)*cell (k+n)) ((tailCoeff s+ε/2)*logSurvival n):=(cell_sum n).mul_left _
  have hl:HasSum (fun k=>(tailCoeff s-ε/2)*cell (k+n)) ((tailCoeff s-ε/2)*logSurvival n):=(cell_sum n).mul_left _
  have hs:Summable (fun k=>volumeProb s (k+n)):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun k=>(H k).2) hu.summable
  have U:=hs.tsum_le_tsum (fun k=>(H k).2) hu.summable
  have L:=hl.summable.tsum_le_tsum (fun k=>(H k).1) hs
  rw [hu.tsum_eq] at U;rw [hl.tsum_eq] at L
  change highVolume s n≤(tailCoeff s+ε/2)*logSurvival n at U
  change (tailCoeff s-ε/2)*logSurvival n≤highVolume s n at L
  have C:0<centerTime n^5:=by positivity [center_positive n]
  change highVolume s n≤(tailCoeff s+ε/2)*(centerTime n^5)⁻¹ at U
  change (tailCoeff s-ε/2)*(centerTime n^5)⁻¹≤highVolume s n at L
  rw [←div_eq_mul_inv,le_div_iff₀ C] at U;rw [←div_eq_mul_inv,div_le_iff₀ C] at L
  rw [Real.dist_eq,abs_lt];constructor <;> linarith only [U,L,he]

end
end LQG.Phenomenology.ClockReturn.Front
#print axioms LQG.Phenomenology.ClockReturn.Front.threshold_probability
