import LQG.Continuum.HanNormalizedConcentration
/-! A finite cover by local trace-loss events has exponential cost on the
coupled, normalized absolute ensemble. This is a union bound, not a
factorization of adjacent plaquettes. -/
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace LQG.Continuum.Pocket
open CubeStar HanPolar CenterResidue
variable {V:Type*}[Fintype V][AddCommGroup V]
variable {ι:Type*}[Fintype ι]
theorem union_probability {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1 ≤ m)
 (F:ι→Set (CubeStar.Field V)):absProbability δ t g m (⋃i,F i) ≤ ∑i,absProbability δ t g m (F i):=by
  classical
  have b:tailMass δ t g m (⋃i,F i) ≤ ∑i,tailMass δ t g m (F i):=by
    simpa only [tailMass,tsum_fintype] using (lintegral_iUnion_le (μ:=siteMeasure V) F (fun X=>‖fullModel δ (3*m+1) (t^3/4) g X‖ₑ))
  have f:∀i∈(Finset.univ:Finset ι),tailMass δ t g m (F i)≠∞:=fun i _=>(restricted_finite ht δ g hm (F i)).ne
  have R:=ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr f) b
  rw [ENNReal.toReal_sum f] at R
  unfold absProbability;rw [←Finset.sum_div];exact div_le_div_of_nonneg_right R ENNReal.toReal_nonneg
theorem finite_geometric_cover [Nonempty ι] {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){E:Set (CubeStar.Field V)}(F:ι→Set (CubeStar.Field V))
 (sub:E⊆⋃i,F i)(lb:∀i,∃ B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m (F i) ≤ B*r^m):
 ∃B r:ℝ,0 ≤ B ∧ 0<r ∧ r<1 ∧ ∀m:ℕ,1 ≤ m→absProbability δ t g m E ≤ B*r^m:=by
  classical
  choose B r B0 rp r1 cost using lb
  let R:=univ.sup' (univ_nonempty: (univ:Finset ι).Nonempty) r
  have Rb(i:ι):r i ≤ R:=Finset.le_sup' (s:=univ) r (mem_univ i)
  obtain ⟨i⟩:Nonempty ι:=inferInstance
  refine ⟨∑i,B i,R,Finset.sum_nonneg (fun j _=>B0 j),(rp i).trans_le (Rb i),(Finset.sup'_lt_iff univ_nonempty).mpr (fun j _=>r1 j),?_⟩
  intro m hm
  apply (subset_probability ht δ g hm sub).trans
  apply (union_probability ht δ g hm F).trans
  rw [Finset.sum_mul];apply Finset.sum_le_sum;intro j _
  exact (cost j m hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp j).le (Rb j) m) (B0 j))
#print axioms union_probability
#print axioms finite_geometric_cover
end LQG.Continuum.Pocket
