import LQG.Continuum.ParitySign
import LQG.Continuum.CheckerboardFlux
/-! Eventual positivity of the **undressed signed four-dimensional product**
on the high-weight configurations of every even-sided torus. For a fixed
fugacity away from balance, each near-negative plaquette carries the same
parity-dependent sign; their number is even by cubical charge closure.
No unproved positivity of individual microscopic faces is assumed. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue

def signedWeight {l:ℕ} (t:ℝ) (m:ℕ) (U:Config l):ℝ:=allWeight (asLinks U) t m
def signThreshold (t:ℝ):ℝ:=max (17/18) (goodCut t)
theorem threshold_lt_one {t:ℝ} (h:eta t≠0):signThreshold t<1:=max_lt (by norm_num) (good_lt_one h)

theorem defect_mono (l:ℕ) {a b:ℝ} (hab:a ≤ b):defect l a ⊆ defect l b:=by
  intro U h;obtain ⟨p,hp⟩:=mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨p,le_trans hp hab⟩

private theorem sign_power_pair (p:ℕ) (t:ℝ) (b:Bool):
    polarity (cornerValue p t b)=polarity (fluxSign p*eta t)^bitCount b:=by
  cases b <;> simp [polarity,cornerValue,bitCount]
private theorem parity_eq (p:ℕ) (t:ℝ):
    polarity (fluxSign p*eta t)=1 ∨ polarity (fluxSign p*eta t)= -1:=by
  unfold polarity;split <;> simp
theorem resolved_sign {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∃ q:ℝ,(q=1 ∨ q= -1) ∧ ∀g:SU2,goodCut t < |su2HalfTr g| →
       0 < q^bitCount (negative g)*physical t m g:=by
  obtain ⟨N,hN⟩:=eventually_atTop.1 (uniform_sign ht h0 0)
  obtain ⟨M,hM⟩:=eventually_atTop.1 (uniform_sign ht h0 1)
  apply eventually_atTop.2;refine ⟨2*max N M+2,?_⟩;intro m hm
  have hsplit:m=parityCut 0 (m/2) ∨ m=parityCut 1 (m/2):=by unfold parityCut;omega
  rcases hsplit with hh|hh
  · refine ⟨_,parity_eq 0 t,?_⟩;intro g hg
    have hv:=hN (m/2) (by omega) g hg
    rwa [sign_power_pair,←hh] at hv
  · refine ⟨_,parity_eq 1 t,?_⟩;intro g hg
    have hv:=hM (m/2) (by omega) g hg
    rwa [sign_power_pair,←hh] at hv

theorem positive_even_field {l m:ℕ} (he:2∣l+1) {t q:ℝ} (hq:q=1 ∨ q= -1)
    (hw:∀g:SU2,goodCut t < |su2HalfTr g| → 0 < q^bitCount (negative g)*physical t m g)
    {U:Config l} (hu:U∉defect l (signThreshold t)):0 < signedWeight t m U:=by
  classical
  have hclosed:U∉openSheet l:=fun h=>hu ((defect_mono l (le_max_left _ _)) (open_subset l h))
  let n:=fun p:FaceIdx l=>bitCount (negative (faceAt U p))
  have hn:Even (∑p:FaceIdx l,n p):=even_negative_faces he hclosed
  have hp (p:FaceIdx l):0 < q^(n p)*physical t m (faceAt U p):=by
    apply hw
    have he':signThreshold t < |su2HalfTr (faceAt U p)|:=lt_of_not_ge
       (fun h'=>hu (mem_iUnion.mpr ⟨p,h'⟩))
    exact (le_max_right _ _).trans_lt he'
  have hprod:=Finset.prod_pos (s:=Finset.univ) (fun p _=>hp p)
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at hprod
  have hone:q^(∑p:FaceIdx l,n p)=1:=by
    rcases hq with rfl|rfl
    · exact one_pow _
    · exact hn.neg_one_pow
  rw [hone,one_mul] at hprod
  exact hprod

theorem bulk_positive {t:ℝ} (ht:t∈band) (h0:eta t≠0):
    ∀ᶠ m:ℕ in atTop,∀ l:ℕ,2∣l+1→∀ U:Config l,U∉defect l (signThreshold t)→
    signedWeight t m U=absoluteWeight t m U:=by
  filter_upwards [resolved_sign ht h0] with m hm
  obtain ⟨q,hq,hs⟩:=hm
  intro l he U hu
  exact (abs_of_pos (positive_even_field he hq hs hu)).symm
#print axioms resolved_sign
#print axioms positive_even_field
#print axioms bulk_positive
end LQG.Continuum.Sheet
