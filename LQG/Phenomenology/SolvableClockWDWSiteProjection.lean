import LQG.Phenomenology.SolvableClockWDWSharpDetector

/-! # Probability control uniform over moving sets of physical volume eigenstates
The same contraction holds for their infinite complements. It allows a
norm limit of actual states without assuming the limiting spectral
representative is absolutely integrable in the unweighted frequency. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Spectral LQG.Phenomenology.QuantumDensity Real Set
noncomputable section

def siteTape(s:ℝ)(g:Spe):Hilb:=(physicalBasis concrete_complete).repr (twist s g)
def binNodes (τ a b:ℝ):Finset ℕ:=Finset.Ico (atCell (a+τ)+1) (atCell (b+τ)+1)
def keepSites(S:Set ℕ)(v:Hilb):Hilb:=⟨S.indicator v,(lp.memℓp v).mono' (fun k=>by
  by_cases hk:k∈S <;> simp [hk])⟩
theorem keep_at(S:Set ℕ)(v:Hilb)(k:ℕ):keepSites S v k=S.indicator v k:=rfl
theorem keep_norm (S:Set ℕ)(v:Hilb):‖keepSites S v‖≤‖v‖:=
  lp.norm_mono (by norm_num) (fun k=>by by_cases hk:k∈S <;> simp [keep_at,hk])

theorem tape_norm(s:ℝ)(g:Spe):‖siteTape s g‖=‖g‖:=by unfold siteTape;simp
theorem tape_sub(s:ℝ)(g h:Spe):siteTape s (g-h)=siteTape s g-siteTape s h:=by unfold siteTape;simp
theorem keep_sub(S:Set ℕ)(v w:Hilb):keepSites S (v-w)=keepSites S v-keepSites S w:=by
  ext k;change S.indicator (v-w:Hilb) k=S.indicator v k-S.indicator w k
  by_cases hk:k∈S <;> simp [hk]

theorem keep_lipschitz (S:Set ℕ)(s:ℝ)(g h:Spe):
    |‖keepSites S (siteTape s g)‖-‖keepSites S (siteTape s h)‖|≤‖g-h‖:=by
  calc _≤‖keepSites S (siteTape s g)-keepSites S (siteTape s h)‖:=abs_norm_sub_norm_le _ _
       _≤‖g-h‖:=by rw [←keep_sub,←tape_sub,←tape_norm s (g-h)];exact keep_norm _ _

theorem pythagoras(S:Set ℕ)(v:Hilb):‖keepSites S v‖^2+‖keepSites Sᶜ v‖^2=‖v‖^2:=by
  simp only [hilb_norm];rw [←(hilb_summable _).tsum_add (hilb_summable _)]
  apply tsum_congr;intro k;by_cases hk:k∈S <;> simp [keep_at,hk,mag_zero]

theorem finite_sites (J:Finset ℕ)(v:Hilb):‖keepSites (J:Set ℕ) v‖^2=∑n∈J,‖v n‖^2:=by
  rw [hilb_norm,tsum_eq_sum (s:=J) (fun n hn=>by simp [keep_at,hn,mag_zero])]
  exact Finset.sum_congr rfl (fun n hn=>by simp [keep_at,hn,mag_norm])

theorem east_weight {f:ℝ→ℂ}(P:ResolvedInput f)(s τ a b:ℝ):
    ‖keepSites ((binNodes τ a b:Set ℕ)ᶜ) (siteTape s (P.physical.toLp f))‖^2=
    ‖P.physical.toLp f‖^2-sharpDetector f s τ a b:=by
  have H:=pythagoras (binNodes τ a b:Set ℕ) (siteTape s (P.physical.toLp f))
  rw [finite_sites,tape_norm] at H
  simp only [siteTape,coordinate_of_evolved_packet] at H
  change _=‖P.physical.toLp f‖^2-∑n∈binNodes τ a b,‖latticePair f s n‖^2
  unfold siteTape;linarith only [H]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.east_weight
#print axioms LQG.Phenomenology.ClockReturn.WDW.keep_lipschitz
