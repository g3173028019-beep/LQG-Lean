import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/-! Probability laws for the positive, even anchor of a real transfer
spectrum. The coordinate is the transfer modulus divided by its edge
and raised to the whole anchoring period. The compactified value 0
represents levels escaping to infinite physical energy, not a new
zero-energy state. There is no assumption that the raw partition or
the number of accessible modes stays bounded. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology
namespace LQG.Continuum.ClockProbe
abbrev Interval := Set.Icc (0:ℝ) 1
structure Packet where
 d : ℕ
 x : Fin d → Interval
 edge : Fin d
 top : ((x edge:Interval):ℝ)=1

def total (S:Packet):ℝ:=∑i,(S.x i:ℝ)
theorem total_pos (S:Packet):0<total S:=by
 have B:((S.x S.edge:Interval):ℝ) ≤ total S:=
   single_le_sum (f:=fun i:Fin S.d=>(S.x i:ℝ)) (fun i _=>(S.x i).2.1) (mem_univ _)
 rw [S.top] at B;exact zero_lt_one.trans_le B
def prob (S:Packet)(i:Fin S.d):ℝ:=(S.x i:ℝ)/total S
theorem prob_nonneg (S:Packet)(i:Fin S.d):0 ≤ prob S i:=
 div_nonneg (S.x i).2.1 (total_pos S).le
theorem normalized (S:Packet):(∑i,prob S i)=1:=by
 simp only [prob,←Finset.sum_div,total];exact div_self (total_pos S).ne'
def discrete (S:Packet):PMF (Fin S.d):=
 PMF.ofFintype (fun i=>ENNReal.ofReal (prob S i)) (by
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>prob_nonneg S i),normalized,ENNReal.ofReal_one])
def law (S:Packet):ProbabilityMeasure Interval:=
 (discrete S).toMeasure.toProbabilityMeasure.map S.x
def profile (S:Packet)(u:ℝ):ℝ:=∑i,prob S i*(S.x i:ℝ)^u
theorem profile_integral (S:Packet){u:ℝ}(hu:0 ≤ u):
 profile S u = ∫ x:Interval,(x:ℝ)^u ∂(law S):=by
 classical
 change _=∫ x:Interval,(x:ℝ)^u ∂(Measure.map S.x (discrete S).toMeasure)
 have continuous:Continuous (fun x:Interval=>(x:ℝ)^u):=
   (Real.continuous_rpow_const hu).comp continuous_subtype_val
 rw [integral_map (measurable_of_finite S.x).aemeasurable continuous.aestronglyMeasurable,
     PMF.integral_eq_sum]
 simp only [discrete,PMF.ofFintype_apply,ENNReal.toReal_ofReal (prob_nonneg _ _),
            smul_eq_mul,profile]
theorem grid_profile (S:Packet)(q:ℕ):
 profile S q=(∑i,(S.x i:ℝ)^(q+1))/total S:=by
 rw [profile,Finset.sum_div]
 apply sum_congr rfl;intro i _
 rw [Real.rpow_natCast,pow_succ];unfold prob;ring

/-- One subsequence for every real positive time ratio, even when both
the number of states and the physical area index diverge. Time zero
gives 1. The right limit there can be smaller if the limiting law
charges 0; no tightness in uncompactified physical energy is inferred. -/
theorem common_subsequence (S:ℕ→Packet):
 ∃ν:ProbabilityMeasure Interval,∃φ:ℕ→ℕ,StrictMono φ ∧ ∀u:ℝ,0 ≤ u→
 Tendsto (fun n=>profile (S (φ n)) u) atTop (𝓝 (∫x:Interval,(x:ℝ)^u ∂ν)):=by
 obtain ⟨ν,φ,hφ,H⟩:=CompactSpace.tendsto_subseq (fun n=>law (S n))
 refine ⟨ν,φ,hφ,?_⟩;intro u hu
 simp_rw [profile_integral _ hu]
 exact ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
   ((Real.continuous_rpow_const hu).comp continuous_subtype_val) H
#print axioms common_subsequence
end LQG.Continuum.ClockProbe
