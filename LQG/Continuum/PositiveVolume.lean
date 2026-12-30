import LQG.Continuum.VacuumBox
import LQG.Continuum.SmallHaar
import Mathlib.MeasureTheory.Integral.Pi
/-! Positive normalization for the absolute Han zero-boost face ensemble
on every fixed finite four-torus. It is obtained by integrating a genuine
product-Haar neighborhood, not by treating plaquettes as independent.
The (nonoptimal) polynomial lower bound suffices to normalize exponential
off-center estimates. This is not a bound for the signed partition sum. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Angular CenterResidue
abbrev EdgeIdx (l:ℕ):=Lattice l × Dir
abbrev FaceIdx (l:ℕ):=Lattice l × Fin 6
abbrev Config (l:ℕ):=EdgeIdx l→SU2
def asLinks {l:ℕ} (U:Config l):Assignment l:=fun x i=>U (x,i)
abbrev linkLaw (l:ℕ):Measure (Config l):=Measure.pi (fun _:EdgeIdx l=>H)
def absoluteWeight {l:ℕ} (t:ℝ) (m:ℕ) (U:Config l):ℝ:=|allWeight (asLinks U) t m|
def totalMass (l:ℕ) (t:ℝ) (m:ℕ):ℝ:=∫ U,absoluteWeight t m U ∂linkLaw l
def linearRadius (m:ℕ):ℝ:=(1/(4*Real.pi))/((m:ℝ)+1)
def haarCoeff:ℝ:=(1/(4*Real.pi))^3/(6*Real.pi^3)
def massFloor (l m:ℕ):ℝ:=(1/2:ℝ)^Fintype.card (FaceIdx l)*
      (haarCoeff/((m:ℝ)+1)^3)^Fintype.card (EdgeIdx l)
def boxProduct {l:ℕ} (r:ℝ) (U:Config l):ℝ:=∏ e:EdgeIdx l,probe r (U e)

theorem radius_bounds (m:ℕ):0 < linearRadius m ∧ linearRadius m ≤ 1 ∧ linearRadius m ≤ cutoffRadius m:=by
  have ha:1 ≤ (m:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hc:1 ≤ 4*Real.pi:=by linarith [pi_gt_three]
  have hs:0<sqrt ((m:ℝ)+1):=by positivity
  have hsr:=Real.sqrt_le_self_iff.mpr (Or.inr ha)
  unfold linearRadius cutoffRadius
  refine ⟨by positivity,?_ ,?_⟩
  · apply (div_le_one (by positivity)).2;exact ((div_le_one (by positivity : (0:ℝ)<4*Real.pi)).mpr hc).trans ha
  · rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hsr (by positivity)

theorem probe_positive {r:ℝ} (hr:0<r) (g:SU2) (h:0 < probe r g) : angle g < r:=by
  have hh:0 < max 0 (1-angle g/r):=h
  rcases (lt_max_iff.mp hh) with he|he
  · exact False.elim (lt_irrefl _ he)
  · exact (div_lt_one hr).mp (by linarith)

theorem configuration_floor {l m:ℕ} {t:ℝ} (hm:1 ≤ m) (ht:t∈band) (U:Config l) :
    (1/2:ℝ)^Fintype.card (FaceIdx l) * boxProduct (linearRadius m) U ≤ absoluteWeight t m U:=by
  classical
  have hr:=radius_bounds m
  by_cases hz:∃ e:EdgeIdx l,probe (linearRadius m) (U e)=0
  · obtain ⟨e,he⟩:=hz
    have h0:boxProduct (linearRadius m) U=0:=Finset.prod_eq_zero (Finset.mem_univ e) he
    simp only [h0,mul_zero];exact abs_nonneg _
  have hall (e:EdgeIdx l):angle (U e) ≤ cutoffRadius m:=by
    have hn:probe (linearRadius m) (U e)≠0:=fun he=>hz ⟨e,he⟩
    exact (probe_positive hr.1 _ (lt_of_le_of_ne (probe_bounds hr.1 _).1 hn.symm)).le.trans hr.2.2
  have hp:boxProduct (linearRadius m) U ≤ 1:=
    Finset.prod_le_one₀ (fun _ _=>(probe_bounds hr.1 _).1) (fun _ _=>(probe_bounds hr.1 _).2)
  apply (mul_le_of_le_one_right (by positivity) hp).trans
  unfold absoluteWeight allWeight;rw [Finset.abs_prod]
  let val:=fun p:FaceIdx l=>|physical t m (evaluate (asLinks U) p.1 (planes p.2).1 (planes p.2).2)|
  have hprod:(∏ p:FaceIdx l, (1:ℝ)/2) ≤ ∏ p:FaceIdx l,val p:=by
    apply Finset.prod_le_prod₀ (fun _ _=>by norm_num)
    intro p _
    apply (near_trivial ht hm _ _ _ _ (hall _) (hall _) (hall _) (hall _)).trans (le_abs_self _)
  simpa [val] using hprod

theorem total_integrable (l:ℕ) (t:ℝ) (m:ℕ):Integrable (absoluteWeight (l:=l) t m) (linkLaw l):=by
  have hweight:Continuous (physical t m):=by
    have hh:Continuous (height (t^3/4) m):=by unfold height;fun_prop
    exact hh.comp continuous_su2HalfTr
  have hev (p:FaceIdx l):Continuous (fun U:Config l=>evaluate (asLinks U) p.1 (planes p.2).1 (planes p.2).2):=by
    unfold evaluate asLinks square;fun_prop
  have hc:Continuous (absoluteWeight (l:=l) t m):=
    (continuous_finsetProd _ (fun p _=>hweight.comp (hev p))).abs
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem absolute_partition_lower {l m:ℕ} {t:ℝ} (hm:1 ≤ m) (ht:t∈band) :
    massFloor l m ≤ totalMass l t m:=by
  classical
  let r:=linearRadius m
  have hr:=radius_bounds m
  have hb:=haar_box_lower hr.1 hr.2.1
  have he:(∫ U:Config l,boxProduct r U ∂linkLaw l)=(∫g:SU2,probe r g ∂H)^Fintype.card (EdgeIdx l):=
    integral_fintype_prod_eq_pow _
  have hbox:Continuous (boxProduct (l:=l) r):=continuous_finsetProd _ (fun e _=>(probe_cont r).comp (continuous_apply e))
  have hlo:=integral_mono ((hbox.const_mul ((1/2:ℝ)^Fintype.card (FaceIdx l))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (total_integrable l t m) (configuration_floor hm ht)
  rw [integral_const_mul,he] at hlo
  apply le_trans _ hlo
  unfold massFloor
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by unfold haarCoeff;positivity)
  apply le_trans _ hb
  apply le_of_eq;unfold haarCoeff linearRadius
  field_simp [Real.pi_ne_zero,show (m:ℝ)+1≠0 by positivity]
  <;> ring

theorem floor_pos (l m:ℕ):0 < massFloor l m:=by unfold massFloor haarCoeff;positivity

#print axioms configuration_floor
#print axioms absolute_partition_lower
end LQG.Continuum.Sheet
