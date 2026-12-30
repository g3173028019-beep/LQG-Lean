import LQG.Continuum.PositiveVolume
import Mathlib.Analysis.SpecificLimits.Normed
/-! An integrated statement for all plaquettes of a finite four-dimensional
lattice, with no assumption that plaquette holonomies are independent.
For the **absolute value** of the zero-boost microscopic density normalized
by its positive Haar partition mass, any off-center defect costs an
exponential in the cutoff, times a fixed-volume polynomial. -/
noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology BigOperators
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph MatrixClass Angular CenterResidue

def faceAt {l:ℕ} (U:Config l) (p:FaceIdx l):SU2:=
  evaluate (asLinks U) p.1 (planes p.2).1 (planes p.2).2
def defect (l:ℕ) (a:ℝ):Set (Config l) :=
  ⋃ p:FaceIdx l,{U:Config l| |su2HalfTr (faceAt U p)| ≤ a}
def restrictedMass (l:ℕ) (a t:ℝ) (m:ℕ):ℝ:=
  ∫ U,(defect l a).indicator (absoluteWeight t m) U ∂linkLaw l
def defectFraction (l:ℕ) (a t:ℝ) (m:ℕ):ℝ:=restrictedMass l a t m/totalMass l t m
def decay (a:ℝ):ℝ:=max a rate
def normCoeff (l:ℕ):ℝ:=(1/2:ℝ)^Fintype.card (FaceIdx l)*haarCoeff^Fintype.card (EdgeIdx l)
def degree (l:ℕ):ℕ:=3*Fintype.card (EdgeIdx l)
def errCoeff (l:ℕ):ℝ:=momentBound/normCoeff l*2^degree l

theorem measurable_defect (l:ℕ) (a:ℝ):MeasurableSet (defect l a):=by
  apply MeasurableSet.iUnion;intro p
  have hv:Continuous (fun U:Config l=>faceAt U p):=by
    unfold faceAt evaluate asLinks LQG.Continuum.Cube.square;fun_prop
  exact (isClosed_le (continuous_su2HalfTr.comp hv).abs continuous_const).measurableSet

theorem rate_guard {a:ℝ} (ha:a<1):0<decay a ∧ decay a<1:=by
  have hr:0<rate ∧ rate<1:=by norm_num [rate,tilt]
  exact ⟨hr.1.trans_le (le_max_right _ _),max_lt ha hr.2⟩

theorem single_defect {a t:ℝ} (ht:t∈band) {m:ℕ} (hm:1 ≤ m) {g:SU2} (hg:|su2HalfTr g| ≤ a):
    |physical t m g| ≤ momentBound*decay a^m:=by
  obtain ⟨h,u,-,-,rfl⟩:=exists_conj_torusExp_Icc g
  rw [su2HalfTr_conj,su2HalfTr_torusExp] at hg
  unfold physical;rw [su2HalfTr_conj,su2HalfTr_torusExp]
  apply (global_envelope hm ht false u).trans
  apply mul_le_mul_of_nonneg_left _ momentBound_nonneg
  apply pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _))
  exact max_le_max_right rate hg

theorem bad_configuration {l m:ℕ} {a t:ℝ} (hm:1 ≤ m) (ht:t∈band) {U:Config l} (h:U∈defect l a):
    absoluteWeight t m U ≤ momentBound*decay a^m:=by
  classical
  obtain ⟨p,hp⟩:=mem_iUnion.mp h
  change |∏ q:FaceIdx l,physical t m (faceAt U q)| ≤ _
  rw [Finset.abs_prod,←Finset.mul_prod_erase Finset.univ (fun q=>|physical t m (faceAt U q)|) (Finset.mem_univ p)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun _ _=>bounded_face ht hm _))).trans
  exact single_defect ht hm hp

theorem restricted_upper {l m:ℕ} {a t:ℝ} (hm:1 ≤ m) (ha:a<1) (ht:t∈band):
    0 ≤ restrictedMass l a t m ∧ restrictedMass l a t m ≤ momentBound*decay a^m:=by
  have hdec:0 ≤ momentBound*decay a^m:=mul_nonneg momentBound_nonneg (pow_nonneg (rate_guard ha).1.le _)
  have hb:=measurable_defect l a
  constructor
  · exact integral_nonneg (fun U=>(indicator_nonneg fun _ _=>abs_nonneg _) U)
  · have hcomp (U:Config l):(defect l a).indicator (absoluteWeight t m) U ≤ momentBound*decay a^m:=by
      by_cases hu:U∈defect l a
      · rw [indicator_of_mem hu];exact bad_configuration hm ht hu
      · simpa [indicator_of_notMem hu] using hdec
    have he:=integral_mono ((total_integrable l t m).indicator hb)
      (integrable_const (μ:=linkLaw l) (momentBound*decay a^m)) hcomp
    simpa [restrictedMass] using he

theorem floor_formula (l m:ℕ):massFloor l m=normCoeff l/((m:ℝ)+1)^degree l:=by
  unfold massFloor normCoeff degree
  simp only [div_pow,←pow_mul,mul_div_assoc]

theorem normalized_defect_bound {a t:ℝ} (ha:a<1) (ht:t∈band) (l:ℕ) {m:ℕ} (hm:1 ≤ m):
    0 ≤ defectFraction l a t m ∧ defectFraction l a t m ≤ errCoeff l*(m:ℝ)^degree l*decay a^m:=by
  have hz:=absolute_partition_lower (l:=l) hm ht
  have hp:=floor_pos l m
  have hn:=restricted_upper (l:=l) hm ha ht
  have hc:0<normCoeff l:=by unfold normCoeff haarCoeff;positivity
  refine ⟨div_nonneg hn.1 (hp.le.trans hz),?_⟩
  unfold defectFraction
  apply (div_le_div₀ (hn.1.trans hn.2) hn.2 hp hz).trans
  rw [floor_formula,div_div_eq_mul_div]
  have hcast:(1:ℝ) ≤ m:=by exact_mod_cast hm
  have hshift:((m:ℝ)+1)^degree l ≤ (2*(m:ℝ))^degree l:=pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hshift (hn.1.trans hn.2)) hc.le).trans_eq
  rw [mul_pow];unfold errCoeff;ring

theorem finite_lattice_concentration {a t:ℝ} (ha:a<1) (ht:t∈band) (l:ℕ):
    Tendsto (defectFraction l a t) atTop (𝓝 0):=by
  have hr:=rate_guard ha
  have hc: Tendsto (fun m:ℕ=>errCoeff l*(m:ℝ)^degree l*decay a^m) atTop (𝓝 0):=by
    simpa [mul_assoc] using (tendsto_pow_const_mul_const_pow_of_lt_one (degree l) hr.1.le hr.2).const_mul (errCoeff l)
  exact squeeze_zero' ((eventually_ge_atTop (1:ℕ)).mono fun _ hm=>(normalized_defect_bound ha ht l hm).1)
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hm=>(normalized_defect_bound ha ht l hm).2) hc
#print axioms restricted_upper
#print axioms normalized_defect_bound
#print axioms finite_lattice_concentration
end LQG.Continuum.Sheet
