import LQG.Kinematics.CubicTower
import LQG.Kinematics.CubicPlaquette
/-! Under the genuine 3D dyadic Haar projective measure, holonomies of a
specific sequence of geometric square loops shrinking to the origin almost
surely do not tend to the identity. The proof uses fresh transverse
edges plus a finite run probability, not an independence assumption. -/
noncomputable section
namespace LQG.Kinematics.Graph.Cubic
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open LQG.Kinematics.Graph.Infinite (edgeLaw)
def run (S : Set SU2) : ℕ → Set Config
  | 0 => Set.univ
  | k+1 => (coarse ⁻¹' run S k) ∩ (face ⁻¹' S)
theorem run_meas {S : Set SU2} (hs : MeasurableSet S) (k : ℕ) : MeasurableSet (run S k) := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact (ih.preimage coarse_haar.measurable).inter (hs.preimage face_law.measurable)

theorem run_prob {S : Set SU2} (hs : MeasurableSet S) (k : ℕ) : edgeLaw Edge (run S k) = (H S)^k := by
  induction k with
  | zero => simp [run]
  | succ n ih =>
    rw [run,face_fresh.measure_inter_preimage_eq_mul _ _ (run_meas hs n) hs,
      coarse_haar.measure_preimage (run_meas hs n).nullMeasurableSet,
      face_law.measure_preimage hs.nullMeasurableSet,ih,pow_succ]

/-- A typical draw cannot stay forever in a Haar-small measurable set of
face holonomies; this holds at arbitrarily fine physical scales. -/
theorem escapes {S : Set SU2} (hs : MeasurableSet S) (hp : H S < 1) :
    ∀ᵐ a ∂μ, ∃ᶠ n in atTop, face (a n) ∉ S := by
  let late (m : ℕ) := {a : History | ∀ n ≥ m, face (a n) ∈ S}
  have bounded (m k : ℕ) : μ (late m) ≤ (H S)^k := by
    calc
      _ ≤ μ ((fun a : History => a (m+k)) ⁻¹' run S k) := by
        apply measure_mono_ae
        filter_upwards [coherence] with a ha; intro h
        change a (m+k) ∈ run S k
        induction k with
        | zero => exact Set.mem_univ _
        | succ k ih =>
          change coarse (a (m+k+1)) ∈ run S k ∧ face (a (m+k+1)) ∈ S
          rw [← ha (m+k)]
          exact ⟨ih,h _ (by omega)⟩
      _ = (H S)^k := ((marginal (m+k)).measure_preimage (run_meas hs k).nullMeasurableSet).trans (run_prob hs k)
  have null (m : ℕ) : μ (late m) = 0 :=
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp) (bounded m)).antisymm bot_le
  have each (m : ℕ) : ∀ᵐ a ∂μ, a ∉ late m := by
    rw [ae_iff]; simpa only [not_not,Set.setOf_mem_eq] using null m
  filter_upwards [ae_all_iff.mpr each] with a ha
  intro ha'
  obtain ⟨m,hm⟩ := eventually_atTop.mp ha'
  exact ha m (fun n hn => not_not.mp (hm n hn))

def wilsonReal (g : SU2) := g.val.trace.re / 2
theorem entry_cont : Continuous wilsonReal := by
  exact (Complex.continuous_re.comp (continuous_subtypeVal (p := fun M : Matrix (Fin 2) (Fin 2) ℂ => M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)).matrix_trace).div_const 2
theorem wilson_gauge (g : Vertex → SU2) (a : Config) :
    wilsonReal (face (lattice.gauge g a)) = wilsonReal (face a) := by
  rw [face_gauge]; unfold wilsonReal
  change (Matrix.trace (((g (corners 0)).val * (face a).val) * ((g (corners 0))⁻¹).val)).re / 2 = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  have hi := congrArg Subtype.val (inv_mul_cancel (g (corners 0)))
  change ((g (corners 0))⁻¹).val * (g (corners 0)).val = 1 at hi
  rw [hi,Matrix.one_mul]
def opposite := {g : SU2 | wilsonReal g < 0}
theorem opposite_open : IsOpen opposite := isOpen_lt entry_cont continuous_const
theorem opposite_pos : 0 < H opposite := by
  apply opposite_open.measure_pos H
  refine ⟨Lightlike.SU2.negOne,?_⟩
  change (Lightlike.SU2.negOne : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2 < 0
  rw [Lightlike.SU2.negOne_coe]; norm_num [Matrix.trace_one]

/-- Even the sign of the fundamental real Wilson trace leaves an identity neighborhood
infinitely often. This is stronger than a failure in probability. -/
theorem rough_plaquettes :
    ∀ᵐ a ∂μ, ¬ Tendsto (fun n => face (a n)) atTop (𝓝 1) := by
  have hp : H oppositeᶜ < 1 := by
    simpa using prob_compl_lt_one_sub_of_lt_prob opposite_pos opposite_open.measurableSet
  filter_upwards [escapes opposite_open.measurableSet.compl hp] with a ha
  intro h
  have neigh : {g : SU2 | 0 < wilsonReal g} ∈ 𝓝 1 := by
    apply (isOpen_lt continuous_const entry_cont).mem_nhds
    change 0 < (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2
    norm_num [Matrix.trace_one]
  apply ha
  filter_upwards [h neigh] with n hn
  exact fun q => (not_lt_of_ge (show 0 < wilsonReal (face (a n)) from hn).le) (not_not.mp q)

#print axioms run_prob
#print axioms escapes
#print axioms rough_plaquettes
end LQG.Kinematics.Graph.Cubic
