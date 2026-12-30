import LQG.Kinematics.CubicRoughHolonomy
import LQG.Canonical.WilsonAreaCurvature

/-! On the *same* dyadic cubic projective family, locally continuous
classical edge transport and typical projective Haar data are disjoint,
even after arbitrary vertex gauge, as witnessed by actual Wilson traces.
No extrapolation from this computed cubic marginal to a construction of the
full AL projective space is needed for the result. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph MeasureTheory Filter Topology
namespace CubicComparison
open LQG.Kinematics.Graph.Cubic
noncomputable section

abbrev Transport := Coord → (V3 × ℝ) → SU2
def NearIdentity (T : Transport) : Prop :=
  ∀ a, ContinuousAt (T a) (0,0) ∧ T a (0,0)=1

def sample (T : Transport) (n : ℕ) (e : Edge) : SU2 := T e.1 (physical n e.2, (2:ℝ)⁻¹^n)

theorem small_link (T : Transport) (hT : NearIdentity T) (e : Edge) :
    Tendsto (fun n=>sample T n e) atTop (𝓝 1) := by
  have h : Tendsto (fun n:ℕ =>(2:ℝ)⁻¹^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [sample,Function.comp_def,(hT e.1).2] using
    (hT e.1).1.tendsto.comp ((physically_shrinking e.2).prodMk_nhds h)

theorem small_face (T : Transport) (hT : NearIdentity T) :
    Tendsto (fun n=>Cubic.face (sample T n)) atTop (𝓝 1) := by
  have h (i : Fin 4) := small_link T hT (side i)
  simpa [Cubic.face,Infinite.ordered,Infinite.orient,reversed] using
    (h 0).mul ((h 1).mul ((h 2).inv.mul (h 3).inv))

/-- One projective Haar event of full measure rules out *all* locally
continuous candidates, even if only eventual equality of face Wilson
traces, rather than equality of link matrices, is requested. -/
theorem almost_no_continuous_trace_extension :
    ∀ᵐ a ∂Cubic.μ, ∀ (T : Transport), NearIdentity T →
      ¬(∀ᶠ n in atTop, wilsonReal (Cubic.face (a n))=wilsonReal (Cubic.face (sample T n))) := by
  have hp : H oppositeᶜ < 1 := by
    simpa using prob_compl_lt_one_sub_of_lt_prob opposite_pos opposite_open.measurableSet
  filter_upwards [escapes opposite_open.measurableSet.compl hp] with a ha
  intro T hT hm
  have near : {g : SU2 | 0 < wilsonReal g} ∈ 𝓝 1 := by
    apply (isOpen_lt continuous_const entry_cont).mem_nhds
    change 0 < (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re/2
    norm_num [Matrix.trace_one]
  have positive := (small_face T hT) near
  apply ha
  filter_upwards [hm,positive] with n he hpos
  intro hn
  have hneg : wilsonReal (Cubic.face (a n)) < 0 := not_not.mp hn
  rw [he] at hneg; exact (not_lt_of_gt hpos) hneg

theorem almost_no_gauge_extension :
    ∀ᵐ a ∂Cubic.μ, ¬∃ (T : Transport) (g : ℕ → Vertex → SU2), NearIdentity T ∧
      ∀ᶠ n in atTop, a n = lattice.gauge (g n) (sample T n) := by
  filter_upwards [almost_no_continuous_trace_extension] with a ha
  rintro ⟨T,g,hT,hg⟩
  apply ha T hT
  filter_upwards [hg] with n h
  rw [h,Cubic.wilson_gauge]

#print axioms small_face
#print axioms almost_no_gauge_extension
end
end CubicComparison
end LQG.Canonical.Plaquette
