import LQG.Phenomenology.ThiemannRiggingShear
import LQG.Phenomenology.ThiemannRiggingLiftWindow
import LQG.Phenomenology.ThiemannQuantumPackets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Realizing arbitrary positive-frequency packets by actual kinematic states
In the (v,x)=(p+ω,ω) measured coordinates the y=p−ω strip of half-width
w has x-length w. For w=min(v,1/v) this gives a bounded map from *all*
positive-shell L² states, even without a first moment. Rectangular and
Abel lapse regulators both recover the full target pairing strongly;
no informal point evaluation of arbitrary kinematic L² representatives.
-/
namespace LQG.Phenomenology.ThiemannRigging.Lift
open Real Set Filter MeasureTheory
open Vertex LQG.Phenomenology.ThiemannQuantum
open scoped Topology
noncomputable section

def cap(v:ℝ):ℝ:=min v (1/v)
def admissibleLayer(w:ℝ→ℝ):Set (ℝ×ℝ):=
  {z|0<z.1 ∧ z.2∈Icc ((z.1-w z.1)/2) ((z.1+w z.1)/2)}
def data (f:ℝ→ℂ)(z:ℝ×ℝ):ℂ:=(admissibleLayer cap).indicator
  (fun p=>((√(2*p.1):ℝ):ℂ)*f p.1) (shear z)
def box (e v:ℝ):ℝ:=min (v^2/e) 1
def abel (e v:ℝ):ℝ:=(2/π)*arctan (min (v^2) 1/e)

theorem layer_meas {w:ℝ→ℝ}(W:Measurable w):MeasurableSet (admissibleLayer w):=by
  exact (measurable_fst measurableSet_Ioi).inter
    ((measurableSet_le ((measurable_fst.sub (W.comp measurable_fst)).div_const 2) measurable_snd).inter
     (measurableSet_le measurable_snd ((measurable_fst.add (W.comp measurable_fst)).div_const 2)))

/-- Actual two-dimensional positive integral. The plane has dω dp, not an
assumed dk rigging measure. Tonelli is legitimate before knowing finiteness. -/
theorem layer_tonelli {w:ℝ→ℝ}(W:Measurable w){h:ℝ→ℝ≥0∞}(H:Measurable h):
    (∫⁻z,((admissibleLayer w).indicator (fun z=>h z.1)) (shear z) ∂plane)=
    ∫⁻v in Ioi (0:ℝ),h v*ENNReal.ofReal (w v):=by
  let E:ℝ×ℝ→ℝ≥0∞:=(admissibleLayer w).indicator fun z=>h z.1
  have M:Measurable E:=(H.comp measurable_fst).indicator (layer_meas W)
  change (∫⁻z,E (shear z) ∂plane)=_
  rw [shear_preserves.lintegral_comp M,plane,lintegral_prod _ M.aemeasurable,
      ←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr;intro v
  by_cases k:0<v
  · let A:=Icc ((v-w v)/2) ((v+w v)/2)
    have J:∀x:ℝ,E (v,x)=A.indicator (fun _=>h v) x:=by
      intro x
      have m:(v,x)∈admissibleLayer w ↔ x∈A:=by simp [admissibleLayer,A,k]
      by_cases u:x∈A
      · exact (Set.indicator_of_mem (m.mpr u) _).trans (Set.indicator_of_mem u _).symm
      · exact (Set.indicator_of_notMem (fun h=>u (m.mp h)) _).trans
          (Set.indicator_of_notMem u _).symm
    simp_rw [J];rw [lintegral_indicator measurableSet_Icc,Set.indicator_of_mem k,
      setLIntegral_const,Real.volume_Icc]
    congr 2;ring
  · have J:∀x:ℝ,E (v,x)=0:=by intro x;simp [E,admissibleLayer,k]
    simp_rw [J];simp [k]

private theorem mass_pos {v:ℝ}(V:0<v):0<min (v^2) 1:=lt_min (sq_pos_of_pos V) zero_lt_one
private theorem box_bounds {e v:ℝ}(E:0<e):0≤box e v ∧ box e v≤1:=
  ⟨le_min (div_nonneg (sq_nonneg _) E.le) zero_le_one,min_le_right _ _⟩
private theorem abel_bounds {e v:ℝ}(E:0<e):0≤abel e v ∧ abel e v≤1:=by
  have Q:0≤min (v^2) 1/e:=div_nonneg (le_min (sq_nonneg _) zero_le_one) E.le
  have A:0≤arctan (min (v^2) 1/e):=arctan_nonneg.mpr Q
  have B:=arctan_lt_pi_div_two (min (v^2) 1/e)
  constructor
  · unfold abel;positivity
  · calc abel e v=(2*arctan (min (v^2) 1/e))/π:=by unfold abel;ring
         _≤1:=(div_le_iff₀ pi_pos).mpr (by linarith)

private theorem box_point {v:ℝ}(V:0<v):Tendsto (fun e=>box e v) (𝓝[>]0) (𝓝 1):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (sq_pos_of_pos V)).filter_mono
    nhdsWithin_le_nhds] with e E z
  exact (min_eq_right ((le_div_iff₀ E).mpr (by simpa using z.le))).symm

private theorem abel_point {v:ℝ}(V:0<v):Tendsto (fun e=>abel e v) (𝓝[>]0) (𝓝 1):=by
  let m:=min (v^2) 1
  have M:0<m:=mass_pos V
  have c:Continuous (fun e:ℝ=>(2/π)*(π/2-arctan (e/m))):=
    continuous_const.mul (continuous_const.sub (continuous_arctan.comp (continuous_id.div_const m)))
  have t:=c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))
  rw [ContinuousWithinAt] at t
  have f:(2/π)*(π/2-arctan (0/m))=1:=by simp;field_simp
  rw [f] at t
  apply t.congr';filter_upwards [self_mem_nhdsWithin] with e E
  unfold abel
  rw [show min (v^2) 1/e=(e/m)⁻¹ by simp [m],arctan_inv_of_pos (div_pos E M)]

private theorem recover {h:ℝ→ℂ}(H:Integrable h momMeasure)(w:ℝ→ℝ→ℝ)
    (M:∀e,Measurable (w e))(C:∀{e v},0<e→0≤w e v ∧ w e v≤1)
    (P:∀{v},0<v→Tendsto (fun e=>w e v) (𝓝[>]0) (𝓝 1)):
    Tendsto (fun e=>∫v,w e v • h v ∂momMeasure) (𝓝[>]0) (𝓝 (∫v,h v ∂momMeasure)):=by
  apply tendsto_integral_filter_of_dominated_convergence (fun v=>‖h v‖)
  · exact .of_forall fun e=>(M e).aestronglyMeasurable.smul H.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e pe
    exact .of_forall fun v=>by rw [norm_smul,Real.norm_of_nonneg (C pe).1]
                              exact mul_le_of_le_one_left (norm_nonneg _) (C pe).2
  · exact H.norm
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with v V
    simpa using (P V).smul (tendsto_const_nhds (x:=h v))

/-- In particular h=conj(f)g and h=conj(f)Uβg for any two L² physical
spectral packets. The box filter is exactly 1 above v≥√e when e≤1;
neither limit is convergence in operator norm on the whole space. -/
theorem both_regulators {h:ℝ→ℂ}(H:Integrable h momMeasure):
    Tendsto (fun e=>∫v,box e v • h v ∂momMeasure) (𝓝[>]0) (𝓝 (∫v,h v ∂momMeasure)) ∧
    Tendsto (fun e=>∫v,abel e v • h v ∂momMeasure) (𝓝[>]0) (𝓝 (∫v,h v ∂momMeasure)):=by
  exact ⟨recover H box (fun e=>by unfold box;fun_prop) (fun p=>box_bounds p) (fun p=>box_point p),
    recover H abel (fun e=>by unfold abel;fun_prop) (fun p=>abel_bounds p) (fun p=>abel_point p)⟩

end
end LQG.Phenomenology.ThiemannRigging.Lift
#print axioms LQG.Phenomenology.ThiemannRigging.Lift.layer_tonelli
#print axioms LQG.Phenomenology.ThiemannRigging.Lift.both_regulators
