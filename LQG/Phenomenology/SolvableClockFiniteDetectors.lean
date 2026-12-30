import LQG.Phenomenology.SolvableClockTransition

/-! # What a finite array of volume detectors actually sees at late clock times
Different initial eigenvolumes have different absolute rare-event rates, but
conditional on detection within the same finite nonempty window their late-time
histograms agree. Complex coherent input/output amplitudes have a rank-one
leading term; this concerns fixed finite windows, not a norm limit of U(s). -/
namespace LQG.Phenomenology.ClockReturn.Site
open Real Complex Filter Finset
open scoped Topology BigOperators ComplexConjugate
noncomputable section

def signal (W:Finset ℕ)(a:ℕ→ℂ):ℂ:=∑i∈W,a i*(threshold i:ℂ)
def readout (U W:Finset ℕ)(a b:ℕ→ℂ)(s:ℝ):ℂ:=∑i∈U,∑j∈W,conj (b j)*a i*transition i j s
def windowProb (i:ℕ)(W:Finset ℕ)(s:ℝ):ℝ:=∑j∈W,‖transition i j s‖^2
def windowWeight (W:Finset ℕ):ℝ:=∑j∈W,(threshold j)^2

theorem finite_matrix_tail (U W:Finset ℕ)(a b:ℕ→ℂ):
    Tendsto (fun s:ℝ=>(s:ℂ)^3*readout U W a b s) atTop
      (𝓝 ((-16*I/(π:ℂ))*signal U a*conj (signal W b))):=by
  let C:=(-16*I/(π:ℂ))
  have h:=tendsto_finsetSum U (fun i _=>tendsto_finsetSum W (fun j _=>
    (mode_tail i j).const_mul (conj (b j)*a i)))
  have he: (∑i∈U,∑j∈W,conj (b j)*a i*((strength i j:ℂ)*C))=C*signal U a*conj (signal W b):=by
    unfold signal;rw [map_sum];simp only [map_mul,Complex.conj_ofReal]
    rw [mul_sum U _ C,sum_mul];apply sum_congr rfl;intro i _
    rw [mul_sum];apply sum_congr rfl;intro j _
    unfold strength;push_cast;ring
  rw [he] at h;apply h.congr';filter_upwards [] with s
  unfold readout;rw [mul_sum];apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intro j _;ring

theorem collecting_volume_window (i:ℕ)(W:Finset ℕ):
    Tendsto (fun s:ℝ=>s^6*windowProb i W s) atTop (𝓝 (256/π^2*threshold i^2*windowWeight W)):=by
  have h:=tendsto_finsetSum W (fun j _=>mode_probability i j)
  have he:(∑j∈W,rate i j)=256/π^2*threshold i^2*windowWeight W:=by
    unfold windowWeight;rw [mul_sum];apply sum_congr rfl;intro j _
    unfold rate strength;ring
  rw [he] at h;apply h.congr';filter_upwards [] with s
  unfold windowProb;rw [mul_sum]

theorem detector_shape {W:Finset ℕ}{j:ℕ}(hj:j∈W)(i:ℕ):
    Tendsto (fun s:ℝ=>‖transition i j s‖^2/windowProb i W s) atTop
        (𝓝 (threshold j^2/windowWeight W)):=by
  have hW:0<windowWeight W:=sum_pos' (fun a _=>sq_nonneg _) ⟨j,hj,sq_pos_of_pos (threshold_positive j)⟩
  have hc:0<256/π^2*threshold i^2:=by positivity [threshold_positive i,pi_pos]
  have h:=(mode_probability i j).div (collecting_volume_window i W) (mul_pos hc hW).ne'
  have he:rate i j/(256/π^2*threshold i^2*windowWeight W)=threshold j^2/windowWeight W:=by
    unfold rate strength;field_simp [pi_ne_zero,(threshold_positive i).ne',hW.ne']
  rw [he] at h;apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Pi.div_apply];exact mul_div_mul_left _ _ (pow_ne_zero _ hs.ne')

end
end LQG.Phenomenology.ClockReturn.Site
#print axioms LQG.Phenomenology.ClockReturn.Site.finite_matrix_tail
#print axioms LQG.Phenomenology.ClockReturn.Site.detector_shape
