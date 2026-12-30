import LQG.Geometry.HLLMetricDecoder
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique

/-! Actual parallel frame dynamics along a Gaussian material normal,
from the full metric-dependent four-dimensional Levi-Civita connection.
Gronwall is applied to the actual measured and reference frame ODEs. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open Set
noncomputable section

def ConnAlong (m mi : Point→Mat) (x : Point) (t : ℝ) : Mat :=
  fun i j => -christoffelField m mi (atTime t x) i 0 j
def frameAction (A : Mat) (v : Point) : Point :=
  fun i => sumR (fun j => A i j*v j)
def frameRHS (m mi : Point→Mat) (x : Point) (t : ℝ) (v : Point) : Point :=
  frameAction (ConnAlong m mi x t) v

def parallelFrame (m mi : Point→Mat) (x : Point) (T : ℝ) (v : ℝ→Point) : Prop :=
  ContinuousOn v (Icc 0 T) ∧ ∀ t∈Ico 0 T,
    HasDerivWithinAt v (frameRHS m mi x t (v t)) (Ici t) t

theorem frame_action_bound (A : Mat) (v : Point) (G : ℝ) (hG : 0≤G)
    (hA : ∀ i j, |A i j|≤G) : ‖frameAction A v‖≤4*G*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ sumR (fun j => |A i j*v j|) := abs_sumR _
    _ ≤ 4*(G*‖v‖) := by
      apply sumR_upper
      intro j
      rw [abs_mul]
      exact mul_le_mul (hA i j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _) hG
    _ = _ := by ring

theorem frame_action_difference (A C : Mat) (v w : Point) :
    frameAction A v-frameAction C w =
      frameAction A (v-w)+frameAction (fun i j => A i j-C i j) w := by
  funext i
  simp only [frameAction,Pi.sub_apply,Pi.add_apply,sumR]
  ring

theorem connection_error (m mi q qi : Point→Mat) (x : Point) (B e G L : ℝ)
    (hB : 0≤B) (he : 0≤e) (hm : inverseField m mi) (hq : inverseField q qi)
    (hx : ∀ s, |fieldJet m mi x s|≤B) (hy : ∀ s, |fieldJet q qi x s|≤B)
    (hclose : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e)
    (hG : ∀ i j, bound B (gamma i 0 j)≤G)
    (hL : ∀ i j, lipschitz B (gamma i 0 j)≤L) (i j : I) :
    |christoffelField m mi x i 0 j|≤G ∧
      |christoffelField m mi x i 0 j-christoffelField q qi x i 0 j|≤
        L*max e (16*B*B*e) := by
  rw [christoffel_field_eval,christoffel_field_eval]
  exact ⟨(eval_bound B hB _ hx _).trans (hG i j),
    (eval_lipschitz B _ hB (he.trans (le_max_left _ _)) _ _ hx hy
      (completed_jet_error m mi q qi x B e hB he hm hq hx hy hclose) _).trans
      (mul_le_mul_of_nonneg_right (hL i j) (he.trans (le_max_left _ _)))⟩

theorem frame_norm_bound (m mi : Point→Mat) (x : Point) (T P G : ℝ)
    (v : ℝ→Point) (hG : 0≤G)
    (hv : parallelFrame m mi x T v) (h0 : ‖v 0‖≤P)
    (hConn : ∀ t∈Ico 0 T, ∀ i j, |ConnAlong m mi x t i j|≤G)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖v t‖≤P*Real.exp (4*G*t) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hv.1 hv.2 h0
    (fun s hs => by
      change ‖frameRHS m mi x s (v s)‖≤4*G*‖v s‖+0
      rw [add_zero]
      exact frame_action_bound _ _ _ hG (hConn s hs)) t ht
  simpa only [gronwallBound_ε0,sub_zero] using h

/-- Stability of the actual measured/reference parallel frames. No
frame closeness assumption: it follows from actual metric/inverse/
first derivative entries and the ODEs. -/
theorem parallel_history_error
    (m mi q qi : Point→Mat) (x : Point) (T B e G L P δ : ℝ)
    (v w : ℝ→Point)
    (hB : 0≤B) (he : 0≤e) (hG0 : 0≤G) (hL0 : 0≤L) (hP : 0≤P) (hδ : 0≤δ)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hx : ∀ t∈Icc 0 T, ∀ s, |fieldJet m mi (atTime t x) s|≤B)
    (hy : ∀ t∈Icc 0 T, ∀ s, |fieldJet q qi (atTime t x) s|≤B)
    (hclose : ∀ t∈Icc 0 T,
      nonInverseClose (fieldJet m mi (atTime t x)) (fieldJet q qi (atTime t x)) e)
    (hG : ∀ i j, bound B (gamma i 0 j)≤G)
    (hL : ∀ i j, lipschitz B (gamma i 0 j)≤L)
    (hv : parallelFrame m mi x T v) (hw : parallelFrame q qi x T w)
    (h0 : ‖v 0-w 0‖≤δ) (hw0 : ‖w 0‖≤P)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖v t-w t‖≤gronwallBound δ (4*G)
      (4*(L*max e (16*B*B*e))*(P*Real.exp (4*G*T))) t := by
  have hM (s : ℝ) (hs : s∈Ico 0 T) (i j : I) : |ConnAlong m mi x s i j|≤G := by
    simp only [ConnAlong,abs_neg]
    exact (connection_error m mi q qi (atTime s x) B e G L hB he hm hq
      (hx s ⟨hs.1,hs.2.le⟩) (hy s ⟨hs.1,hs.2.le⟩) (hclose s ⟨hs.1,hs.2.le⟩)
        hG hL i j).1
  have hQ (s : ℝ) (hs : s∈Ico 0 T) (i j : I) : |ConnAlong q qi x s i j|≤G := by
    simp only [ConnAlong,abs_neg,christoffel_field_eval]
    exact (eval_bound B hB _ (hy s ⟨hs.1,hs.2.le⟩) _).trans (hG i j)
  have hDiff (s : ℝ) (hs : s∈Ico 0 T) (i j : I) :
      |ConnAlong m mi x s i j-ConnAlong q qi x s i j|≤L*max e (16*B*B*e) := by
    simp only [ConnAlong,neg_sub_neg]
    rw [abs_sub_comm]
    exact (connection_error m mi q qi (atTime s x) B e G L hB he hm hq
      (hx s ⟨hs.1,hs.2.le⟩) (hy s ⟨hs.1,hs.2.le⟩) (hclose s ⟨hs.1,hs.2.le⟩)
        hG hL i j).2
  have hW (s : ℝ) (hs : s∈Ico 0 T) : ‖w s‖≤P*Real.exp (4*G*T) := by
    apply (frame_norm_bound q qi x T P G w hG0 hw hw0 hQ s ⟨hs.1,hs.2.le⟩).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2.le (by positivity))) hP
  have hDer (s : ℝ) (hs : s∈Ico 0 T) :
      HasDerivWithinAt (fun z => v z-w z)
        (frameRHS m mi x s (v s)-frameRHS q qi x s (w s)) (Ici s) s :=
    (hv.2 s hs).sub (hw.2 s hs)
  have hBound (s : ℝ) (hs : s∈Ico 0 T) :
      ‖frameRHS m mi x s (v s)-frameRHS q qi x s (w s)‖≤
        (4*G)*‖v s-w s‖+4*(L*max e (16*B*B*e))*(P*Real.exp (4*G*T)) := by
    unfold frameRHS
    rw [frame_action_difference]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact frame_action_bound _ _ _ hG0 (hM s hs)
    · have hε : 0≤L*max e (16*B*B*e) := mul_nonneg hL0 (he.trans (le_max_left _ _))
      exact (frame_action_bound _ _ _ hε (hDiff s hs)).trans
        (mul_le_mul_of_nonneg_left (hW s hs) (by positivity))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (hv.1.sub hw.1) hDer h0 hBound t ht
  simpa only [sub_zero,Pi.sub_apply] using h


theorem gronwall_scale (δ K ε t c : ℝ) :
    gronwallBound (c*δ) K (c*ε) t=c*gronwallBound δ K ε t := by
  by_cases hK : K=0
  · simp [hK,gronwallBound_K0]; ring
  · rw [gronwallBound_of_K_ne_0 hK,gronwallBound_of_K_ne_0 hK]; ring

theorem max_scale_nonneg (a b c : ℝ) (hc : 0≤c) :
    max (c*a) (c*b)=c*max a b := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hc)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hc)]

/-- Explicit O(h²) uniform constant for the genuine actual frames on the
fixed proper-time interval. The h² errors are obtained from the decoded
metric C³ theorem and regular initial frame perturbation. -/
theorem parallel_history_h2
    (m mi q qi : Point→Mat) (x : Point) (T B C G L P D h : ℝ)
    (v w : ℝ→Point)
    (hB : 0≤B) (hC : 0≤C) (hG0 : 0≤G) (hL0 : 0≤L) (hP : 0≤P) (hD : 0≤D)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hx : ∀ t∈Icc 0 T, ∀ s, |fieldJet m mi (atTime t x) s|≤B)
    (hy : ∀ t∈Icc 0 T, ∀ s, |fieldJet q qi (atTime t x) s|≤B)
    (hclose : ∀ t∈Icc 0 T,
      nonInverseClose (fieldJet m mi (atTime t x)) (fieldJet q qi (atTime t x)) (C*h^2))
    (hG : ∀ i j, bound B (gamma i 0 j)≤G)
    (hL : ∀ i j, lipschitz B (gamma i 0 j)≤L)
    (hv : parallelFrame m mi x T v) (hw : parallelFrame q qi x T w)
    (h0 : ‖v 0-w 0‖≤D*h^2) (hw0 : ‖w 0‖≤P)
    (t : ℝ) (ht : t∈Icc 0 T) :
    ‖v t-w t‖≤h^2*gronwallBound D (4*G)
       (4*(L*max C (16*B*B*C))*(P*Real.exp (4*G*T))) t := by
  have hhErr := parallel_history_error m mi q qi x T B (C*h^2) G L P (D*h^2) v w
    hB (by positivity) hG0 hL0 hP (by positivity) hm hq hx hy hclose hG hL hv hw h0 hw0 t ht
  rw [show C*h^2=h^2*C by ring,show D*h^2=h^2*D by ring,
    show 16*B*B*(h^2*C)=h^2*(16*B*B*C) by ring,
    max_scale_nonneg _ _ _ (sq_nonneg _),
    show 4*(L*(h^2*max C (16*B*B*C)))*(P*Real.exp (4*G*T)) =
      h^2*(4*(L*max C (16*B*B*C))*(P*Real.exp (4*G*T))) by ring,
    gronwall_scale] at hhErr
  exact hhErr


/-- Normalize the longitudinal launch vector by the actual positive
measured spatial metric entry. At the reference flat launch this is
the ordinary axis; it is not an independently fitted frame. -/
def launchAxis (m : Point→Mat) (x : Point) (i : I) : Point :=
  fun j => if j=i then (Real.sqrt (m (atTime 0 x) i i))⁻¹ else 0

def coordinateAxis (i : I) : Point := fun j => if j=i then 1 else 0

theorem launch_axis_frame_error (m : Point→Mat) (x : Point) (i : I)
    (r e : ℝ) (hr : 0<r) (hr1 : r≤1) (he : 0≤e)
    (hmetric : 0≤m (atTime 0 x) i i) (hs : r≤Real.sqrt (m (atTime 0 x) i i))
    (hd : |m (atTime 0 x) i i-1|≤e) :
    ‖launchAxis m x i-coordinateAxis i‖≤e/(2*r*r) := by
  have hsq := sqrt_error _ 1 r e hmetric (by norm_num) hr hs (by simpa) hd
  rw [Real.sqrt_one] at hsq
  have hp : 0<Real.sqrt (m (atTime 0 x) i i) := hr.trans_le hs
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  change ‖launchAxis m x i j-coordinateAxis i j‖≤_
  unfold launchAxis coordinateAxis
  rw [Real.norm_eq_abs]
  split_ifs with hji
  · have hE : |(Real.sqrt (m (atTime 0 x) i i))⁻¹-1| =
        |Real.sqrt (m (atTime 0 x) i i)-1|/Real.sqrt (m (atTime 0 x) i i) := by
      rw [show (Real.sqrt (m (atTime 0 x) i i))⁻¹-1 =
        (1-Real.sqrt (m (atTime 0 x) i i))/Real.sqrt (m (atTime 0 x) i i) by
          field_simp [hp.ne'],abs_div,abs_sub_comm 1,abs_of_pos hp]
    rw [hE]
    calc
      _ ≤ (e/(2*r))/Real.sqrt (m (atTime 0 x) i i) :=
        div_le_div_of_nonneg_right hsq hp.le
      _ ≤ (e/(2*r))/r := div_le_div_of_nonneg_left (by positivity) hr hs
      _ = _ := by ring
  · simp; positivity

theorem launch_axis_unit (m : Point→Mat) (x : Point) (i : I)
    (hp : 0<m (atTime 0 x) i i) :
    sumR (fun a => sumR (fun b => launchAxis m x i a*launchAxis m x i b*m (atTime 0 x) a b))=1 := by
  have hs : 0<Real.sqrt (m (atTime 0 x) i i) := Real.sqrt_pos.2 hp
  have hscalar (a : ℝ) (ha : 0<a) : (Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹*a=1 := by
    rw [←pow_two,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  fin_cases i <;> simp [sumR,launchAxis] <;> exact hscalar _ hp


open scoped NNReal Topology

theorem frame_linear_sub (A : Mat) (v w : Point) :
    frameAction A v-frameAction A w=frameAction A (v-w) := by
  funext i
  simp only [frameAction,Pi.sub_apply,sumR]
  ring

theorem frame_global_lip (A : Mat) (G : ℝ≥0)
    (hA : ∀ i j, |A i j|≤G) : LipschitzWith (4*G) (frameAction A) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm,dist_eq_norm,frame_linear_sub]
  exact frame_action_bound _ _ _ G.coe_nonneg hA

/-- Actual parallel frame existence by Cauchy-Lipschitz on a fixed
small proper-time interval, chosen by the genuine uniform connection
margin. This is not a supplied transport solution. -/
theorem actual_parallel_exists (m mi : Point→Mat) (x : Point) (T : ℝ)
    (G : ℝ≥0) (v0 : Point) (hT : 0<T)
    (hA : ∀ t∈Icc 0 T, ∀ i j, |ConnAlong m mi x t i j|≤G)
    (hcont : ∀ i j, ContinuousOn (fun t => ConnAlong m mi x t i j) (Icc 0 T))
    (hsmall : 4*(G:ℝ)*(‖v0‖+1)*T≤1) :
    ∃ v : ℝ→Point, v 0=v0 ∧ parallelFrame m mi x T v := by
  let L : ℝ≥0 := ⟨4*(G:ℝ)*(‖v0‖+1),by positivity⟩
  let t0 : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hp : IsPicardLindelof (frameRHS m mi x) t0 v0 1 0 L (4*G) := by
    constructor
    · intro t ht
      exact (frame_global_lip _ _ (hA t ht)).lipschitzOnWith
    · intro y hy
      apply continuousOn_pi.mpr
      intro i
      unfold frameRHS frameAction sumR
      exact (((hcont i 0).mul continuousOn_const).add ((hcont i 1).mul continuousOn_const)).add
        ((hcont i 2).mul continuousOn_const) |>.add ((hcont i 3).mul continuousOn_const)
    · intro t ht y hy
      have hb : ‖y-v0‖≤1 := by
        simpa [Metric.mem_closedBall,dist_eq_norm] using hy
      have hyb : ‖y‖≤‖v0‖+1 := by
        calc
          ‖y‖ = ‖y-v0+v0‖ := by rw [sub_add_cancel]
          _ ≤ ‖y-v0‖+‖v0‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      exact (frame_action_bound _ _ _ G.coe_nonneg (hA t ht)).trans
        (mul_le_mul_of_nonneg_left hyb (by positivity))
    · change 4*(G:ℝ)*(‖v0‖+1)*max (T-0) (0-0)≤(1:ℝ)-0
      simpa [max_eq_left hT.le] using hsmall
  obtain ⟨v,h0,hv⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨v,h0,?_,?_⟩
  · intro t ht
    exact (hv t ht).continuousWithinAt
  · intro t ht
    rw [← hasDerivWithinAt_inter (Iio_mem_nhds ht.2)]
    exact (hv t ⟨ht.1,ht.2.le⟩).mono (fun z hz => ⟨ht.1.trans hz.1,hz.2.le⟩)

#print axioms actual_parallel_exists

#print axioms launch_axis_frame_error
#print axioms launch_axis_unit

#print axioms parallel_history_h2

#print axioms frame_norm_bound
#print axioms connection_error
#print axioms parallel_history_error
end
end LQG.Geometry.FourDimensionalMetricJet
