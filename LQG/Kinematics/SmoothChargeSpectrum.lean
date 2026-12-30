import LQG.Kinematics.SurfaceChargeSaturation
import LQG.Kinematics.PointwiseWeyl
import LQG.Kinematics.SmoothFluxSampling
/-! A single fixed, nonconstant compact C∞ Lie-algebra smearing already
admits a genuine L² eigenvector of *every real* flux frequency, with
finite-link smooth orbit. This contrasts with the 4π-periodic unit-amplitude
flux. It concerns one flux component, not the area observable. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open MeasureTheory SpinAxis Spatial
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def onPlane (s:ℝ) : Point := ![s,0,0]
def positivePoint : Point:=![0,0,1]
def planeZ:Plane:=level 2 0
theorem weights_on_plane :
    ∃ a:Point→ℝ,ContDiff ℝ (⊤:ℕ∞) a ∧ HasCompactSupport a ∧
      ∀ u∈Set.Icc (0:ℝ) 1,∃ s:ℝ,a (onPlane s)=u := by
  have ne:onPlane 0≠onPlane 1:=by intro eq;have h:=congrFun eq 0;norm_num [onPlane] at h
  have nh:({onPlane 1}:Set Point)ᶜ∈𝓝 (onPlane 0):=isClosed_singleton.isOpen_compl.mem_nhds (by simpa using ne)
  obtain ⟨a,sub,compact,smooth,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) nh
  have zero:a (onPlane 1)=0:=image_eq_zero_of_notMem_tsupport (fun mem=>sub mem (by simp))
  have con:Continuous onPlane:=by apply continuous_pi;intro i;fin_cases i <;> simp [onPlane] <;> fun_prop
  refine ⟨a,smooth,compact,?_⟩; intro u hu
  apply intermediate_value_univ 1 0 (smooth.continuous.comp con)
  simpa [Function.comp_apply,one,zero] using hu

theorem tune {a:Point→ℝ} (range:∀ u∈Set.Icc (0:ℝ) 1,∃ s:ℝ,a (onPlane s)=u) (r:ℝ) :
    ∃ (m:ℤ) (s:ℝ),((m:ℝ)/2)*a (onPlane s)=r := by
  obtain ⟨k,hk⟩:=exists_nat_gt |r|
  have pos:0<(k:ℝ):=(abs_nonneg r).trans_lt hk
  obtain ⟨s,hs⟩:=range (|r|/k) ⟨div_nonneg (abs_nonneg _) pos.le,(div_le_one pos).mpr hk.le⟩
  by_cases hr:0≤r
  · refine ⟨2*k,s,?_⟩;rw [hs,abs_of_nonneg hr];push_cast;field_simp
  · refine ⟨-(2*k),s,?_⟩;rw [hs,abs_of_neg (lt_of_not_ge hr)];push_cast;field_simp

theorem real_frequency (d:Point→Direction) {a:Point→ℝ}
    (range:∀ u∈Set.Icc (0:ℝ) 1,∃ s:ℝ,a (onPlane s)=u) (r:ℝ) :
    ∃ v:GlobalH,v≠0 ∧ (∀t,weighted planeZ d a t v=Flux.oscillator r t • v) ∧
      HasDerivAt (fun t=>weighted planeZ d a t v) (((r:ℂ)*Complex.I) • v) 0 := by
  obtain ⟨m,s,eq⟩:=tune range r
  let x:=onPlane s; let y:=positivePoint
  have hx:planeZ x=0:=by simp [planeZ,x,onPlane]
  have hy:0<planeZ y:=by norm_num [planeZ,y,positivePoint]
  have ne:x≠y:=by intro h;rw [h] at hx;linarith
  let v:=traceWave ne (test (d x) m)
  have eigen (t:ℝ) : weighted planeZ d a t v=Flux.oscillator r t • v := by
    have h:=link_pull planeZ (fun p=>curve (d p) (a p*t)) (d x) hx hy ne m (a x*t) rfl
    have scalar:Flux.oscillator ((m:ℝ)/2) (a x*t)=Flux.oscillator r t := by
      rw [←eq];unfold Flux.oscillator;congr 1;push_cast;change _=_;ring
    rw [scalar] at h;exact h
  refine ⟨v,traceWave_nonzero ne (by simp),eigen,?_⟩
  simp_rw [eigen]; exact (Flux.oscillator_tangent r).smul_const v

theorem exists_smooth_all_real (d:Point→Direction) :
    ∃ a:Point→ℝ,ContDiff ℝ (⊤:ℕ∞) a ∧ HasCompactSupport a ∧
      (∀v:GlobalH,Continuous (fun t=>weighted planeZ d a t v)) ∧
      ∀ r:ℝ,∃ v:GlobalH,v≠0 ∧ (∀t,weighted planeZ d a t v=Flux.oscillator r t • v) ∧
        HasDerivAt (fun t=>weighted planeZ d a t v) (((r:ℂ)*Complex.I) • v) 0 := by
  obtain ⟨a,ha,hc,range⟩:=weights_on_plane
  exact ⟨a,ha,hc,weighted_cont _ _ _,real_frequency d range⟩
#print axioms weights_on_plane
#print axioms exists_smooth_all_real
end LQG.Kinematics.Graph.PL.Surface.Charge
