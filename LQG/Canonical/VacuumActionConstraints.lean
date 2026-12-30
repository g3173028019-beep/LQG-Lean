import LQG.Canonical.FourActionADM
import LQG.Canonical.ShiftConstraintADM
import LQG.Canonical.SliceTorsion

/-! Both metric ADM constraints arise by varying independent components of
the *same* four-dimensional tetrad time leg, with the same Lorentz
connection and no prior imposition of either Hamiltonian or momentum zero.
The needed spatial connection compatibility and symmetry of extrinsic
curvature are derived from the four-dimensional vacuum connection equation. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

theorem vacuum_lapse_shift (W : Conn) (E : EField) (e : Form1) (t : ℝ) (x : V3) (γ : ℝ) (hg : γ≠0)
    (tg : inTimeGauge t E e) (hE : ∀ y i,DifferentiableAt ℝ (E i) (slice t y))
    (hw : ∀ i,DifferentiableAt ℝ (W i) (slice t x))
    (hs : ∀ y,MetricConnectionAt W (slice t y))
    (hn : ∀ y,IsUnit (rows (fun i=>E i (slice t y))).det)
    (hc : ∀ y,cartanEq (fun a b=>tor W E a b (slice t y)) (fun a=>E a (slice t y)))
    (he : ∀ i,CTwo (e i)) (hd : ∀ y,0<fiberDet (fun i=>e i y)) :
    let u:=E 0 (slice t x)
    let p:=fun a=>e a x
    let q:=triadMetric e
    let P:=pullMomentum e (extrinsicSlice W t)
    HasDerivAt (fun s : ℝ=>actionValue γ⁻¹ (timeGauge (u+s • dir 0) p) W (slice t x))
        (-(Vendor.Lightlike.Canonical.hamiltonianDensity q P x)/2) 0 ∧
    ∀ b : Coord, HasDerivAt (fun s : ℝ=>actionValue γ⁻¹ (timeGauge (u+s • spatialLeg (p b)) p) W (slice t x))
       (∑ i,q x i b*Vendor.Lightlike.Canonical.momentumDivergence q P i x) 0 := by
  obtain ⟨hT,hS⟩:=gauss_data_from_vacuum W E e t tg hE hs hn hc
  dsimp only
  exact ⟨lapse_to_metric_ADM W t x _ e γ⁻¹ γ hw (hs x) he hd hT hS,
    fun b=>shift_to_metric_ADM W t x _ e γ b hg hw (hs x) he hd hT hS⟩

#print axioms vacuum_lapse_shift
end
end LQG.Canonical.Cartan4
