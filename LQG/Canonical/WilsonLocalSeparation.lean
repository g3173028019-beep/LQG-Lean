import LQG.Canonical.WilsonEmbeddedSquare
import LQG.Canonical.WilsonVacuumNoLimit

/-! Direct comparison on nested squares sharing one base point in the actual
polygonal Ashtekar–Lewandowski space. The smooth connection and the vacuum
are measured using the same gauge invariant trace, length and physical area. -/
namespace LQG.Canonical.Plaquette.Embedded
open LQG.Kinematics.Graph LQG.Kinematics.Graph.PL MeasureTheory Matrix Filter Topology
noncomputable section

def side (n:ℕ) := (2:ℝ)⁻¹^n
def area (n:ℕ) := side n * side n
theorem area_eq (n:ℕ) : area n=(4:ℝ)⁻¹^n := by
  rw [area,side,←mul_pow]; norm_num

theorem area_sum : Summable (fun n=>area n ^2) := by
  have h := summable_geometric_of_norm_lt_one (x:=((4:ℝ)⁻¹)^2) (by norm_num)
  apply h.congr; intro n
  rw [area_eq,←pow_mul,←pow_mul,Nat.mul_comm]

def squareEstimate (a:Segment→SU2) (n:ℕ) := deficit (sq (side n) a) (area n)

theorem almost_infinite : ∀ᵐ a ∂law,Tendsto (squareEstimate a) atTop atTop := by
  have meas (n:ℕ) : MeasurePreserving (sq (side n)) law H := sq_law _ (by dsimp [side]; positivity)
  exact vacuum_limit_atTop (μ:=law) (fun n=>sq (side n)) meas area
    (fun n=>by rw [area_eq]; positivity) area_sum

theorem smooth_same_square (E : EdgePair) (A : Form1) (x : V3) (i j : Coord)
    (rA : ChartRegular A x)
    (h : ∀ p,mx (mat E.h) p=mat E.h p*patchComponent A x i j i p)
    (v : ∀ p,my (mat E.v) p=mat E.v p*patchComponent A x i j j p) :
    Tendsto (fun n=>deficit (box E (side n,side n)) (area n)) atTop
      (𝓝 ((curvature A x i j ⬝ᵥ curvature A x i j)/8)) := by
  have t : Tendsto side atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have k : Tendsto (fun n=>(side n,side n)) atTop (𝓝[nonzeroArea] (0,0)) :=
    tendsto_nhdsWithin_iff.2 ⟨t.prodMk_nhds t,Eventually.of_forall fun n=>by
      change side n≠0 ∧ side n≠0; dsimp [side]; constructor <;> positivity⟩
  exact (wilson_energy_limit E A x i j rA h v).comp k

theorem invariant_deficit (g u:SU2) (S:ℝ) : deficit (g*u*g⁻¹) S=deficit u S := by
  simp only [deficit,measured_half]; rw [LQG.Continuum.MatrixClass.su2HalfTr_conj]

/-- Even equality of the traces only eventually is impossible. The
full-measure event is uniform over all classical fields and frames. -/
theorem no_classical_curvature : ∀ᵐ a ∂law,∀ (E : EdgePair) (A : Form1) (x : V3) (i j : Coord),
    ChartRegular A x →
    (∀ p,mx (mat E.h) p=mat E.h p*patchComponent A x i j i p) →
    (∀ p,my (mat E.v) p=mat E.v p*patchComponent A x i j j p) →
    ¬(∀ᶠ n in atTop,halfTrace (sq (side n) a)=halfTrace (box E (side n,side n))) := by
  filter_upwards [almost_infinite] with a ha
  intro E A x i j hr H V he
  have eqn : (squareEstimate a)=ᶠ[atTop] (fun n=>deficit (box E (side n,side n)) (area n)) := by
    filter_upwards [he] with n h; simp [squareEstimate,deficit,h]
  exact not_tendsto_nhds_of_tendsto_atTop ha _ ((smooth_same_square E A x i j hr H V).congr' eqn.symm)

#print axioms almost_infinite
#print axioms no_classical_curvature
end
end LQG.Canonical.Plaquette.Embedded
