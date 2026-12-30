import LQG.Kinematics.StrongSurfaceFlux
import LQG.Kinematics.CentralSurfacePeriod
import Mathlib.Analysis.Fourier.AddCircle
/-! The full spatial flux is a strongly continuous representation of the
compact 4π circle, even though its operator-norm orbit need not be
continuous. Fourier analysis applies vector by vector on the complete
polygonal Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Charge
open MeasureTheory SpinAxis
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def period:ℝ:=4*Real.pi
instance : Fact (0<period) := ⟨by unfold period; positivity⟩
abbrev T := AddCircle period
abbrev haar : Measure T := AddCircle.haarAddCircle
def phase (m:ℤ) := @AddCircle.fourier period m
theorem phase_add (m:ℤ) (s t:T) : phase m (s+t)=phase m s*phase m t := by
  simp only [phase,AddCircle.fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
theorem unphase (m:ℤ) (s:T) : phase m s*phase (-m) s=1 := by
  rw [phase,phase,←AddCircle.fourier_add,add_neg_cancel,AddCircle.fourier_zero]
theorem phase_real (m:ℤ) (s:ℝ) : phase m (s:T) = Complex.exp (Complex.I*(m:ℂ)*s/2) := by
  rw [phase,AddCircle.fourier_coe_apply]; congr 1
  unfold period; push_cast; field_simp [Real.pi_ne_zero]; ring

def periodic (n:Plane) (d:Point→Direction) : Function.Periodic (flow n d) period := by
  intro t; apply LinearIsometry.ext; intro v; exact full_fourPi n d v t
def A (n:Plane) (d:Point→Direction) (s:T) : GlobalH→ₗᵢ[ℂ]GlobalH := (periodic n d).lift s
@[simp] theorem A_coe (n:Plane) (d:Point→Direction) (s:ℝ) : A n d (s:T)=flow n d s := rfl

theorem A_add (n:Plane) (d:Point→Direction) (s t:T) (v:GlobalH) :
    A n d (s+t) v=A n d s (A n d t v) := by
  induction s using QuotientAddGroup.induction_on with
  | H s => induction t using QuotientAddGroup.induction_on with
    | H t => exact flow_add _ _ _ _ _
theorem A_zero (n:Plane) (d:Point→Direction) (v:GlobalH) : A n d 0 v=v := flow_zero _ _ _
theorem orbit_cont (n:Plane) (d:Point→Direction) (v:GlobalH) : Continuous (fun t:T=>A n d t v) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact strong_continuity n d v

def component (n:Plane) (d:Point→Direction) (m:ℤ) (v:GlobalH) :=
  AddCircle.fourierCoeff (fun t:T=>A n d t v) m
theorem component_eigen (n:Plane) (d:Point→Direction) (m:ℤ) (s:T) (v:GlobalH) :
    A n d s (component n d m v)=phase m s • component n d m v := by
  let F (t:T):= phase (-m) t • A n d t v
  change A n d s (∫t,F t ∂haar)=phase m s • ∫t,F t ∂haar
  rw [←(A n d s).integral_comp_comm]
  have twist (t:T) : A n d s (F t)=phase m s • F (s+t) := by
    simp only [F,map_smul,←A_add,phase_add,smul_smul,←mul_assoc,unphase,one_mul]
  simp only [twist,integral_smul]
  rw [integral_add_left_eq_self]

#print axioms phase_real
#print axioms orbit_cont
#print axioms component_eigen
end LQG.Kinematics.Graph.PL.Surface.Charge
