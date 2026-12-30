import LQG.Canonical.ClockPeriodicADM
import Mathlib.Topology.Instances.AddCircle.Defs
/-! A genuinely global obstruction, not a curl signal: the unique
clock's covector is exact on the universal cover but has nonzero
period π/16 and hence cannot be the derivative of a *real-valued*
scalar on the three-torus. Periodic ADM data do not have this problem
locally; both constraints are explicitly solved on the cover. -/
namespace LQG.Canonical.ClockPeriod
noncomputable section
open Matrix Finset Vendor.Lightlike ADMClock
open ClockCurl (basis)
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
def Φ (x:V3):ℝ:=primitive (x 0)
theorem phi_smooth:ContDiff ℝ 2 Φ:=by unfold Φ primitive;fun_prop
theorem phi_shift (x:V3):∀i,D G x i+momentum G x*pd i Φ x=0:=by
  intro i;rw [D_formula,momentum_eq,show pd i Φ x=_ from coord_comp x i (primitive_jet (x 0))]
  fin_cases i <;>simp [Pi.single_apply,clock,slope] <;>field_simp [(denom (x 0)).ne'] <;>ring
theorem cover (x:V3):shell G Φ x:=⟨(scalar_given_shift _ patch Φ x ((shift_iff _ patch _ _).1 (phi_shift x))).1,phi_shift x⟩
theorem exact_cover:fderiv ℝ Φ=form G:=funext (fun x=>(shift_iff _ patch _ _).1 (phi_shift x))
def cycle (s:ℝ):V3:=s •basis 0
theorem cycle_first (s:ℝ):cycle s 0=s:=by simp [cycle,basis,Pi.single_apply]
theorem period_momentum (x:V3)(i:Coord):P (x+(2*Real.pi) •basis i)=P x:=by
  have q(i:Coord):(x+(2*Real.pi) •basis i) 0=x 0+(if i=0 then 2*Real.pi else 0):=by by_cases e:i=0 <;>simp [basis,Pi.single_apply,e,ne_comm]
  ext a b
  unfold P;rw [q];by_cases e:i=0 <;>simp [e,(periodic_profiles _).1,(periodic_profiles _).2.1]
theorem forced_period (φ:V3→ℝ)(hc:ContDiff ℝ 2 φ)(sh:∀x i,D G x i+momentum G x*pd i φ x=0):
    φ (cycle (2*Real.pi))-φ (cycle 0)=Real.pi/16:=by
  have gd(t:ℝ):pd 0 φ (cycle t)=slope t:=by
    have off:=sh (cycle t) 0
    have on:=phi_shift (cycle t) 0
    rw [show pd 0 Φ (cycle t)=_ from coord_comp (cycle t) 0 (primitive_jet ((cycle t) 0)),cycle_first] at on
    simp only [Pi.single_eq_same,mul_one] at on
    have nz:momentum G (cycle t)≠0:=by rw [momentum_eq,cycle_first];exact (positive t).ne'
    apply mul_left_cancel₀ nz;linarith
  have dir(t:ℝ):HasDerivAt (fun t=>φ (cycle t)) (slope t) t:=by
    have dx:HasDerivAt cycle (basis 0) t:=by
      apply HasDerivAt.congr_deriv ((hasDerivAt_id' t).smul_const (basis 0));simp
    have z:=(hc.differentiable (by norm_num) (cycle t)).hasFDerivAt.comp_hasDerivAt t dx
    exact z.congr_deriv (gd t)
  have cs:Continuous slope:=by unfold slope;fun_prop
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dir t) (cs.intervalIntegrable (μ:=volume) (a:=0) (b:=2*Real.pi))
  exact e.symm.trans nonzero_period
abbrev Torus:=Coord→AddCircle (2*Real.pi)
def projection (x:V3):Torus:=fun i=>(x i:AddCircle (2*Real.pi))
theorem closed_cycle:projection (cycle (2*Real.pi))=projection (cycle 0):=by
  funext i;by_cases e:i=0
  · subst i;change ((cycle (2*Real.pi) 0:AddCircle (2*Real.pi)))=(cycle 0 0:AddCircle (2*Real.pi))
    rw [cycle_first,cycle_first,AddCircle.coe_period];simp
  · simp [projection,cycle,basis,Pi.single_apply,e,Ne.symm e]
theorem no_real_torus_clock:¬∃f:Torus→ℝ,ContDiff ℝ 2 (f ∘projection) ∧ ∀x,shell G (f ∘projection) x:=by
  rintro ⟨f,s,h⟩
  have e:=forced_period (f ∘projection) s (fun x=>(h x).2)
  simp only [Function.comp_apply,closed_cycle,sub_self] at e
  linarith [Real.pi_pos]
#print axioms cover
#print axioms period_momentum
#print axioms forced_period
#print axioms no_real_torus_clock
end
end LQG.Canonical.ClockPeriod
