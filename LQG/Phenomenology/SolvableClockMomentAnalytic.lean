import LQG.Phenomenology.SolvableClockDirichletBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # A finite positive physical volume moment forces even threshold analyticity
On the positive volume lattice N=n+1, this is the genuine weighted
square-summability condition on the volume coefficients. The spectral
series of these kets converges locally normally in a nonempty complex
disk about zero. This is not assumed from a general representation
theorem and no exponential falloff of the input ket is required. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open LQG.Phenomenology.ClockReturn.Site Real Complex Metric Set
noncomputable section

def FinMoment (a:ℝ)(c:ℕ→ℂ):Prop:=Summable fun n:ℕ=>((n:ℝ)+1)^a*‖c n‖^2
def radius (a:ℝ):ℝ:=min (1/2) (a/16)
def spectrum (c:ℕ→ℂ)(z:ℂ):ℂ:=∑'n,c n*mode z n

theorem radius_facts {a:ℝ}(ha:0<a):0<radius a ∧ radius a≤1 ∧ 8*radius a<a:=by
  unfold radius
  refine ⟨lt_min (by norm_num) (by positivity),(min_le_left _ _).trans (by norm_num),?_⟩
  linarith [min_le_right (1/2:ℝ) (a/16)]

theorem majorant {a:ℝ}{c:ℕ→ℂ}(ha:0<a)(hm:FinMoment a c):∃v:ℕ→ℝ,Summable v ∧
    ∀n z,z∈ball (0:ℂ) (radius a)→‖c n*mode z n‖≤v n:=by
  let r:=radius a;let C:=1+1/r
  obtain ⟨hr,hr1,hr8⟩:=radius_facts ha
  have hp:=Real.summable_nat_rpow.mpr (by linarith:8*r-1-a < -1)
  have htail:Summable (fun n:ℕ=>C^2*((n:ℝ)+1)^(8*r-1-a)):=by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr hp).mul_left (C^2)
  refine ⟨_,hm.add htail,?_⟩
  intro n z hz
  let N:ℝ:=(n:ℝ)+1
  have hN:0<N:=by dsimp [N];positivity
  have hsq (t:ℝ):(N^t)^2=N^(2*t):=by rw [sq,←rpow_add hN];congr 1;ring
  let x:=N^(a/2)*‖c n‖
  let y:=C*N^(4*r-1/2-a/2)
  have hx:x^2=N^a*‖c n‖^2:=by unfold x;rw [mul_pow,hsq];congr 2;ring
  have hy:y^2=C^2*N^(8*r-1-a):=by unfold y;rw [mul_pow,hsq];congr 2;ring
  have hxy:x*y=‖c n‖*(C*N^(4*r-1/2)):=by
    unfold x y
    rw [show (4*r-1/2)=(a/2)+(4*r-1/2-a/2) by ring,rpow_add hN];ring
  rw [norm_mul]
  calc
    _≤‖c n‖*(C*N^(4*r-1/2)):=mul_le_mul_of_nonneg_left
      (mode_bound hr hr1 ((show ‖z‖<radius a by simpa [mem_ball,dist_zero_right] using hz).le) _) (norm_nonneg _)
    _≤_:=by change _ ≤N^a*‖c n‖^2+C^2*N^(8*r-1-a);rw [←hxy,←hx,←hy];nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem terms_summable {a:ℝ}{c:ℕ→ℂ}(ha:0<a)(hm:FinMoment a c){z:ℂ}(hz:z∈ball 0 (radius a)):
    Summable fun n=>c n*mode z n:=by
  obtain ⟨v,hv,hb⟩:=majorant ha hm
  exact Summable.of_norm (hv.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>hb n z hz)

theorem spectral_analytic {a:ℝ}{c:ℕ→ℂ}(ha:0<a)(hm:FinMoment a c):
    AnalyticOnNhd ℂ (spectrum c) (ball 0 (radius a)):=by
  obtain ⟨v,hv,hb⟩:=majorant ha hm
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  apply Complex.differentiableOn_tsum_of_summable_norm hv _ isOpen_ball hb
  intro n
  exact ((differentiable_const (c n)).mul (((statePoly n).map ofRealHom).differentiable.comp (differentiable_id.pow 2))).differentiableOn

theorem spectral_even (c:ℕ→ℂ)(z:ℂ):spectrum c (-z)=spectrum c z:=by simp [spectrum,mode]

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.spectral_analytic
