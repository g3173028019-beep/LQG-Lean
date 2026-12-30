import LQG.Phenomenology.SolvableClockWDWCosmicRecall
import Mathlib.MeasureTheory.Function.L2Space

/-! The best-centered L² width used in the scattering inequality is precisely
the usual standard deviation in a unit state. The minimizer is the real
expectation and is attained; no minimization proxy or squared-amplitude
heuristic is needed. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section

def meanReading {μ:Measure Momentum}{f q:ℝ→ℂ}
    (hf:MemLp (restrictPacket f) 2 μ)(hq:MemLp (restrictPacket q) 2 μ):ℝ:=
  inner ℝ (hq.toLp _) (hf.toLp _)

private theorem hilbert_cost {μ:Measure Momentum}{f q:ℝ→ℂ}
    (hf:MemLp (restrictPacket f) 2 μ)(hq:MemLp (restrictPacket q) 2 μ)(a:ℝ):
    cost μ f q a=‖hq.toLp _-a • hf.toLp _‖:=by
  have h:(restrictPacket q-a • restrictPacket f)=residual f q a:=by
    funext k; simp [residual,restrictPacket,Complex.real_smul]
  rw [←MemLp.toLp_const_smul a hf,←MemLp.toLp_sub hq (hf.const_smul a),Lp.norm_toLp]
  rw [h];rfl

theorem centered_second_moment {μ:Measure Momentum}{f q:ℝ→ℂ}
    (hf:MemLp (restrictPacket f) 2 μ)(hq:MemLp (restrictPacket q) 2 μ)
    (hn:lpNorm (restrictPacket f) 2 μ=1)(a:ℝ):
    (cost μ f q a)^2=(lpNorm (restrictPacket q) 2 μ)^2-(meanReading hf hq)^2+
      (a-meanReading hf hq)^2:=by
  rw [hilbert_cost hf hq,norm_sub_sq_real,real_inner_smul_right,norm_smul]
  have n:‖hf.toLp _‖=1:=(Lp.norm_toLp ..).trans hn
  rw [n,mul_one,Real.norm_eq_abs,sq_abs]
  have t:‖hq.toLp _‖=lpNorm (restrictPacket q) 2 μ:=Lp.norm_toLp ..
  rw [t];unfold meanReading;ring

theorem actual_standard_deviation {μ:Measure Momentum}{f q:ℝ→ℂ}
    (hf:MemLp (restrictPacket f) 2 μ)(hq:MemLp (restrictPacket q) 2 μ)
    (hn:lpNorm (restrictPacket f) 2 μ=1):
    width μ f q=cost μ f q (meanReading hf hq) ∧
    width μ f q=Real.sqrt ((lpNorm (restrictPacket q) 2 μ)^2-(meanReading hf hq)^2):=by
  let m:=meanReading hf hq
  have E:=centered_second_moment hf hq hn m
  have eq:m-meanReading hf hq=0:=sub_self _
  rw [eq,zero_pow (by decide),add_zero] at E
  have best:width μ f q=cost μ f q m:=by
    apply le_antisymm (width_le ..) (le_width ?_);intro a
    exact (sq_le_sq₀ (show 0≤cost μ f q m from lpNorm_nonneg) (show 0≤cost μ f q a from lpNorm_nonneg)).mp
      (by nlinarith only [E,centered_second_moment hf hq hn a,sq_nonneg (a-meanReading hf hq)])
  exact ⟨best,by rw [best,←E,Real.sqrt_sq (show 0≤cost μ f q m from lpNorm_nonneg)]⟩

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.actual_standard_deviation
