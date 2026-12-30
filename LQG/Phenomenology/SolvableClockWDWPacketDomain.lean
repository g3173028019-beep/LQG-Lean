import LQG.Phenomenology.SolvableClockWDWScatteringOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Domain and finite centered costs for physical in/out packets
The half-line carries radian-normalized spectral dk for traveling waves.
Results below hold for any Borel measure on that half-line, hence in
particular for the actual Lebesgue measure. A change of orientation on the
negative k branch only reverses signs of the position center. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open MeasureTheory Set Complex
open scoped ENNReal
noncomputable section

abbrev Momentum := Set.Ioi (0:ℝ)
def restrictPacket(f:ℝ→ℂ)(k:Momentum):ℂ:=f k.1
def logRead(f:ℝ→ℂ)(k:ℝ):ℂ:=Real.log k*f k
def residual(f q:ℝ→ℂ)(a:ℝ)(k:Momentum):ℂ:=q k.1-(a:ℂ)*f k.1
def cost(μ:Measure Momentum)(f q:ℝ→ℂ)(a:ℝ):ℝ:=lpNorm (residual f q a) 2 μ
def width(μ:Measure Momentum)(f q:ℝ→ℂ):ℝ:=sInf (Set.range (cost μ f q))

theorem width_le(μ:Measure Momentum)(f q:ℝ→ℂ)(a:ℝ):width μ f q≤cost μ f q a:=by
  apply csInf_le _ (mem_range_self a)
  exact ⟨0,fun _ ⟨i,h⟩=>h ▸ lpNorm_nonneg⟩
theorem le_width {μ:Measure Momentum}{f q:ℝ→ℂ}{x:ℝ}(h:∀a,x≤cost μ f q a):x≤width μ f q:=
  le_csInf (range_nonempty _) (fun _ ⟨a,e⟩=>e ▸ h a)

theorem residual_mem {μ:Measure Momentum}{f q:ℝ→ℂ}(hf:MemLp (restrictPacket f) 2 μ)
    (hq:MemLp (restrictPacket q) 2 μ)(a:ℝ):MemLp (residual f q a) 2 μ:=hq.sub (hf.const_mul a)

theorem positive_delay_difference(k:Momentum)(b:ℝ):
    |delayPhase k.1-delayPhase (Real.exp b)|≤|Real.log k.1-b|:=by
  simpa only [Real.exp_log k.2] using delay_lipschitz_log (Real.log k.1) b

theorem scatter_packet_mem {μ:Measure Momentum}{f:ℝ→ℂ}(hf:MemLp (restrictPacket f) 2 μ):
    MemLp (restrictPacket (scatter f)) 2 μ:=by
  have h:Continuous (fun k:Momentum=>reflect k.1):=
    (continuous_iff_continuousAt.mpr fun k=>(reflect_deriv k).continuousAt).comp continuous_subtypeVal
  apply hf.norm.mono' (h.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun k=>by simp [restrictPacket,reflect_unit]

/-- Pointwise two-sided relation between centered observables. -/
theorem centered_comparison {f:ℝ→ℂ}{k:Momentum}(hf:DifferentiableAt ℝ f k.1)(a b:ℝ):
    let d:=delayPhase (Real.exp b)
    let B:=‖residual f (position f) a k‖
    let A:=‖residual (scatter f) (position (scatter f)) (a+2*d) k‖
    let L:=‖residual f (logRead f) b k‖
    A≤B+2*L ∧ B≤A+2*L:=by
  let X:=residual f (position f) a k
  let Y:ℂ:=2*((delayPhase k.1-delayPhase (Real.exp b):ℝ):ℂ)*f k.1
  have h:residual (scatter f) (position (scatter f)) (a+2*delayPhase (Real.exp b)) k=
      reflect k.1*(X+Y):=by
    dsimp [residual,X,Y,scatter];rw [scatter_conjugation hf];push_cast;ring
  have t:residual f (logRead f) b k=((Real.log k.1-b:ℝ):ℂ)*f k.1:=by dsimp [residual,logRead];push_cast;ring
  have bY:‖Y‖≤2*‖residual f (logRead f) b k‖:=by
    rw [t];unfold Y;rw [norm_mul,norm_mul,norm_mul]
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_right (positive_delay_difference k b) (norm_nonneg (f k.1))]
  dsimp only;rw [h,norm_mul,reflect_unit,one_mul]
  change ‖X+Y‖≤‖X‖+_ ∧ ‖X‖≤‖X+Y‖+_
  have rev:‖X‖≤‖X+Y‖+‖Y‖:=by convert norm_sub_le (X+Y) Y using 1;simp
  exact ⟨by linarith [norm_add_le X Y],by linarith⟩

theorem scatter_position_meas {μ:Measure Momentum}{f:ℝ→ℂ}
    (hD:∀k:Momentum,DifferentiableAt ℝ f k.1)
    (hf:MemLp (restrictPacket f) 2 μ)(hQ:MemLp (restrictPacket (position f)) 2 μ):
    AEStronglyMeasurable (restrictPacket (position (scatter f))) μ:=by
  have r:Continuous (fun k:Momentum=>reflect k.1):=
    (continuous_iff_continuousAt.mpr fun k=>(reflect_deriv k).continuousAt).comp continuous_subtypeVal
  have d:Continuous (fun k:Momentum=>(2:ℂ)*(delayPhase k.1:ℂ)):=by
    have c:Continuous delayPhase:=continuous_iff_continuousAt.mpr fun k=>(delayPhase_deriv k).continuousAt
    fun_prop
  have H:=r.aestronglyMeasurable.mul (hQ.aestronglyMeasurable.add (d.aestronglyMeasurable.mul hf.aestronglyMeasurable))
  exact H.congr (.of_forall fun k=>(scatter_conjugation (hD k)).symm)

theorem scatter_position_mem {μ:Measure Momentum}{f:ℝ→ℂ}
    (hD:∀k:Momentum,DifferentiableAt ℝ f k.1)(hf:MemLp (restrictPacket f) 2 μ)
    (hQ:MemLp (restrictPacket (position f)) 2 μ)(hL:MemLp (restrictPacket (logRead f)) 2 μ):
    MemLp (restrictPacket (position (scatter f))) 2 μ:=by
  let a:= -2*delayPhase (Real.exp 0)
  have b:=((residual_mem hf hQ a).norm.add ((residual_mem hf hL 0).norm.const_mul 2))
  apply b.mono' (scatter_position_meas hD hf hQ)
  apply Filter.Eventually.of_forall;intro k
  have H:=(centered_comparison (hD k) a 0).1
  simpa [a,residual,restrictPacket] using H

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.scatter_position_mem
#print axioms LQG.Phenomenology.ClockReturn.WDW.centered_comparison
