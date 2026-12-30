import LQG.Phenomenology.SolvableClockEqualTime
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-! # Positive-frequency multiplication on the actual folded physical measure
Use the proved spectral weight w(k) dk on k>0 rather than Lebesgue L² on
the whole line. The group law and isometry follow from the spectral
phase with no family of time-dependent orbit data as a premise. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dirichlet LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb
open Complex Real MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

abbrev Spe:=Lp ℂ 2 physicalMeasure
private theorem phaseBound (s:ℝ):MemLp (branch s) ⊤ physicalMeasure:=
  memLp_top_of_bound ((continuous_iff_continuousAt.mpr (fun k=>(branch_analytic s k trivial).continuousAt)).aestronglyMeasurable) 1 (Eventually.of_forall fun k=>(unit_branch s k).le)
private def phase (s:ℝ):Lp ℂ ⊤ physicalMeasure:=(phaseBound s).toLp _
private def twistLin (s:ℝ):Spe→ₗ[ℂ]Spe:=(ContinuousLinearMap.mul ℂ ℂ).holderₗ physicalMeasure ⊤ 2 2 (phase s)

theorem twistLin_ae (s:ℝ)(f:Spe):(twistLin s f:ℝ→ℂ)=ᵐ[physicalMeasure]fun k=>branch s k*f k:=by
  have H:=(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) (phase s) f
  filter_upwards [H,(phaseBound s).coeFn_toLp] with k hk hph
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 (phase s) f) k=_
  rw [hk];change phase s k*f k=_;rw [show phase s k=branch s k from hph]

def twist (s:ℝ):Spe→ₗᵢ[ℂ]Spe where
  toLinearMap:=twistLin s
  norm_map' f:=by
    apply Lp.norm_eq_norm_of_ae_eq;filter_upwards [twistLin_ae s f] with k hk
    rw [hk,norm_mul,unit_branch,one_mul]

theorem twist_add (s t:ℝ)(f:Spe):twist s (twist t f)=twist (s+t) f:=by
  apply Lp.ext;filter_upwards [twistLin_ae s (twist t f),twistLin_ae t f,twistLin_ae (s+t) f] with k hs ht hu
  change twistLin s (twist t f) k=twistLin (s+t) f k;rw [hs,hu];change _*twistLin t f k=_;rw [ht,←mul_assoc]
  congr 1;unfold branch;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem twist_zero (f:Spe):twist 0 f=f:=by
  apply Lp.ext;filter_upwards [twistLin_ae 0 f] with k hk
  change twistLin 0 f k=f k;rw [hk];simp [branch]

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.twist_add
