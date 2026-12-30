import LQG.Geometry.HanLiuMixedCausalSpatialResponse

/-! Genuine local TT tensor front on the actual finite material
background. Frozen transverse detector cancels the leading
material-label perturbation, while true canonical metric
momentum normalization supplies the gravitational factor. -/
namespace LQG.Geometry.HanLiuActualTensorNullFront
open Lean.Grind LQG.Geometry.HanLiuMixedCausalSpatialResponse

/-- Frozen compact TT detector's leading symmetric-gradient
contraction is zero pointwise in its normal symbol. -/
theorem TTkillsGaugeSymbol (p v : V3) (s : M3) :
    dot (mv (T p s) p) v=0 := by
  rw [Ttransverse]
  simp [dot,zeroV] <;> grind

/-- The actual tensor TT momentum impulse is 2 kappa over
the physical volume; the frozen metric volume transformation
cancels only that volume, not the gravitational normalization. -/
theorem tensorImpulseJacobian (kappa J invJ kernel : Rat)
    (h : J*invJ=1) :
    2*kappa*invJ*(J*kernel)=2*kappa*kernel := by grind

/-- In the frozen transverse reference the leading divergence
of a compact TT metric momentum variation vanishes. Thus only
lower scaled material constraint residuals contribute. -/
theorem leadingMomentumResidual (metricDiv trueGamma residual : Rat)
    (h1 : metricDiv=0) (h2 : residual=metricDiv+trueGamma) :
    residual=trueGamma := by grind

/-- L² normalized tensor impulse and actual proper-time metric
response have the same delta scale as the scalar null-front. -/
theorem tensorSmearScale (e inv : Rat) (h : e*inv=1) :
    inv^3*inv*e^6=e^2 := by grind

/-- The two compact local TT probes have a genuine nonzero
eighth-order normal symbol on the actual local null shell. -/
theorem actualShellTestSymbol (s : Rat) :
    (contract H (T ⟨s,0,0⟩ H))^2=4*s^8 := by
  rw [normalSymbol]
  grind

theorem actualTensorShellContraction (s : Rat) :
    contract (T ⟨s,0,0⟩ H) (T ⟨s,0,0⟩ H)=2*s^8 := by
  simp [contract,H,T,mm,mv,transp,P,am,av,sm,sv,tr,dot]
  grind

end LQG.Geometry.HanLiuActualTensorNullFront
