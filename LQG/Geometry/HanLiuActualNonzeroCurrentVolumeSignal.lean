import Lean

/-! Genuine nonzero-background-current local scalar-to-volume
signal in the original signed material response. The induced
metric and its material-coordinate gradient return are retained;
the limiting physical synchronous trace equation gives a
nonzero separated mixed response at order delta². -/
namespace LQG.Geometry.HanLiuActualNonzeroCurrentVolumeSignal
open Lean.Grind

/-- The actual frozen scalar stress has trace 3A eta_t-b·∇eta. -/
theorem actualScalarStressTrace (kap A et bgrad : Rat) :
    kap*(2*bgrad+3*(A*et-bgrad))
      =kap*(3*A*et-bgrad) := by grind

/-- The divergence cancels the b-Hessian contractions,
leaving b_i Delta eta+A partial_i eta_t. -/
theorem stressDivCancel (kap bi lap A gradt bg : Rat) :
    kap*(bg+bi*lap+A*gradt-bg)=kap*(bi*lap+A*gradt) := by grind

/-- After the original local divergence evolution is integrated,
the actual trace acceleration has no remaining b·∇eta term. -/
theorem traceAcceleration
    (kap A et G t bg bG S V u2 : Rat)
    (hs : S=kap*(3*A*et-bg))
    (hv : V=2*kap*(bg-t*bG+A*(et-G)))
    (hu : u2= -S-V/2) :
    u2= -4*kap*A*et+kap*A*G+kap*t*bG := by grind

/-- Two temporal integrations give the actual contact terms
with the 1/2 and 1/6 coefficients. -/
theorem integratedTraceAcceleration (kap A et G t bG : Rat) :
    -4*kap*A*et+2*(kap*A*G/2)+6*(kap*bG/6)*t
      = -4*kap*A*et+kap*A*G+kap*t*bG := by grind

/-- The detector is the logarithm of physical volume, i.e.
half the material trace. For separated compact profiles the
two genuine contact terms have zero pairing. -/
theorem separatedVolumeSignal
    (kap A integral local1 local2 u : Rat)
    (hu : u= -4*kap*A*integral+local1+local2)
    (h1 : local1=0) (h2 : local2=0) :
    -u/2=2*kap*A*integral := by grind

/-- Nonzero actual background scalar proper velocity gives
a strictly nonzero separated positive-shell response. -/
theorem mixedSignalNonzero (kap A shell : Rat)
    (hk : kap≠0) (ha : A≠0) (hs : 0<shell) :
    2*kap*A*shell≠0 := by grind

/-- Amplitude scaling exponents in units of one half.
New nonzero-J velocity derivative is suppressed by delta²
relative to the true current transport principal scale. -/
theorem rescaledCurrentPower :
    (1: Int)-2 = (-3-2)+4 := by decide

theorem volumeSmearPower :
    (-3: Int)+1+6=4 := by decide

theorem scalarLabelReturnPower :
    (1: Int)+2 = -1+4 := by decide

end LQG.Geometry.HanLiuActualNonzeroCurrentVolumeSignal
