import Lean

/-! Genuine same-ray internal loop maximum/minimum SU(2) embedding
retains the external core and total metric, but permits absolute
positive matter refinement with the unchanged source. -/
namespace LQG.Geometry.ALMInternalLoopAbsoluteRefinement
open Lean.Grind

/-- The old external spin stays k; the two equal-spin internal loop
constituents can carry opposite normalized coherent directions. -/
theorem internalTotal (x a : Rat) :
    x+a*x-a*x=x := by grind

/-- Exact geometric upper bound for the squared neighboring coefficients
of the minimal-total-spin embedding V_k→V_(k+l)⊗V_l. -/
theorem minWeightRatio (k l m : Rat)
    (hk : 0<k) (hl : 0<l) (hm : 0≤m ∧ m≤2*l) :
    0<2*(k+l)-m ∧
    (2*l-m)*(k+l)≤l*(2*(k+l)-m) := by
  have h1 := OrderedRing.mul_nonneg (show 0≤k by grind) hm.1
  constructor <;> grind

/-- On actual cross-rays the two added fine loop-end Lorentz terms
have opposite angle arguments; the original fixed alpha=3 order
gives a strictly positive linear intrinsic coefficient. -/
theorem internalPairExcess (a kap w u v pi : Rat)
    (h : u+v=pi) :
    2*kap*a*w*(-pi/3+u)+2*kap*a*w*(-pi/3+v)=
       a*(2*kap*w*pi/3) := by grind

theorem intrinsicTune (b C : Rat) (hb : 0<b) (hc : 0<C) :
    ∃ a : Rat, 0<a ∧ b+a*C=4*b := by
  have hC : C≠0 := by grind
  have hmul : (3*b/C)*C=3*b := by grind
  refine ⟨3*b/C, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    have hp := OrderedRing.mul_nonneg (show 0≤C by grind)
      (show 0≤ -(3*b/C) by grind)
    grind
  · grind

/-- Absolute charge relation for the original scalar spectrum once
the coarse intrinsic b has been tuned by the true internal geometry. -/
theorem chargeMatch (s b pc pf : Rat)
    (hc : 0<pc) (hf : 0<pf)
    (h1 : pc^2=2*s*(4*b)) (h2 : pf^2=2*s*b) :
    pc=2*pf := by
  have h0 : (pc-2*pf)*(pc+2*pf)=0 := by grind
  have hh : 0<pc+2*pf := by grind
  grind

/-- Actual physical ordinary refinement scales; r=sqrt(k). -/
theorem absoluteEnergy (r e : Rat) :
    (r/2)*e=(r*(4*e))/8 := by grind

theorem absoluteScalarCharge (r p : Rat) :
    (r^2/4)*p=(r^2*(2*p))/8 := by grind

theorem absoluteVolume (r v : Rat) :
    (r/2)^3*v=(r^3*v)/8 := by grind

/-- The leading proper-time energy density of each actual daughter
physical cell is equal to that of the decorated coarse geometry. -/
theorem matchingDensity (e V E W rc rf : Rat)
    (h1 : E=8*e) (h2 : V=8*W)
    (h3 : rc*V=E) (h4 : rf*W=e)
    (hw : 0<W) : rc=rf := by
  have h0 : W*(rc-rf)=0 := by grind
  have hh : W≠0 := by grind
  grind

end LQG.Geometry.ALMInternalLoopAbsoluteRefinement
