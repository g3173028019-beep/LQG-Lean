import Lean
namespace LQG.SpinFoam.MacroUnmarkedSpectralConstraint
open Lean.Grind

/-- Cleared pointwise spectral inequality
    (1+q) * 1_(lambda >= q) <= 1+lambda on [-1,1]. -/
theorem spectralIndicator (S q x : Int) (hx : -S≤x) :
    (S+q)*(if q≤x then 1 else 0)-S≤x := by
  split <;> simp_all <;> omega

/-- Compression-pressure necessity with a common scalar calibration. -/
theorem pressureCleared (scale a err q eps : Int)
    (h : (a-err)*(scale+q)≤scale*(scale+eps)) :
    (a-err)*(scale+q)-scale^2≤scale*eps := by
  have hh : scale*(scale+eps)=scale^2+scale*eps := by grind only
  omega

/-- A positive spectral contribution must be balanced by a negative one
    if the normalized one-step compression is small. -/
theorem signCompensation (mean pos neg near eps : Int)
    (h : mean=pos-neg) (hp : near≤pos) (hm : mean≤eps) :
    near-eps≤neg := by omega

#print axioms spectralIndicator
#print axioms pressureCleared
end LQG.SpinFoam.MacroUnmarkedSpectralConstraint
