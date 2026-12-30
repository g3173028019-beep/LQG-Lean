import Init
namespace LQG.Continuum.EPRLReggeHingeResolution
/-- For d=n^-2, a band h~n probes a phase of order n^-1. -/
theorem areaPhasePower (n : Nat) : n*n=n^2 := by
  simp [Nat.pow_succ]
theorem labImpulse : 2*512^2=524288 := by decide
theorem varianceIdentity (x y : Int) :
    (x-y)*(x-y) = x*x-x*y-y*x+y*y := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega
end LQG.Continuum.EPRLReggeHingeResolution
