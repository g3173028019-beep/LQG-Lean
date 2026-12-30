import Lean

/-! Exact finite polynomial identities for the two-time full-volume history.
The characteristic and Fock comparison themselves are functional-analytic. -/
namespace LQG.Geometry.HLLActualPhysicalVolumeHistory

def cumul (s t u v : Int) : Int :=
  s^2*(u-1) + t^2*(v-1) + s*t*(u-1)*(v-1)

/-- The three ordered Weyl factors have coefficients s,t-s,-t and local
phases 1,u,uv. The factor of two clears the diagonal Gaussian half. -/
theorem orderedThree (s t u v : Int) :
    -(s^2+(t-s)^2+t^2+
       2*(s*(t-s)*u-s*t*(u*v)-(t-s)*t*v)) = 2*cumul s t u v := by
  unfold cumul
  grind

theorem ordinaryMarginals (s t u v : Int) :
    cumul s t u 1=s^2*(u-1) ∧ cumul s t 1 v=t^2*(v-1) := by
  unfold cumul
  grind

/-- With v=0 the cumulant is affine in u; its slope multiplies the
constant exponential in the (earlier one, later zero) coefficient. -/
theorem earlierOneLaterZeroSlope (s t u : Int) :
    cumul s t u 0-cumul s t 0 0=u*s*(s-t) ∧
    cumul s t 0 0= -(s^2+t^2-s*t) := by
  unfold cumul
  grind

theorem slopeStrictlyNegative (s t : Int) (hs : 0<s) (hst : s<t) :
    s*(s-t)<0 := Int.mul_neg_of_pos_of_neg hs (by omega)

def echoNorm (s d re im : Int) : Int := (s*re+d)^2 + (s*im)^2

theorem oppositePhaseEcho (s : Int) : echoNorm s s (-1) 0=0 := by
  unfold echoNorm
  grind

theorem noPulseEnhancement (s : Int) : echoNorm s s 1 0=4*s^2 := by
  unfold echoNorm
  grind

end LQG.Geometry.HLLActualPhysicalVolumeHistory
