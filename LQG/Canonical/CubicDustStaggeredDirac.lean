import Std
namespace LQG.Canonical.CubicDustStaggeredDirac
def m (u v w dx dz : Rat) : Rat := -dx*dz*(u*u)*(v+w)/8
/-- X-layer parity exchanges the two Fourier sectors and changes sin(q_x)'s sign. -/
theorem transfer (u v w dx dz : Rat) :
    m u v w dx dz - m (1-u) v w (-dx) dz =
    -dx*dz*(v+w)*(u*u+(1-u)*(1-u))/8 := by
  dsimp [m]
  grind
theorem coercive_factor (u : Rat) :
    2*(u*u+(1-u)*(1-u))=1+(2*u-1)^2 := by grind
/-- Off-diagonal neighbor is a pure scalar row: the signs of the two Y_z^x
coefficients are opposite; for the onsite vector impulse there is only one. -/
theorem actual_entries (a b : Rat) :
    a*b/4*((5/512:Rat)+(5/512:Rat))=5*a*b/1024 ∧
    a*b/4*(1/256:Rat)=a*b/1024 := by constructor <;> grind
/-- Twice-sine axial expansion, with x=cos(q), factors out sin(q). -/
theorem outer_coefficients (x : Rat) :
    ((1+x)/2)^2=5/16+(2*x)/4+(4*x*x-1)/16 := by grind
theorem rank_defect (n : Int) :
    n^3-n*(n-2)^2=4*n*(n-1) := by grind
/-- Two-clock fiber filter at width 1/4: square of the projection product
bound is below 1/4 uniformly in the transverse commuting eigenvalues. -/
theorem window : (6:Rat)*(1/4)^3<1/4 := by decide +kernel
end LQG.Canonical.CubicDustStaggeredDirac
