import Std
namespace LQG.Canonical.CubicDustUntiltedBranch
/-- Second harmonic of the skew-period-six cell has a nonpositive Gram
block, while the fundamental contains the rapid real branch. -/
theorem second_harmonic (l m : Rat) :
    -2025*l^2/2+2025*l*m-2025*m^2/2 = -2025*(l-m)^2/2 := by grind
theorem z_flux_coupling (r : Rat) (h : r≤14) : -2757+159*r<0 := by grind
/-- Quartic Y gives this leading q^8 Gram in the oblique direction
q=(s,2s,0). Its unique positive eigendirection is (1,-1,0). -/
def smallGram (l m n : Rat) : Rat := -2*l^2-5*l*m-2*m^2-9*n^2/16
theorem resolved_gain : smallGram 1 (-1) 0=1 := by decide +kernel
theorem resolved_split (u v n : Rat) :
    smallGram (u+v) (v-u) n=u^2-9*v^2-9*n^2/16 := by unfold smallGram; grind
/-- A diagonal coframe and axis-aligned clover have zero vector cross
component; applies for every amplitude of the transverse z-flux. -/
theorem initial_cross (a b c x y z : Rat) :
    (a*0-0*x)+(0*b-y*0)+(c*0-0*z)=0 := by grind
end LQG.Canonical.CubicDustUntiltedBranch