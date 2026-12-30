import Init.Grind
/-! Algebraic readouts of the actual static warped Regge–lapse geometry.
The Israel/holonomy measures and their passage to the continuum are
proved analytically in the accompanying note, not by definitional labels. -/
namespace LQG.Continuum.ReggeStaticTidal
/-- In the warped orthonormal frame of dR²/A+R²dΩ²−A dt², these are
R_0r0r, R_0θ0θ, R_rθrθ and R_θφθφ, with x=M/R³ and u=Q²/R⁴. -/
def tRad (x u : Rat) : Rat := -2*x+3*u
def tAng (x u : Rat) : Rat := x-u
def sRad (x u : Rat) : Rat := -x+u
def sAng (x u : Rat) : Rat := 2*x-u

theorem actual_trace (x u : Rat) :
 tRad x u+2*tAng x u=u ∧
 -tRad x u+2*sRad x u= -u ∧
 -tAng x u+sRad x u+sAng x u=u := by
 simp [tRad,tAng,sRad,sAng]; grind

theorem full_tidal_norm (x u : Rat) :
 4*((tRad x u)^2+2*(tAng x u)^2+2*(sRad x u)^2+(sAng x u)^2)
 =48*x^2-96*x*u+56*u^2 := by
 simp [tRad,tAng,sRad,sAng]; grind

theorem weyl_and_electric_ricci (x u : Rat) :
 48*(x-u)^2+2*(4*u^2)=48*x^2-96*x*u+56*u^2 := by grind

/-- A timelike face has only K_tt=−N j in the jump of its second
fundamental form, [K]=j/N. No induced tt surface Einstein source. -/
theorem israel_time_cancels (N j : Rat) (hN : N ≠ 0) :
 -N*j-(-N^2)*(j/N)=0 := by grind

/-- Null-coordinate Rindler chart U=R exp(κt), V=R exp(−κt):
dU dV, with opposite logarithmic increments, gives exactly the flat
two-dimensional radial-time Lorentzian form. -/
theorem true_boost_chart (dR kRdt : Rat) :
 (dR+kRdt)*(dR-kRdt)=dR^2-kRdt^2 := by grind

#print axioms full_tidal_norm
#print axioms israel_time_cancels
end LQG.Continuum.ReggeStaticTidal
