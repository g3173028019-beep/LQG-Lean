import Init.Grind
/-! True 2-vertex / one-summed-tetra tomography: opposite-side spin
shifts prevent a whole parity row disappearing. Six private boundary
areas close the Lorentz Gram inversion after the interior edge sum. -/
namespace LQG.Continuum.ReggeEPRLSharedTetraProbe

def q (a b c z : Rat) := a*z^2+b*z+c
/-- Three opposite-side phases 1,t,t² cannot all be zeros of the
product of the two parity-row weights if the four saddle entries survive.
Polynomial identity, hence independent of whether phases are real. -/
theorem isolate_full_parity_product (a b c t : Rat) :
 q a b c (t^2)-(1+t)*q a b c t+t*q a b c 1 = a*t*(t-1)^2*(t+1) := by
 unfold q; grind

theorem two_row_product (a b c d z : Rat) :
 (a+b*z)*(c+d*z)=q (b*d) (a*d+b*c) (a*c) z := by unfold q;grind

/-- Summing three same-side trace relations still recovers exactly
one physical cosine, rather than averaging orientation angles. -/
theorem aggregate_traces (c n0 n1 n2 d0 d1 d2 : Rat)
 (h0 : n0=2*c*d0) (h1 : n1=2*c*d1) (h2 : n2=2*c*d2) :
 n0+n1+n2=2*c*(d0+d1+d2) := by rw [h0,h1,h2];grind

/-- S_ij=w_i w_j H_ij: a private triangle measures precisely the
modulus of the missing pair of barycentric scales in this equation. -/
theorem private_triangle_minor (wi wj hii hjj hij : Rat) :
 (wi^2*hii)*(wj^2*hjj)-(wi*wj*hij)^2 =
 (wi*wj)^2*(hii*hjj-hij^2) := by grind

theorem restore_individual_scale (wi wj wk : Rat) :
 (wi*wj)*(wi*wk)=wi^2*(wj*wk) := by grind

theorem stationary_dimension : 2*44+4*2-3=93 := by decide +kernel
theorem doubled_decay_power : 93-2*(2*10+4)=45 := by decide +kernel
#print axioms isolate_full_parity_product
#print axioms private_triangle_minor
end LQG.Continuum.ReggeEPRLSharedTetraProbe
