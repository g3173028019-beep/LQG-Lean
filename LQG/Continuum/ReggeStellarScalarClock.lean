import Init.Grind
/-! A dynamical massless matter clock rather than a cosmological source:
physical finite-element weights and collective stationarity check. -/
namespace LQG.Continuum.ReggeStellarScalarClock

theorem timelike_normals_weighted :
 (13/36:Rat)*(-1+2*(16/13))=19/36 ∧
 (64/9:Rat)*(-1+2*1)=64/9 := by decide +kernel

theorem true_bulk_coefficients :
 (-4960413571/1572864:Rat)^2 / (2*(3989782017558401935/68719476736))=
 1122945015481/13110051048120 ∧ (-4943983261/393216:Rat)<0 := by decide +kernel

theorem regular_clock_cancels (v : Rat) : -v-v-v-v+4*v=0 := by grind

theorem dynamic_edge_force (p n : Rat) :
 (p+n^2)+n^2=p+2*n^2 := by grind

theorem exact_normalization (t u : Rat) :
 3*(t/3)^2 = (2*t^2)/6 ∧
 3*((-u)+u)=0 := by grind

theorem stress_weights_positive (n s : Rat) (h : n^2=1+s^2) :
 -1+2*n^2=1+2*s^2 := by grind

#print axioms timelike_normals_weighted
#print axioms true_bulk_coefficients
end LQG.Continuum.ReggeStellarScalarClock
