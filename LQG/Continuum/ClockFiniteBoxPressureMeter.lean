import LQG.Continuum.ClockAdjacentScalePressure
/-! Turn the nearby-box readout into a pressure interval which can
actually be evaluated without the infinite-volume subtraction. f and g
are the bare observed densities of B and 2B. Any target T can use the
same two samples, with the *same* unknown bulk p. -/
namespace LQG.Continuum.ClockPressureReadout
open Std Lean.Grind
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem bare_double_density {V p f g G S:R}(Vp:0<V)
 (anchor:G=V*(f-p))(observed:S=16*V*(f-g))
 (trap:G≤S ∧ S≤16*G):
 16*g-15*f≤p ∧ p≤g:=by
 have pos:∀x:R,0<x→0<V*x:=fun x xp=>OrderedRing.mul_pos Vp xp
 have lo:=pos (16*g-15*f-p)
 have hi:=pos (p-g)
 grind
/-- For an arbitrary ordered four-dimensional rectangular target, put
d=V_target/V_reference, L=log Zraw(T)−d log Zraw(B).
Return two bounds on the *actual* absolute compensated answer:
16·L+d·S ≤16·log Zcomp(T) and log Zcomp(T) ≤L+d·S. -/
theorem target_meter {d S G L A:R}(dp:0≤d)(split:A=L+d*G)
 (trap:G≤S ∧ S≤16*G):
 16*L+d*S≤16*A ∧ A≤L+d*S:=by
 have low:=OrderedRing.mul_le_mul_of_nonneg_left trap.2 dp
 have high:=OrderedRing.mul_le_mul_of_nonneg_left trap.1 dp;grind
/-- No units are lost when reporting the width. With two independent
bounding experiments nonoverlap is an immediate consistency check on
a putative common bulk normalization; overlapping is only necessary. -/
theorem cross_measurements {d e S T U V A:R}(d0:0≤d)(e0:0≤e)
 {G J:R}(first:A=U+d*G)(second:A=V+e*J)
 (one:G≤S ∧ S≤16*G)(two:J≤T ∧ T≤16*J):
 16*U+d*S≤16*(V+e*T) ∧ 16*V+e*T≤16*(U+d*S):=by
 have X:=target_meter d0 first one;have Y:=target_meter e0 second two
 have pos:0<(1:R):=OrderedRing.zero_lt_one
 have m:0≤(16:R):=by grind
 have lo:=OrderedRing.mul_le_mul_of_nonneg_left X.2 m
 have other:=OrderedRing.mul_le_mul_of_nonneg_left Y.2 m;grind
#print axioms bare_double_density
#print axioms target_meter
#print axioms cross_measurements
end LQG.Continuum.ClockPressureReadout
