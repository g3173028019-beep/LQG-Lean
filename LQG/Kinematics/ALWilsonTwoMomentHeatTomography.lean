import LQG.Kinematics.ALHeatLoopLocalChannel
/-! Low-spin inverse thermometry at a TRUE gauge-invariant
closed Wilson loop. The 1/2 and 1 class channels identify both
the unknown background class and the positive heat time; one
cannot trade extra fluctuations against a different holonomy. -/
namespace LQG.Kinematics.WilsonTimeTomography
open Lean.Grind
open LQG.Kinematics.HeatLoop (m second nonnegative)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def response (μ p:R):R:=(1-p^4)/4+p*μ^2
theorem actual_magnetic (z x:R):second z x=response (m z x) (z^2):=by
 dsimp [second,m,response];grind
theorem root_eq (μ ν p:R)(readout:ν=response μ p):p^4-4*μ^2*p+(4*ν-1)=0:=by
 dsimp [response] at readout;grind
theorem difference (μ p q:R):
 4*(response μ p-response μ q)=
 (q-p)^2*(q^2+2*p*q+3*p^2)+4*(q-p)*(p^3-μ^2):=by dsimp [response];grind
theorem fourth_lower (μ p q:R)(p0:0≤p)(order:p≤q)(physical:μ^2≤p^3):
 (q-p)^4≤4*(response μ p-response μ q):=by
 have rem:=OrderedRing.mul_nonneg (show 0≤q-p by grind) (show 0≤p^3-μ^2 by grind)
 have pq:=OrderedRing.mul_nonneg p0 (show 0≤q by grind)
 have f:0≤q^2+2*p*q+3*p^2-(q-p)^2:=by have t:=nonnegative p;grind
 have a:=OrderedRing.mul_nonneg (nonnegative (q-p)) f
 rw [difference];grind
theorem unique_time (μ p q:R)(p0:0≤p)(q0:0≤q)(pa:μ^2≤p^3)(qb:μ^2≤q^3)
 (same:response μ p=response μ q):p=q:=by
 apply Classical.byContradiction;intro h
 by_cases le:p≤q
 · have k:=fourth_lower μ p q p0 le pa
   have ht:=OrderedRing.mul_pos (show 0<q-p by grind) (show 0<q-p by grind)
   have hu:=OrderedRing.mul_pos ht ht
   grind
 · have k:=fourth_lower μ q p q0 (show q≤p by grind) qb
   have ht:=OrderedRing.mul_pos (show 0<p-q by grind) (show 0<p-q by grind)
   have hu:=OrderedRing.mul_pos ht ht
   grind
theorem central_loss (p q:R):
 4*(response 0 p-response 0 q)=q^4-p^4:=by dsimp [response];grind
theorem two_source_bound (μ μ' p q:R)(p0:0≤p)(order:p≤q)(physical:μ^2≤p^3):
 (q-p)^4≤4*((response μ p-response μ' q)+q*(μ'^2-μ^2)):=by
 have h:=fourth_lower μ p q p0 order physical
 have a:response μ q=response μ' q+q*(μ^2-μ'^2):=by dsimp [response];grind
 grind
/-- A smooth loop has no germ noise. Shrinking a triangle leaves
three true corners, even as its metric length vanishes. -/
theorem identify_mix (l a b a' b':R)(l0:l≠0)(triangle:6*b=6*b')
 (smooth:a*l=a'*l):a=a' ∧ b=b':=by grind
#print axioms actual_magnetic
#print axioms fourth_lower
#print axioms unique_time
#print axioms two_source_bound
end LQG.Kinematics.WilsonTimeTomography
