import LQG.Continuum.ReggePolarizedImpulseTrain
/-! Exact focusing and sharp lattice-error diagnostics for crossed
impulses. The negative expansion/caustic advance is physical; an
apparent rotation in velocity coordinates is not a twist of an
initially hypersurface-orthogonal congruence. -/
namespace LQG.Continuum.NullWaveTrain
open Std Lean.Grind
variable {R:Type}[CommRing R]
def spreadVel (a b L H:R)(x:Vec R):Ray R:=free H (pair a 0 0 b L ⟨x,⟨0,0⟩⟩)
def screenCurlNumerator (f g:Ray R):R:=
 (-f.v.x*g.p.x+g.v.x*f.p.x)-(f.v.y*g.p.y-g.v.y*f.p.y)
theorem wronskian_is_curl (f g:Ray R):screenCurlNumerator f g=omega f g:=by
 unfold omega dot screenCurlNumerator;grind
/-- At nonzero beam area this numerator divided by the beam area
is the off-diagonal antisymmetric part of V X^{-1}. No inverse is
formed at a caustic. Zero holds even if the pulse-order signal does not. -/
theorem twist_free (a b L H:R)(x y:Vec R):
 screenCurlNumerator (spreadVel a b L H x) (spreadVel a b L H y)=0:=by
 rw [wronskian_is_curl,spreadVel,spreadVel,travel_symplectic,actual_wronskian]
 unfold omega dot;grind
theorem focus_loss (a b L H K:R):
 beamArea a b L H-beamArea a b L K=(K-H)*
   (a^2*(2*L+H+K)+b^2*(1-a^2*L^2)*(H+K)):=by
 rw [caustic_polynomial,caustic_polynomial];grind
section ordered
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem inside {a L:R}(a0:0<a)(l0:0≤L)(first:a*L<1):
 0<1-a^2*L^2:=by
 have p:=OrderedRing.mul_nonneg (show 0≤a by grind) l0
 have one:0<(1:R):=OrderedRing.zero_lt_one
 have q:=OrderedRing.mul_pos (show 0<1-a*L by grind) (show 0<1+a*L by grind)
 grind
theorem area_strict {a b L H K:R}(a0:0<a)(l0:0≤L)(first:a*L<1)(h0:0≤H)(later:H<K):
 beamArea a b L K<beamArea a b L H:=by
 have ap:=OrderedRing.sq_pos (show a≠0 by grind)
 have bp:0≤b^2:=OrderedRing.sq_nonneg
 have c:=inside a0 l0 first
 have x:=OrderedRing.mul_pos ap (show 0<2*L+H+K by grind)
 have y:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg bp (show 0≤1-a^2*L^2 by grind))
    (show 0≤H+K by grind)
 have p:=OrderedRing.mul_pos (show 0<K-H by grind) (show 0<a^2*(2*L+H+K)+b^2*(1-a^2*L^2)*(H+K) by grind)
 have eq:=focus_loss a b L H K;grind
theorem focus_bracket {a b L H:R}(a0:0<a)(bn:b≠0)(l0:0≤L)(first:a*L<1)
 (old:0<H)(unperturbed:a*(L+H)=1):
 0<beamArea a b L 0 ∧ beamArea a b L H<0:=by
 have c:=inside a0 l0 first
 have u:=OrderedRing.sq_pos bn
 have v:=OrderedRing.sq_pos (show H≠0 by grind)
 have p:=OrderedRing.mul_pos (OrderedRing.mul_pos u v) c
 have square:a^2*(L+H)^2=(1:R):=by rw [←CommSemiring.mul_pow,unperturbed];grind
 constructor
 · rw [caustic_polynomial];grind
 · rw [caustic_polynomial,square];grind
/-- Uniform O(h) transfer without aligning both cell partitions: use
one upper tolerance for each reference, either one-sided choice works
at the crease. No derivatives of the microscopic sawtooth assumed. -/
theorem propagated_component {e f d b L ε η:R}(E:0≤ε)(D:0≤η)(l:0≤L)(bp:0≤b)
 (h1: -ε≤e ∧ e≤ε)(h2: -ε≤f ∧ f≤ε)(h3: -η≤d ∧ d≤η):
 let err:=e+L*b*f+d;let lim:=ε+L*b*ε+η;
 -lim≤err ∧ err≤lim:=by
 have p:=OrderedRing.mul_nonneg l bp
 have lo:=OrderedRing.mul_le_mul_of_nonneg_left h2.1 p
 have hi:=OrderedRing.mul_le_mul_of_nonneg_left h2.2 p
 dsimp only;grind
end ordered
#print axioms twist_free
#print axioms area_strict
#print axioms focus_bracket
#print axioms propagated_component
end LQG.Continuum.NullWaveTrain
