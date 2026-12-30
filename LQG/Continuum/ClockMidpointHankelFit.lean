import LQG.Continuum.ClockTwoNodeMidpoint
/-! Moment-only fit for the actual half-clock envelope. The normal
equations minimize the directly measured quadratic residual W, not
a heuristic fit to a correlator. D2*W = det(H3) exactly, so if three-
by-three Hankel rank drops at nondegenerate D2, a previously unmeasured
half-time value is determined by five signed integer-time measurements. -/
namespace LQG.Continuum.ClockMidpointFit
open Std Lean.Grind SpectralTail ClockMidpoint
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def D2 (a b c:R):R:=a*c-b^2
def D3 (a b c d e:R):R:=a*c*e+2*b*c*d-c^3-a*d^2-b^2*e
def W (a b c d e u v:R):R:=e-2*u*d+(u^2+2*v)*c-2*u*v*b+v^2*a
def Q0 (a b c u v:R):R:=c-u*b+v*a
def Q1 (b c d u v:R):R:=d-u*c+v*b
theorem exact_residual (a b c d e u v:R):
 D2 a b c * W a b c d e u v - D3 a b c d e=
 c*(Q0 a b c u v)^2-2*b*(Q0 a b c u v)*(Q1 b c d u v)+a*(Q1 b c d u v)^2:=by
 unfold D2 D3 W Q0 Q1;grind
theorem objective_shift (a b c d e u v h k:R)(q0:Q0 a b c u v=0)(q1:Q1 b c d u v=0):
 W a b c d e (u+h) (v+k)-W a b c d e u v=c*h^2-2*b*h*k+a*k^2:=by
 have E:W a b c d e (u+h) (v+k)-W a b c d e u v=
 c*h^2-2*b*h*k+a*k^2-2*h*Q1 b c d u v+2*k*Q0 a b c u v:=by unfold W Q0 Q1;grind
 rw [E,q0,q1];grind
private theorem quad_pos (L:List R)(h k:R):
 0≤totalPower 6 L*h^2-2*totalPower 4 L*h*k+totalPower 2 L*k^2:=by
 induction L with
 | nil=>simp only [totalPower];grind
 | cons y l ih=>
  have sq:0≤(h*y^2-k)^2:=OrderedRing.sq_nonneg
  have w:=OrderedRing.mul_nonneg (show 0≤y^2 from OrderedRing.sq_nonneg) sq
  simp only [totalPower];grind
theorem fit_is_minimal (L:List R)(u v:R)
 (a:Q0 (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) u v=0)
 (b:Q1 (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) u v=0)(up vp:R):
 let T:=fun i=>totalPower i L
 W (T 2) (T 4) (T 6) (T 8) (T 10) u v≤W (T 2) (T 4) (T 6) (T 8) (T 10) up vp:=by
 dsimp only
 have eq:=objective_shift _ _ _ _ (totalPower 10 L) u v (up-u) (vp-v) a b
 have p:=quad_pos L (up-u) (vp-v)
 have H:u+(up-u)=up:=by grind
 have K:v+(vp-v)=vp:=by grind
 rw [H,K] at eq;grind
theorem gram_window (L:List R)(s p u v:R)(sp:0≤s)(pp:0≤p)(pos:∀x∈L,0≤x)
 (sumu:s^2=u+2*p)(product:p^2=v)
 (q0:Q0 (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) u v=0)
 (q1:Q1 (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) u v=0):
 let T:=fun i=>totalPower i L
 let det:=D2 (T 2) (T 4) (T 6)
 let gap:=model s p (T 2) (T 4) (T 6) (T 8)-scale s p*(T 3)
 0≤det→0≤gap ∧ det*(p^2*gap)≤(p+s^2)*D3 (T 2) (T 4) (T 6) (T 8) (T 10):=by
 dsimp only;intro D
 have h:=measured L s p sp pp pos
 have a:width s p (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) (totalPower 10 L)=
  W (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) (totalPower 10 L) u v:=by
   unfold width W;rw [sumu,product];grind
 have eq:=exact_residual (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) (totalPower 10 L) u v
 rw [q0,q1] at eq
 have b:=OrderedRing.mul_le_mul_of_nonneg_left h.2 D
 rw [a] at b
 have eq':D2 (totalPower 2 L) (totalPower 4 L) (totalPower 6 L)*
  W (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) (totalPower 10 L) u v=
  D3 (totalPower 2 L) (totalPower 4 L) (totalPower 6 L) (totalPower 8 L) (totalPower 10 L):=by grind
 rw [←eq'];exact ⟨h.1,by grind⟩
#print axioms exact_residual
#print axioms gram_window
end LQG.Continuum.ClockMidpointFit
