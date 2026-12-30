import LQG.Canonical.VarALProductPole
/-! Feed the real transverse child directions and independently
measured abstract-graph kink weights into the diagnostic. No freely
chosen slope discrepancy floor and no assertion that an individual
one of the six ordered measurements equals its mean. -/
namespace LQG.Canonical.VarReadout.ALSource
open Lean.Grind Std Reg Cofactor
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def trueSlope(e c t p q:R):R:=t*(p+e^2*(q-c*p))
theorem ordered_measurements (e d K X lp lc:R)(F p Z:Ray→R)(F0:R)(Y c l t:Ray→Ray→R)
    (W wp:Ray→Fin 6→R)(w:Ray→Ray→Fin 6→R)
    (ep:0<e)(ec:4*e≤1)(dp:0<d)(dc:4*d≤1)(K1:1≤K)(l0:0≤lp)(c0:0≤lc)
    (Fh:∀i,box (F i) K)(Fz:box F0 K)(P:∀i,box (p i) K)
    (wo:∀i j,Reading e (W i j))(wi:∀i j k,Reading d (w i j k))(w0:∀i j,Reading d (wp i j))
    (cb:∀i j,box (c i j) 1)(lpos:∀i j,0<l i j)(norm:∀i j,(l i j)^2=1+(e^2)^2*(1-(c i j)^2))
    (unit:∀i j,l i j*t i j=1)
    (s2:∀i j,d*Y i j=wm (w i j)*(F i+d*trueSlope e (c i j) (t i j) (p i) (p j))-F i)
    (s1:∀i,d*Z i=wm (wp i)*(F0+d*p i)-F0)
    (actual:X=lc*four (fun i=> wm (W i)*four (Y i))-4*lp*four Z):
   box (X-4*(lc-lp)*four p) (lc*K^2*(1248*d+336*e^2)+624*lp*K*d):=by
  have se:0≤e^2:=OrderedRing.sq_nonneg
  have k0:0≤K:=by grind
  have cap:=OrderedRing.mul_nonneg (show 0≤1-4*e by grind) (show 0≤1+4*e by grind)
  have ks:=OrderedRing.mul_nonneg k0 (show 0≤1-4*e^2 by grind)
  have a(i j):=projected_slope (e^2) K (c i j) (l i j) (t i j) (p i) (p j) se k0
        (cb i j) (lpos i j) (norm i j) (unit i j) (P i) (P j)
  have amplitude(i j):box (trueSlope e (c i j) (t i j) (p i) (p j)) (2*K):=by
    have r:=addBox (a i j) (P i);unfold trueSlope box at *;grind
  exact mass_error e d K X lp lc F p Z F0 Y (fun i j=>trueSlope e (c i j) (t i j) (p i) (p j))
    W wp w ep ec dp dc K1 l0 c0 Fh Fz P wo wi w0 a amplitude s2 s1 actual

def propSum (f:Nat→R):Nat→R|0=>0|n+1=>propSum f n+f n
def countR :Nat→R|0=>0|n+1=>countR n+1
/-- Finite first-stage propagation channels have a contracting-pair
weight O(e²) and bounded magnetic/geometric data after the ordered
inner limit. Such channels cannot cancel a nonzero constant residue. -/
theorem propagating (e C D:R)(W A:Nat→R)(n:Nat)(w:∀j,j<n→box (W j) (C*e^2))
   (am:∀j,j<n→box (A j) D):box (propSum (fun j=>W j*A j) n) (countR n*C*D*e^2):=by
   induction n with
   | zero=>simp only [propSum,countR];unfold box;grind
   | succ n ih=>
      have h:=ih (fun j l=>w j (by omega)) (fun j l=>am j (by omega))
      have v:=mulBox (w n (by omega)) (am n (by omega))
      have g:=addBox h v
      dsimp only [propSum,countR];unfold box at *;grind

/-- A single global retune of the parent subtraction does not fix the
problem: the one-H limit on a constant test requires θ=1, whereas
the two-H residue on the affine test requires lc=θ lp. -/
theorem no_constant_subtraction(lp lc theta:R)(pr:0<lp)(cube:lc^3=2*lp^3):
    ¬(1-theta=0 ∧ lc-theta*lp=0):=by
  intro h;have eq:theta=1:=by grind
  have x:lc=lp:=by grind
  have p:=OrderedRing.mul_pos (OrderedRing.mul_pos pr pr) pr
  rw [x] at cube;grind
#print axioms ordered_measurements
#print axioms propagating
#print axioms no_constant_subtraction
end LQG.Canonical.VarReadout.ALSource
