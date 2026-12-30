import LQG.Canonical.VarALOffshellSource
/-! The unantisymmetrized ordered product H(1)H(1) on an asymmetric
four-half-spin star. A regulator substitution AL for RS changes the
leading order, not just a finite prefactor: the mismatch has an
uncancelled first-cutoff pole. The published RS prescription is not
being refuted. -/
namespace LQG.Canonical.VarReadout.ALSource
open Lean.Grind Std Reg Cofactor
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem four_slope (Z p:Ray→R)(E:R)(h:∀i,box (Z i-p i) E):box (four Z-four p) (4*E):=by
  have a:=h .a;have b:=h .b;have c:=h .c;have d:=h .d;unfold four box at *;grind

/-- ε times the product in units 16/(cH² λp). Each parent subtraction
is kept, not deleted by an antisymmetrization. No Hilbert-norm or
all-states divergence is claimed. -/
theorem mass_error (e d K X lp lc:R)(F p Z:Ray→R)(F0:R)(Y v:Ray→Ray→R)
    (W wp:Ray→Fin 6→R)(w:Ray→Ray→Fin 6→R)
    (ep:0<e)(ec:4*e≤1)(dp:0<d)(dc:4*d≤1)(K1:1≤K)(l0:0≤lp)(c0:0≤lc)
    (Fh:∀i,box (F i) K)(Fz:box F0 K)(P:∀i,box (p i) K)
    (wo:∀i j,Reading e (W i j))(wi:∀i j k,Reading d (w i j k))(w0:∀i j,Reading d (wp i j))
    (D:∀i j,box (v i j-p i) (4*K*e^2))(vs:∀i j,box (v i j) (2*K))
    (s2:∀i j,d*Y i j=wm (w i j)*(F i+d*v i j)-F i)
    (s1:∀i,d*Z i=wm (wp i)*(F0+d*p i)-F0)
    (actual:X=lc*four (fun i=> wm (W i)*four (Y i))-4*lp*four Z):
   box (X-4*(lc-lp)*four p) (lc*K^2*(1248*d+336*e^2)+624*lp*K*d):=by
  let A:=four (fun i=> wm (W i)*four (Y i))
  have actualA:A=four (fun i=>(1:R)*wm (W i)*four (Y i)):=by
    dsimp [A,four];grind
  have q:=bracketError e d K A (fun i=>wm (W i)) (fun _=>1) F p
           (fun i j=>wm (w i j)) v Y (by grind) ep ec dp (by grind)
           (fun i=>observed_mean e (W i) ep ec (wo i))
           (fun i j=>observed_mean d (w i j) dp dc (wi i j))
           (fun _=>by unfold box;grind) Fh P D vs s2 actualA
  have eq:four (fun i=>(1:R)*p i)=four p:=by unfold four;grind
  rw [eq] at q
  have j(i):box (Z i-p i) (39*K*d):=
      innerSlope d (Z i) (wm (wp i)) F0 (p i) K dp (by grind) (by grind)
         (observed_mean d (wp i) dp dc (w0 i)) Fz (widen (P i) (by grind)) (s1 i)
  have z:=four_slope Z p _ j
  have a:=mulBox (show box lc lc by unfold box;grind) q
  have b:=mulBox (show box (-4*lp) (4*lp) by unfold box;grind) z
  have r:=addBox a b
  change X=lc*A-4*lp*four Z at actual;unfold box at *;grind

/-- In the explicit normal chart f=1+x, both lapses equal one near
the active vertex. Thus Σdf(e_i)=2/3, not zero. The predicted
unscaled coefficient of ε⁻¹ is cH² lp (lc−lp)/6. -/
theorem pole_coefficient (u lp lc C:R)(raynorm:3*u=1)
    (read:16*C=4*lp*(lc-lp)*four (fun j=>(rays u j).x)):
    6*C=lp*(lc-lp):=by
  have n:=congrArg (fun t:R=>4*lp*(lc-lp)*t) (numerator u raynorm);grind
theorem positive_residue (lp lc C:R)(pr:0<lp)(cp:0<lc)(cube:lc^3=2*lp^3)(coeff:6*C=lp*(lc-lp)):0<C:=by
  have s:=OrderedRing.mul_pos pr pr
  have f:=OrderedRing.mul_pos s pr
  have g:lp<lc:=by
    apply Classical.byContradiction;intro bad
    have l:=OrderedRing.mul_nonneg (show 0≤lp-lc by grind) (show 0≤lp^2+lp*lc+lc^2 by
      have a:=OrderedRing.mul_pos pr cp;have b:=OrderedRing.mul_pos cp cp;grind)
    grind
  have p:=OrderedRing.mul_pos pr (show 0<lc-lp by grind);grind
/-- Quantified obstruction once all fading errors are smaller than half
the positive residue. For any proposed finite cap M, smaller cutoff
with e*M<C/2 violates the cap. -/
theorem exceeds (e H C M E:R)(ep:0<e)(pos:0<C)(small:2*e*M<C)(err:box (e*H-C) E)(tight:2*E≤C):M<H:=by
  unfold box at *
  apply Classical.byContradiction;intro bad
  have q:=OrderedRing.mul_le_mul_of_nonneg_left (show H≤M by grind) (Std.le_of_lt ep);grind
#print axioms mass_error
#print axioms positive_residue
#print axioms exceeds
end LQG.Canonical.VarReadout.ALSource
