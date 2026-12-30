import LQG.Canonical.VarAnisotropicSlopes
/-! Quantitative two-cutoff estimate BEFORE taking the ordered
Hamiltonian limits. Applies to the affine-germ electric displacement
part on the selected kink-free four-valent star with constant metric
in the chart. No claim of a joint limit for the propagation part. -/
namespace LQG.Canonical.VarReadout.Reg
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def sum6(f:Fin 6→R):R:=f 0+f 1+f 2+f 3+f 4+f 5
def mean6(f:Fin 6→R):R:=(6:R)⁻¹*sum6 f
theorem measure_mean (f:Fin 6→R)(E:R)(p:∀j,box (f j-1) E):box (mean6 f-1) E:=by
  have a:=p 0;have b:=p 1;have c:=p 2;have d:=p 3;have e:=p 4;have g:=p 5
  have s:=Field.mul_inv_cancel (show (6:R)≠0 by grind)
  have t:=congrArg (fun x:R=>x*sum6 f) s;unfold box mean6 at *;unfold sum6 at *;grind

/-- Actual inner term: W is the six-order average of FOUR times the
measured kink ratio squared; d Y=W(F+d D)−F. -/
theorem innerSlope (d Y W F D K:R)(d0:0<d)(d1:d≤1)(K0:0≤K)
    (j:box (W-1) (13*d^2))(val:box F K)(du:box D (2*K))
    (defn:d*Y=W*(F+d*D)-F):box (Y-D) (39*K*d):=by
   have fg:=addBox val (mulBox (show box d 1 by unfold box;grind) du)
   have z:=mulBox j fg
   have id:d*(Y-D)=(W-1)*(F+d*D):=by grind
   rw [←id] at z
   unfold box at *
   constructor
   · apply Classical.byContradiction;intro n
     have p:=OrderedRing.mul_pos d0 (show 0< -(39*K*d)-(Y-D) by grind);grind
   · apply Classical.byContradiction;intro n
     have p:=OrderedRing.mul_pos d0 (show 0<Y-D-39*K*d by grind);grind

private theorem fourError (p:Ray→R)(m B:R)(h:∀j,box (p j-m) B):
   box (four p-4*m) (4*B):=by
   have a:=h .a;have b:=h .b;have c:=h .c;have d:=h .d
   unfold four box at *;grind
private theorem fourBound (p:Ray→R)(B:R)(h:∀j,box (p j) B):box (four p) (4*B):=by
   have x:=fourError p 0 B (fun j=>by have k:=h j;unfold box at *;grind)
   unfold box at *;grind

/-- The two antisymmetrized product terms are formed before removing
the cutoffs. Taking N=1 and M a linear function is enough to realize
any test β. Parent/spectator identical terms cancel algebraically. -/
theorem cancel_subtraction (k w e n m dn dm v old:R):
    n*(k*w*(m+e*dm)*v-k*old*m)-m*(k*w*(n+e*dn)*v-k*old*n)
       = k*e*w*(n*dm-m*dn)*v:=by grind

/-- A equals 16 times the displacement commutator, after division by
the fixed c_H²λ². Yᵢⱼ are the true second finite differences, ωᵢ the
antisymmetrized lapse jet, pᵢ the parent df. Along any admissible
two scales in the affine constant-metric patch the bound vanishes;
in particular it suffices for the required INNER-then-OUTER limit. -/
theorem bracketError (e d K A:R)(W beta F p:Ray→R)(w v Y:Ray→Ray→R)
    (K0:0≤K)(e0:0<e)(es:4*e≤1)(d0:0<d)(d1:d≤1)
    (wo:∀i,box (W i-1) (13*e^2))(wi:∀i j,box (w i j-1) (13*d^2))
    (B:∀i,box (beta i) K)(V:∀i,box (F i) K)(P:∀i,box (p i) K)
    (D:∀i j,box (v i j-p i) (4*K*e^2))(vs:∀i j,box (v i j) (2*K))
    (inner:∀i j,d*Y i j=w i j*(F i+d*v i j)-F i)
    (actual:A=four (fun i=>beta i*W i*four (Y i))):
    box (A-4*four (fun i=>beta i*p i)) (K^2*(1248*d+336*e^2)):=by
   have e2:=OrderedRing.mul_le_mul_of_nonneg_right es (Std.le_of_lt e0)
   have nr:=OrderedRing.mul_nonneg (show 0≤1-4*e by grind) (show 0≤1+4*e by grind)
   have row(i):box (W i*four (Y i)-4*p i) (K*(312*d+84*e^2)):=by
      have z (j):=innerSlope d (Y i j) (w i j) (F i) (v i j) K d0 d1 K0 (wi i j) (V i) (vs i j) (inner i j)
      have x:=fourError (Y i) (p i) _ (fun j=>close_sum (z j) (D i j))
      have Wo:=wo i;have wx:box (W i) 2:=by unfold box at *;grind
      have m:=mulBox wx x
      have p4:box (4*p i) (4*K):=by have pp:=P i;unfold box at *;grind
      have n:=mulBox Wo p4
      have r:=addBox m n;unfold box at *;grind
   have h:=fourBound (fun i=>beta i*(W i*four (Y i)-4*p i)) _ (fun i=>mulBox (B i) (row i))
   unfold four at actual h ⊢;unfold box at *;grind

#print axioms innerSlope
#print axioms bracketError
end LQG.Canonical.VarReadout.Reg
