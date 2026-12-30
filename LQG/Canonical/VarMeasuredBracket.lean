import LQG.Canonical.VarMeasuredKinks
/-! A direct comparison of the two INDEPENDENT regulator expressions,
with ordered kink permutations, actual conical child, and the electric
operator's own j(j+1)=3/4 and loop-rescaling factor 24 still present.
All amplitudes in this leaf are real and scaled by 16/(cH²λ²); the
usual electric operator contributes its separate factor −i. -/
namespace LQG.Canonical.VarReadout.Reg
open Lean.Grind Std
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def shift16 (e cas:R)(beta F0 F1:Ray→R):R:=
   128*four (fun i=>beta i*cas*(F1 i-F0 i)*(24*e)⁻¹)
theorem electric_value (e cas:R)(ep:0<e)(halfspin:4*cas=3)(beta F0 F1 p:Ray→R)(aff:∀i,F1 i-F0 i=e*p i):
   shift16 e cas beta F0 F1=4*four (fun i=>beta i*p i):=by
   have x:=Field.mul_inv_cancel (show 24*e≠0 by grind)
   have y: (128*cas)*e*((24*e)⁻¹)=4:=by
      have m:=congrArg (fun z:R=>z*4) x
      have n:=congrArg (fun z:R=>z*(32*e*(24*e)⁻¹)) halfspin;grind
   have row(i):128*(beta i*cas*(F1 i-F0 i)*(24*e)⁻¹)=4*beta i*p i:=by
      rw [aff];have n:=congrArg (fun z:R=>z*(beta i*p i)) y;grind
   have a:=row .a;have b:=row .b;have c:=row .c;have d:=row .d
   unfold shift16 four;grind

def wm(r:Fin 6→R):R:=mean6 (fun j=>4*r j)
def childJet(e:R)(lInv p q:R):R:=lInv*(p+e^2*q)

/-- Eqs. (4.70),(5.68) in the chosen affine, constant metric normal
chart. Reads each squared-distance ratio for all actual kink-order
permutations; the child angular dependence is retained in Y. -/
theorem measured_comparison (e d K A cas:R)(beta F p F0 F1:Ray→R)
    (W:Ray→Fin 6→R)(w:Ray→Ray→Fin 6→R)(c l t Y:Ray→Ray→R)
    (ep:0<e)(ec:4*e≤1)(dp:0<d)(dc:4*d≤1)(K0:0≤K)
    (B:∀i,box (beta i) K)(Fh:∀i,box (F i) K)(P:∀i,box (p i) K)
    (wo:∀i j,Reading e (W i j))(wi:∀i j k,Reading d (w i j k))
    (dots:∀i j,box (c i j) 1)(lp:∀i j,0≤l i j)
    (lens:∀i j,(l i j)^2=1+2*e^2*c i j+(e^2)^2)(inv:∀i j,l i j*t i j=1)
    (slope:∀i j,d*Y i j=wm (w i j)*(F i+d*childJet e (t i j) (p i) (p j))-F i)
    (act:A=four (fun i=>beta i*wm (W i)*four (Y i)))
    (halfspin:4*cas=3)(aff:∀i,F1 i-F0 i=e*p i):
   box (A-shift16 e cas beta F0 F1) (K^2*(1248*d+336*e^2)):=by
   have sq:=OrderedRing.mul_pos ep ep
   have b:=OrderedRing.mul_nonneg (show 0≤1-4*e by grind) (show 0≤1+4*e by grind)
   have wBound:=OrderedRing.mul_nonneg K0 (show 0≤1-4*e^2 by grind)
   have a(i j):=direction (c i j) (e^2) (l i j) (t i j) (p i) (p j) K
      (dots i j) (by grind) (by grind) (lp i j) (lens i j) (inv i j) (P i) (P j)
   rw [electric_value e cas ep halfspin beta F0 F1 p aff]
   exact bracketError e d K A (fun i=>wm (W i)) beta F p (fun i j=>wm (w i j))
     (fun i j=>childJet e (t i j) (p i) (p j)) Y K0 ep ec dp (by grind)
     (fun i=>observed_mean e (W i) ep ec (wo i))
     (fun i j=>observed_mean d (w i j) dp dc (wi i j))
     B Fh P (fun i j=>(a i j).1) (fun i j=>widen (a i j).2 (by grind)) slope act

#print axioms electric_value
#print axioms measured_comparison
end LQG.Canonical.VarReadout.Reg
