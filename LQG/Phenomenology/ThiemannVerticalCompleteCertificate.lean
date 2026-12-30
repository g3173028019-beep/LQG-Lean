import LQG.Phenomenology.ThiemannVerticalCompleteData

/-! # Complete, not truncated, matter density for the original 27-site tape
The original vertical projector has analytic generator A+pW with
W=(1+z)√(1−2ξz+z²)/(2z).  At real boundary angles pW is either
real or purely imaginary, so its *entire self current vanishes*.
Only finitely many coefficients survive, even though the physical
prepared vector has infinitely many nonzero sites. The physical
analytic identity is proved in tr-vertical-complete-density.md.
All coefficients and the FULL exact rational are kernel verified here,
independently of the old upper-only 70-loss certificate. -/
namespace LQG.Phenomenology.TRVerticalCompleteCertificate
open LQG.Phenomenology.TRVerticalCompleteData
private def S:Int:=27044
private def x:Int:= -24156
private def N:Nat:=27
private def sum (n:Nat)(f:Nat→Int) := (List.range n).foldl (fun a i=>a+f i) 0
private def all (n:Nat)(f:Nat→Bool) := (List.range n).all f
private def w (j:Int):Int := if j < -1 then 0 else
  rad (j+1).toNat + if j<0 then 0 else S*rad j.toNat
private def source : Bool :=
    rad 0==1 && rad 1== -x && all (2*N+1) (fun i=>let k:=i+2
       (k:Int)*rad k==(2*(k:Int)-3)*x*rad (k-1)+(3-(k:Int))*S^2*rad (k-2))
private def triangular (k:Nat):Bool :=
  poly (k-1)==tape k*S^(N-k)-sum (N-k) (fun j=>poly (j+k)*w (j:Int))
private def rvalue (i:Nat) := sum (2*N-1) (fun k=>let j: Int := (k:Int)-((N:Int)-1)
  poly j.natAbs * w ((i:Int)-j) * S^(j.natAbs+(j:Int)).toNat)
private def rcheck (i:Nat):Bool := all 3 (fun j=>if i+j<N+3 then rjet (i+j)==rvalue (i+j) else true)
private def pwr:Int := S^(2*N+2)
private def T:Int := 2*pwr
private def a (i:Int):Int := if i==0 then -rjet 0*S^(N+2) else
  (tape i.toNat-tape (-i).toNat)*pwr
private def h (i:Int):Int := if 1≤i ∧ i≤(N:Int)+2 then
  tape i.toNat*pwr+rjet i.toNat*S^(N+2-i.toNat) else 0
private def d (k:Nat):Int := if k==0 then 10634 else if k==1 then 1444 else -6761
private def norm : Int := sum N (fun j=>let i:=j+1; (i:Int)*tape i*h (i:Int))
private def current : Int := sum (2*N+1) (fun j=>let i:Int:=(j:Int)-(N:Int)
  sum 5 (fun k=>let r:Int:=(k:Int)-2
    d r.natAbs*(2*i+r)*a i*(2*h (i+r)-a (i+r))))
private def reported : Bool :=
  decide (norm>0) && decide (denominator>0) &&
  current*denominator==8*25600*T*norm*numerator &&
  decide ((-1861539517:Int)*denominator < numerator*10^12) &&
  decide (numerator*10^12 < (-1861539516:Int)*denominator)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private theorem true_radical : source=true := by decide +kernel
private theorem true_tri : all N (fun j=>triangular (j+1))=true := by decide +kernel
private theorem r0:rcheck 0=true := by decide +kernel
private theorem r3:rcheck 3=true := by decide +kernel
private theorem r6:rcheck 6=true := by decide +kernel
private theorem r9:rcheck 9=true := by decide +kernel
private theorem r12:rcheck 12=true := by decide +kernel
private theorem r15:rcheck 15=true := by decide +kernel
private theorem r18:rcheck 18=true := by decide +kernel
private theorem r21:rcheck 21=true := by decide +kernel
private theorem r24:rcheck 24=true := by decide +kernel
private theorem r27:rcheck 27=true := by decide +kernel
private theorem full_ratio:reported=true := by decide +kernel

theorem complete_current_certificate :
    source=true ∧ all N (fun j=>triangular (j+1))=true ∧ rcheck 0=true ∧ rcheck 3=true ∧
    rcheck 6=true ∧ rcheck 9=true ∧ rcheck 12=true ∧ rcheck 15=true ∧ rcheck 18=true ∧
    rcheck 21=true ∧ rcheck 24=true ∧ rcheck 27=true ∧ reported=true :=
  ⟨true_radical,true_tri,r0,r3,r6,r9,r12,r15,r18,r21,r24,r27,full_ratio⟩
end LQG.Phenomenology.TRVerticalCompleteCertificate
#print axioms LQG.Phenomenology.TRVerticalCompleteCertificate.complete_current_certificate
