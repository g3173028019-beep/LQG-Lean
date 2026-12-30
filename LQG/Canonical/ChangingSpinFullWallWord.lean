import LQG.Canonical.ChangingSpinAllWordGreen
import LQG.Canonical.ChangingSpinWallCavity
/-! Full resolvent of the actual *interior* history (+,−): start j=1/2,
create + to j=3/2, then create − to j=1. This is not the isolated j=1
root. Both traversals of each intervening edge are retained. At every
finite depth its scalar Green response is reconstructed entirely from three
consecutive bare-root diagonals and the explicitly known hopping squares. -/
namespace LQG.Canonical.FullWallWord
open Lean.Grind Std ConePencil ConeHP AllWordGreen
variable {K:Type} [CommRing K]
def marked(n:Nat):V (n+2):=.child true (.child false .root)
theorem original_word (n:Nat):word (marked n)=[false,true]:=rfl
def dressedPlus (w q m h:K):K:=(w-h*q)^2*m-(w-h*q)
theorem erase_cavity (w q m h a v:K)(root:(w-(a*v+h*q))*m=1):
    a*(v+a*v^2*m)=dressedPlus w q m h:=by
  have t:=congrArg (fun t:K=>(w-h*q+a*v)*t) root
  unfold dressedPlus;grind

theorem two_step (a:Nat→Bool→K)(G:Nat→Nat→K)(n:Nat):
    let m:=G (n+2) 1;let h:=G (n+1) 3;let k:=G n 2
    entry ShellRates.next a G (n+2) 1 (marked n) (marked n)=
      k+(a 3 false)^2*k^2*(h+(a 1 true)^2*h^2*m):=by
  have p:ShellRates.next 1 true=3:=by decide
  have b:ShellRates.next 3 false=2:=by decide
  simp only [marked,entry,put,fieldColumn,Bool.false_eq_true,ite_true,p,b]
  grind

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- No singular denominators or fictitious equality of two depths.
Computes the physical *full* diagonal for the second descendant by a
degree-three polynomial at the intermediate spin, then a Möbius transform
at the last wall. Valid for any real diagonal d(s). -/
theorem measured_identity (J:RatLift R)(L:Lift R K)(d:Nat→R)(x y c:R)
    (hc:15*c=16*d 1-d 2)(hy:0<y)(a:Nat→Bool→K)
    (sq:∀s b,a s b*a s b=L.f (physicalRates J s b))(n:Nat):
    let shift:=fun s=>x-d s
    let G:=scalar L ShellRates.next shift (physicalRates J) y
    let w:=upper L (shift 1) y
    let A:=kw L (physicalRates J) 1 true
    let B:=kw L (physicalRates J) 1 false
    let C:=kw L (physicalRates J) 3 false
    let D:=16-15*(upper L x y-L.f c)*G n 1
    let P:=entry ShellRates.next a G (n+2) 1 (marked n) (marked n)
    A*D^2*P=A*D*G n 1+C*(G n 1)^2*dressedPlus w (G (n+1) 1) (G (n+2) 1) B:=by
  let sh:=fun s=>x-d s;let Kweight:=kw L (physicalRates J)
  let G:=scalar L ShellRates.next sh (physicalRates J) y
  let w:=upper L (sh 1) y
  let A:=Kweight 1 true;let B:=Kweight 1 false;let C:=Kweight 3 false
  let D:=16-15*(upper L x y-L.f c)*G n 1
  let h:=G (n+1) 3;let k:=G n 2;let q:=G (n+1) 1;let m:=G (n+2) 1
  let P:=entry ShellRates.next a G (n+2) 1 (marked n) (marked n)
  have hw(s:Nat)(b:Bool):0≤physicalRates J s b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive s b))
  have shur:=schur_unit L ShellRates.next sh (physicalRates J) y hy hw (n+2) 1
  have ident:(w-(A*h+B*q))*m=1:=shur
  have er:=erase_cavity w q m B A h ident
  have wall:D*k=G n 1:=WallTransfer.centered_relation J L d x y c hc hy n
  have up:(a 1 true)^2=A:=by rw [show (a 1 true)^2=a 1 true*a 1 true by grind];exact sq 1 true
  have down:(a 3 false)^2=C:=by rw [show (a 3 false)^2=a 3 false*a 3 false by grind];exact sq 3 false
  have p:P=k+C*k^2*(h+A*h^2*m):=by
    have t:=two_step a G n
    dsimp only at t;rw [up,down] at t;exact t
  change A*D^2*P=A*D*G n 1+C*(G n 1)^2*dressedPlus w q m B
  rw [p,←wall,←er];grind

theorem coefficients :
    ShellRates.rate 1 true=1/24 ∧ ShellRates.rate 1 false=1/12 ∧ ShellRates.rate 3 false=75/32:=by
  decide +kernel

#print axioms measured_identity
#print axioms coefficients
end LQG.Canonical.FullWallWord
