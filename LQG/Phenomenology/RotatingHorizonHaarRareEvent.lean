import Std
namespace LQG.Phenomenology.HorizonHaarRareEvent
open Lean.Grind Std
def av (x:Rat)(f:Nat→Rat):Nat→Nat→Rat
| 0,k=>f k
| n+1,k=>(1-x)*av x f n k+x*av x f n (k+1)
def derivative (x:Rat)(f:Nat→Rat):Nat→Nat→Rat
| 0,_=>0
| n+1,k=>av x f n (k+1)-av x f n k+(1-x)*derivative x f n k+x*derivative x f n (k+1)
private theorem derivative_step (x:Rat)(f:Nat→Rat)(n k:Nat):
    derivative x f (n+1) k=((n:Rat)+1)*(av x f n (k+1)-av x f n k):=by
  induction n generalizing k with
  | zero=>simp only [derivative,av,Rat.natCast_ofNat];grind
  | succ n ih=>
    rw [derivative,ih k,ih (k+1)]
    simp only [av,Rat.natCast_add,Rat.natCast_ofNat];grind
private theorem step (x:Rat)(f:Nat→Rat)(n k:Nat):
    av x f n (k+1)-av x f n k=av x (fun j=>f (j+1)-f j) n k:=by
  induction n generalizing k with
  | zero=>rfl
  | succ n ih=>
    simp only [av];rw [←ih k,←ih (k+1)];grind
private theorem neg (x:Rat)(f:Nat→Rat)(n k:Nat):
    av x (fun j=> -f j) n k= -av x f n k:=by
  induction n generalizing k with
  | zero=>rfl
  | succ n ih=>simp only [av,ih];grind
def cdf (b i:Nat):Rat:=if i≤b then 1 else 0
def atom (b i:Nat):Rat:=if i=b then 1 else 0
theorem beta_density (x:Rat)(b n k:Nat):
    derivative x (cdf b) (n+1) k= -((n:Rat)+1)*av x (atom b) n k:=by
  have f:(fun i=>cdf b (i+1)-cdf b i)=(fun i=> -atom b i):=by
    funext i
    by_cases lo:i<b
    · simp [cdf,atom,show i+1≤b by omega,show i≤b by omega,show i≠b by omega];grind
    · by_cases same:i=b
      · subst i;simp [cdf,atom,show ¬b+1≤b by omega];grind
      · simp [cdf,atom,show ¬i+1≤b by omega,show ¬i≤b by omega,same];grind
  rw [derivative_step,step,f,neg];grind
def paths (f:Nat→Nat):Nat→Nat→Nat
| 0,k=>f k
| n+1,k=>paths f n k+paths f n (k+1)
theorem fair_counts (f:Nat→Nat)(n k:Nat):
    (2:Rat)^n*av (1/2) (fun j=>(f j:Rat)) n k=(paths f n k:Rat):=by
  induction n generalizing k with
  | zero=>simp [av,paths]
  | succ n ih=>
    rw [paths,av,Rat.natCast_add,←ih k,←ih (k+1)];grind
def tot (f:Nat→Rat):Nat→Rat | 0=>0 | n+1=>tot f n+f n
private theorem mag_dimension (d:Nat):tot (fun j=>2*(j:Rat)+1) d=(d:Rat)^2:=by
  induction d with
  | zero=>simp [tot];grind
  | succ d ih=>rw [tot,ih];simp only [Rat.natCast_add,Rat.natCast_ofNat];grind
private theorem lifted (c:Nat→Rat)(D:Rat)(n:Nat)
    (sat:∀i,i<n→(D*c i)^2=1):
    D^2*tot (fun i=>(2*(i:Rat)+1)*(c i)^2) n=tot (fun i=>2*(i:Rat)+1) n:=by
  induction n with
  | zero=>simp [tot]
  | succ n ih=>
    have h:=ih (fun i hi=>sat i (by omega));have v:=sat n (by omega)
    rw [tot,tot]
    calc
      _=D^2*tot (fun i=>(2*(i:Rat)+1)*(c i)^2) n+(2*(n:Rat)+1)*(D*c n)^2:=by grind
      _=_:=by rw [h,v];grind
theorem nonbinary_row (c:Nat→Rat)(d:Nat)(hd:0<(d:Rat))
    (norm:tot (fun i=>(2*(i:Rat)+1)*(c i)^2) d<1):
    ¬(∀i,i<d→((d:Rat)*c i)^2=1):=by
  intro sat
  have v:=lifted c (d:Rat) d sat;rw [mag_dimension] at v
  have z:=OrderedRing.mul_pos (OrderedRing.mul_pos hd hd)
    (show 0<1-tot (fun i=>(2*(i:Rat)+1)*(c i)^2) d by grind)
  grind
end LQG.Phenomenology.HorizonHaarRareEvent
#print axioms LQG.Phenomenology.HorizonHaarRareEvent.beta_density
#print axioms LQG.Phenomenology.HorizonHaarRareEvent.fair_counts
#print axioms LQG.Phenomenology.HorizonHaarRareEvent.nonbinary_row
