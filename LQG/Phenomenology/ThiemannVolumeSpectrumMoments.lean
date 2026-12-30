import Std
/-! Parseval coefficients for the actual vertical projected states.
Use integer Fourier coefficients of the two Hardy pairs, not a cutoff in
physical volume, for the exact first and second moments. The new trial has
a three-label geometric preparation but its physical projection has an
infinite tail. All transcendental Fourier coefficients below follow from
the elementary integral of 2|cos θ| on two half-circles, as recorded in the
derivation; the exact finite arithmetic does not assume tail truncation. -/
namespace LQG.Phenomenology.TRVolumeMoment
open Std Lean.Grind

/-- Polynomial coefficient inner product with no implicit conjugation;
in the two selected preparations all coefficients are real. -/
def dot (a b:List Rat):Rat:=((a.zip b).map (fun e=>e.1*e.2)).sum

def weighted (a:List Rat):List Rat:=
  (a.zipIdx.map (fun e=>e.1*(e.2:Rat)))

def halfBinom : Nat→Rat
  | 0=>1
  | m+1=>halfBinom m * (1-2*(m:Rat))/(2*((m:Rat)+1))

def cross (a b:List Rat):Rat:=
  ((List.range a.length).map (fun n=>a[n]!*
    (((List.range b.length).map (fun i=>if i≤n then
      if (n-i)%2==1 then (0:Rat) else
        b[i]!*halfBinom ((n-i)/2)
      else 0)).sum))).sum

/-- pi times the symmetric frequency-difference coefficient of |t|². -/
def cosRow (i j:Nat):Rat:=
  let n:=if i≤j then j-i else i-j
  if n%2==1 then 0 else
    (if (n/2)%2==1 then -4 else 4)/(1-(n:Rat)^2)

def absCos (a b:List Rat):Rat:=
  ((a.zipIdx.map fun p=> (b.zipIdx.map fun q=>
    p.1*q.1*cosRow p.2 q.2).sum)).sum

def A : List Rat :=[4,2,0,2,4]
def B : List Rat :=[4,2,-2,-4]

theorem original_packet_fourier :
    dot A A=40 ∧ dot A (weighted A)=80 ∧ cross A B=8 ∧
    cross (weighted A) B= -38 ∧ absCos B B=352/3 ∧
    absCos B (weighted B)=176 :=by decide +kernel

def a0:List Rat:=[0,16,8,0,8,16]
def b0:List Rat:=[0,-16,-8,8,16]
def a1:List Rat:=[48,0,24,0,24,0,48]
def b1:List Rat:=[-48,0,0,0,0,48]

def rationalPair (a b c d:List Rat):Rat:=(dot a c+cross a d+cross c b)/256
def piPair (b d:List Rat):Rat:=absCos b d/256

theorem complete_trial_energies :
    rationalPair a0 b0 a0 b0=3/2 ∧ piPair b0 b0=22/3 ∧
    rationalPair a0 b0 a1 b1=6 ∧ piPair b0 b1=28/5 ∧
    rationalPair a1 b1 a1 b1=0 ∧ piPair b1 b1=72:=by decide +kernel

/-- Norm and energy of the trial v=(1,-1/8); pi remains a common positive
denominator, not a rounded numerical input. -/
theorem trial_quotient :
    (21/8:Rat)-2*(1/8)*(39/8)+(1/8)^2*(45/4)=405/256 ∧
    (3/2:Rat)-2*(1/8)*6=0 ∧
    (22/3:Rat)-2*(1/8)*(28/5)+(1/8)^2*72=847/120 ∧
    (4:Rat)*(847/120)/(405/256)=108416/6075 :=by decide +kernel

end LQG.Phenomenology.TRVolumeMoment
#print axioms LQG.Phenomenology.TRVolumeMoment.original_packet_fourier
#print axioms LQG.Phenomenology.TRVolumeMoment.complete_trial_energies
#print axioms LQG.Phenomenology.TRVolumeMoment.trial_quotient
